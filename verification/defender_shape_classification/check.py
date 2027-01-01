"""Check the classification of Black shapes whose nonloss ignores Gray's placement.

Premises: the ejection criterion (Lemma 1), central ownership (Theorem 4, with
Lemma 3) and the straddle theorem PF3. Only the PF3 shape representatives are
read from DEFENDER_SHAPES. The old P table, PC/PS, completed B/F/Q results and
stored outcomes are not premises; the tablebase is read only after every proof
check has passed.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
from itertools import combinations
import json
from pathlib import Path
import platform
import re
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
sys.dont_write_bytecode=True
from verification.split_tactics_compression import check as g
from verification.defender_shapes import check as pf
from extensions.v3.code.io_utils import guard_output_file

require=g.require
INPUTS=['proofs/DEFENDER_SHAPES.md','proofs/PROOFS.md','independent.py','solve.py',
        'verification/split_tactics_compression/check.py','verification/defender_shapes/check.py',
        'extensions/v3/code/io_utils.py']
CLASS_IDS={f'K{i}' for i in range(1,8)}
PREMISES={'정리 4','PF3','PK4'}
EXIT_IDS={'N1','N2','N3','N4'};SITE_IDS={'Y1','Y2','Y3'};RETURN_IDS={f'M{i}' for i in range(1,7)}
REFUTE_IDS={f'V{i:02}' for i in range(1,30)}
REASONS={'퇴장','퇴장·중앙','중앙'}
SUMMARY_KEYS={'형태 비패':'K','반례 있음':'V','합계':'ALL'}
HEADERS={'ID','구분'}
CENTER=frozenset((4,5))
END_SHAPE='bde'
L=lambda word:frozenset(g.cells(word))


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def insert(table,key,value):
    require(key not in table,'Duplicate certificate ID: '+key)
    table[key]=value


def read(proof):
    classes={};rules={};exits={};sites={};returns={};refutes={};summary={}
    for r in g.rows(proof):
        name=r[0]
        if name in HEADERS or re.fullmatch(r':?-+:?',name):continue
        if name in SUMMARY_KEYS:
            require(len(r)==3 and r[1].isdecimal() and r[2].isdecimal(),'Malformed summary row')
            insert(summary,SUMMARY_KEYS[name],(int(r[1]),int(r[2])));continue
        if re.fullmatch(r'K\d',name):
            require(len(r)==4 and r[2].isdecimal(),'Malformed class row')
            insert(classes,name,(r[1],int(r[2]),r[3]))
        elif re.fullmatch(r'U\d',name):
            require(len(r)==4,'Malformed rule row')
            insert(rules,name,(r[1],r[2],[t.strip() for t in r[3].split(',')]))
        elif re.fullmatch(r'N\d',name):
            require(len(r)==4,'Malformed exit row')
            insert(exits,name,(g.parse(r[1]),r[2],r[3]))
        elif re.fullmatch(r'Y\d',name):
            require(len(r)==3 and r[2].isdecimal(),'Malformed exit-site row')
            insert(sites,name,(g.parse(r[1]),int(r[2])))
        elif re.fullmatch(r'M\d',name):
            require(len(r)==4,'Malformed return row')
            insert(returns,name,(r[1],r[2],r[3]))
        elif re.fullmatch(r'V\d\d',name):
            require(len(r)==4,'Malformed refutation row')
            insert(refutes,name,(r[1],g.parse(r[2]),r[3]))
        else:raise ValueError('Unknown certificate ID: '+name)
    require(set(classes)==CLASS_IDS,'Class IDs differ')
    require(set(rules)=={'U1'},'Rule IDs differ')
    require(set(exits)==EXIT_IDS,'Exit IDs differ')
    require(set(sites)==SITE_IDS,'Exit-site IDs differ')
    require(set(returns)==RETURN_IDS,'Return IDs differ')
    require(set(refutes)==REFUTE_IDS,'Refutation IDs differ')
    require(set(summary)=={'K','V','ALL'},'Summary rows differ')
    return classes,rules,exits,sites,returns,refutes,summary


def image(word,sym):return g.cells(''.join(g.MAPS[sym][i] for i in g.cells(word)))


def orbit(word):return {image(word,sym) for sym in g.MAPS}


def act(s,action):
    """The unique non-terminal successor whose mover cells change as written (pushes allowed)."""
    m=re.fullmatch(r'([a-j]{1,3})→([a-j]{1,3})',action)
    require(m is not None,'Bad action: '+action)
    group,dest=set(g.cells(m[1])),set(g.cells(m[2]))
    own=set(s[s[2]])
    require(group<=own and len(group)==len(dest),'Wrong moving group')
    points={g.coordinate.COORDS[i] for i in group}
    target={g.coordinate.COORDS[i] for i in dest}
    require(len(group)==1 or g.coordinate.contiguous_axis(points) is not None,'Nonlinear group')
    require(any({g.coordinate.add(p,d) for p in points}==target for d in g.coordinate.DIRECTIONS),'Not a unit translation')
    require(not (dest-group)&own,'Blocked action')
    after=tuple(sorted((own-group)|dest))
    found=[t for t in g.moves(s) if not g.terminal(t) and t[s[2]]==after]
    require(len(found)==1,'Illegal action: '+action+' in '+g.show(s))
    return found[0]


def end_shape(black):
    """The written definition: an end pair {d,e} or {f,g} of the middle row plus b or i."""
    b=frozenset(black)
    return any(pair<=b and b-pair<=L('bi') for pair in (L('de'),L('fg')))


def gray_center(t):
    """Gray, to move, takes both centers without allowing a Black ejection (Theorem 4, colors exchanged)."""
    require(t[2]==1,'Gray center test requires Gray turn')
    return pf.safe_center_move(g.transform(t,'IC'))


def _free(u,c):return g.LETTERS.index(c) not in u[0]+u[1]
def _gray(u,c):return g.LETTERS.index(c) in u[1]
# The prose conditions of Lemma PK2 in bde coordinates, compared with the computed applicability.
CONDITIONS={
    'be⇒h':lambda u:_gray(u,'h'),
    'b→f':lambda u:_free(u,'f'),
    'de→ef':lambda u:_gray(u,'f') and _free(u,'g'),
    '출구':lambda u:True,
}


def check(proof,compare=True):
    classes,rules,exits,sites,returns,refutes,summary=read(proof)
    shapes_rows={r[0]:r[1] for r in g.rows(ROOT/'proofs/DEFENDER_SHAPES.md') if len(r)==4 and re.fullmatch(r'F\d',r[0])}
    # 1. The seven classes and their premises.
    k_sets={}
    for name,(word,count,premise) in sorted(classes.items()):
        require(premise in PREMISES,'Unknown class premise: '+premise)
        o=orbit(word)
        require(len(o)==count,'Class size differs: '+name)
        if premise=='정리 4':require(all(CENTER<=set(b) for b in o),'Theorem 4 class without both centers')
        elif premise=='PF3':
            require(word in {shapes_rows.get(f) for f in ('F1','F2','F3')},'PF3 representative not in DEFENDER_SHAPES')
            require(all(pf.straddle(b) for b in o),'PF3 class outside the straddle definition')
        else:
            require(word==END_SHAPE and all(end_shape(b) for b in o),'End-pair class differs')
        for b in o:
            require(b not in k_sets,'Classes overlap');k_sets[b]=name
    require({b for b in k_sets if CENTER<=set(b)}=={b for b in combinations(range(10),3) if CENTER<=set(b)},
            'Theorem 4 classes do not cover the center owners')
    require({b for b in k_sets if pf.straddle(b)}=={b for b in combinations(range(10),3) if pf.straddle(b)},
            'PF3 classes do not cover the straddle shapes')
    end_cells={b for b in combinations(range(10),3) if end_shape(b)}
    require({b for b,n in k_sets.items() if classes[n][2]=='PK4'}==end_cells and len(end_cells)==4,'End-pair shape set differs')

    # 2. Lemma PK1 on the end-pair family G.
    word,claim,order=rules['U1']
    require(word==END_SHAPE,'Rule shape differs')
    canon={}
    for sym in g.MAPS:canon.setdefault(image(END_SHAPE,sym),sym)
    require(set(canon)==end_cells,'End-pair symmetry differs')
    states=[]
    for b in sorted(end_cells):
        for w in combinations([i for i in range(10) if i not in b],3):states.extend([(b,w,0),(b,w,1)])
    excluded=set();family=set()
    m=re.fullmatch(r'([a-j]{2})⇒([a-j])',claim)
    require(m is not None and (m[1],m[2]) in g.PAIRS,'Malformed gray-ejection claim')
    for s in states:
        u=g.transform(s,canon[s[0]])
        require(g.LETTERS.index(m[2]) in u[0],'Claimed victim is not Black')
        expected=L(m[1])<=frozenset(u[1])
        if s[2]==1:
            require(g.immediate(s)==expected,'Gray ejection claim differs: '+g.show(u))
            if expected:excluded.add(s);continue
        family.add(s)
    require(len(family)==260 and len(excluded)==20,'Family size differs')
    gray_moves=0
    for s in family:
        if s[2]!=1:continue
        successors=g.moves(s)
        require(successors,'Immobile Gray in family')
        for t in successors:
            require(not g.terminal(t),'Gray ejection inside family')
            require(t[0]==s[0] and t in family,'Gray push changes the end-pair shape')
        gray_moves+=len(successors)

    # 3. Lemma PK2: ordered Black rule; exits only where the prose says.
    site_defs={}
    for name,(s,count) in sites.items():
        require(s[2]==1 and not g.immediate(s),'Exit site must be a Gray turn without Gray ejection')
        require(s not in family,'Exit site lies in the family')
        site_defs[name]=s
    exit_rows={}
    for name,(s,action,ref) in exits.items():
        require(s[2]==0 and s[0]==g.cells(END_SHAPE),'Exit row is not a canonical Black-turn end-pair state')
        require(s not in exit_rows,'Duplicate exit state');exit_rows[s]=(action,ref)
    rule_counts=Counter();exit_used=set()
    for s in sorted(family):
        if s[2]!=0:continue
        u=g.transform(s,canon[s[0]]);chosen=None
        for token in order:
            require(token in CONDITIONS,'Unknown rule token: '+token)
            mm=re.fullmatch(r'([a-j]{2})⇒([a-j])',token)
            if mm:
                require((mm[1],mm[2]) in g.PAIRS and L(mm[1])<=frozenset(u[0]),'Bad ejection token')
                applicable=g.LETTERS.index(mm[2]) in u[1]
                if applicable:require(g.immediate(u),'Ejection token without actual ejection')
                reason='ejection'
            elif token=='출구':
                applicable=True;reason='exit'
            else:
                try:t=act(u,token)
                except ValueError:t=None
                applicable=t is not None and CENTER<=set(t[0]) and not g.immediate(t)
                reason=token
            require(CONDITIONS[token](u)==applicable,'Rule condition differs: '+token+' '+g.show(u))
            if applicable:chosen=reason;break
        require(chosen is not None,'Black rule leaves a state unresolved: '+g.show(s))
        if chosen=='exit':
            require(u in exit_rows,'Exit state without a listed move: '+g.show(u))
            action,ref=exit_rows[u]
            third=set(g.labels(u[1]))-set('fg')
            require(set(g.labels(u[1]))>=set('fg') and len(third)==1,'Exit state does not have Gray f,g')
            require(action==('be→eh' if third<=set('ac') else 'b→a'),'Exit move differs from the written rule')
            t=act(u,action)
            require(not g.immediate(t),'Exit allows Gray ejection')
            pf.symref(t,ref,site_defs);exit_used.add(u)
        rule_counts[chosen]+=1
    require(exit_used==set(exit_rows),'Listed exits differ from unresolved rule states')
    require(dict(rule_counts)=={'ejection':60,'b→f':40,'de→ef':24,'exit':16},'Black rule partition differs')

    # 4. Lemma PK3: every Gray move at an exit site.
    covered={n:set() for n in site_defs}
    for name,(start,gray,black) in returns.items():
        require(start in site_defs,'Undefined return source')
        s=site_defs[start];t=act(s,gray);u=act(t,black)
        require(t not in covered[start],'Duplicate opponent response')
        require(u in family and u[2]==1,'Return does not enter the family')
        covered[start].add(t)
    site_counts=Counter();site_checks=[]
    for name,s in sorted(site_defs.items()):
        successors=g.moves(s);here=Counter();residual=set()
        require(len(successors)==sites[name][1],'Exit-site move count differs: '+name)
        for t in successors:
            require(not g.terminal(t) and t[0]==s[0],'Gray changes the exit shape')
            if g.immediate(t):here['ejection']+=1
            elif pf.safe_center_move(t):here['center']+=1
            else:residual.add(t)
        require(residual==covered[name],'Residual opponent-response set differs: '+name)
        here['return']=len(residual);site_counts.update(here)
        site_checks.append({'id':name,'all_opponent_moves':len(successors),'partition':dict(here)})
    require(dict(site_counts)=={'ejection':11,'center':8,'return':6},'Exit partition differs')
    site_orbit={g.transform(s,sym) for s in site_defs.values() for sym in g.MAPS}
    require(len(site_orbit)==12 and not site_orbit&family,'Exit orbit differs')

    # 5. Refutations of the other 29 classes.
    v_sets={};reason_counts=Counter();max_black_moves=0
    for name,(word,s,reason) in sorted(refutes.items()):
        require(reason in REASONS,'Unknown refutation reason: '+reason)
        require(s[0]==g.cells(word),'Refutation state has another Black shape')
        for b in orbit(word):
            require(b not in k_sets and b not in v_sets,'Refuted class overlaps');v_sets[b]=name
        if reason=='중앙':
            require(s[2]==1 and not g.immediate(s) and gray_center(s),'Gray center refutation fails: '+name)
        else:
            require(s[2]==0 and not g.immediate(s),'Refutation must be a Black turn without Black ejection')
            successors=g.moves(s)
            require(successors,'Immobile Black in refutation')
            max_black_moves=max(max_black_moves,len(successors))
            for t in successors:
                require(not g.terminal(t),'Black ejects in refutation')
                ok=g.immediate(t) or (reason=='퇴장·중앙' and gray_center(t))
                require(ok,'Black escapes refutation: '+name+' '+g.show(t))
        reason_counts[reason]+=1
    require(set(k_sets)|set(v_sets)==set(combinations(range(10),3)),'Black shapes not fully classified')
    region=Counter()
    for b,name in k_sets.items():
        for w in combinations([i for i in range(10) if i not in b],3):
            region['black_turn']+=1
            if not g.immediate((b,w,1)):region['gray_turn_'+classes[name][2]]+=1
    require(dict(region)=={'black_turn':770,'gray_turn_정리 4':260,'gray_turn_PF3':310,'gray_turn_PK4':120},
            'Shape-nonloss region count differs')
    for key,claim in (('K',(len(classes),len(k_sets))),('V',(len(refutes),len(v_sets))),
                      ('ALL',(len(classes)+len(refutes),len(k_sets)+len(v_sets)))):
        require(summary[key]==claim,'Summary count differs: '+key)

    # Move-generator symmetry on every quantified state.
    inter={act(site_defs[r[0]],r[1]) for r in returns.values()}
    used=family|site_orbit|{g.transform(s,sym) for s in inter for sym in g.MAPS}
    for s in used|{r[1] for r in refutes.values()}:
        for sym in g.MAPS:
            require(g.moves(g.transform(s,sym))==frozenset(g.transform(t,sym) for t in g.moves(s)),
                    'Move symmetry covariance differs')
    compared=0;excluded_compared=0;refutes_compared=0;observed_shape_nonloss=None
    if compare:
        table={}
        with (ROOT/'results/tablebase.tsv').open(encoding='utf8',newline='') as stream:
            for row in csv.DictReader(stream,delimiter='\t'):
                if row['terminal']!='0':continue
                table[(g.cells(row['black']),g.cells(row['gray']),int(row['turn']))]=row['pass_value']
        for s in used:
            require(table[s] in (('W','D') if s[2]==0 else ('L','D')),'Stored Black nonloss differs');compared+=1
        for s in excluded:
            require(table[s]=='W','Stored excluded Gray ejection differs');excluded_compared+=1
        for _,s,_ in refutes.values():
            require(table[s]==('L' if s[2]==0 else 'W'),'Stored refutation differs');refutes_compared+=1
        observed=set()
        for b in combinations(range(10),3):
            ok=True
            for w in combinations([i for i in range(10) if i not in b],3):
                if table[(b,w,0)]=='L' or (table[(b,w,1)]=='W' and not g.immediate((b,w,1))):ok=False;break
            if ok:observed.add(b)
        require(observed==set(k_sets),'Stored shape-nonloss classification differs')
        observed_shape_nonloss=len(observed)
    sources={name:digest(ROOT/name) for name in INPUTS}
    sources[str(proof)]=digest(proof);sources[str(Path(__file__).resolve())]=digest(Path(__file__).resolve())
    if compare:sources['results/tablebase.tsv']=digest(ROOT/'results/tablebase.tsv')
    return {'status':'PASS','python':sys.version,'platform':platform.platform(),'optimization':sys.flags.optimize,
            'protected_player':'Black','shape_nonloss_classes':len(classes),'shape_nonloss_black_sets':len(k_sets),
            'shape_nonloss_region':{'black_turn':region['black_turn'],
                                    'gray_turn_without_gray_ejection':sum(v for k,v in region.items() if k!='black_turn')},
            'refuted_classes':len(refutes),'refuted_black_sets':len(v_sets),'refutation_reasons':dict(reason_counts),
            'max_black_moves_in_refutation':max_black_moves,
            'end_pair_family_states':len(family),'end_pair_black_turn':sum(1 for s in family if s[2]==0),
            'end_pair_gray_turn':sum(1 for s in family if s[2]==1),'excluded_gray_ejection_states':len(excluded),
            'gray_moves_in_family':gray_moves,'black_rule_partition':dict(rule_counts),
            'exit_sites':len(site_defs),'exit_orbit_states':len(site_orbit),'exit_partition':dict(site_counts),
            'exit_checks':site_checks,
            'old_P_strategy_or_conclusion_used_as_premises':False,'PC_PS_certificates_used':False,
            'completed_B_F_Q_results_used':False,
            'preceding_mathematical_premises':['immediate-ejection criterion (Lemma 1)',
                                             'central ownership Theorem 4 (with Lemma 3), also with colors exchanged in refutations',
                                             'straddle theorem PF3 (DEFENDER_SHAPES)'],
            'states_with_move_symmetry_checked':len(used)+len(refutes),
            'tablebase_comparison':'PASS' if compare else 'NOT_RUN','compared_states':compared,
            'compared_excluded_states':excluded_compared,'compared_refutations':refutes_compared,
            'stored_shape_nonloss_sets':observed_shape_nonloss,
            'natural_language_formalization':'NOT_RUN',
            'scope':'Exhaustive local check of the end-pair family, its exits and 29 refutations; no retrograde solve',
            'input_sha256':sources}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof',type=Path,default=ROOT/'proofs/DEFENDER_SHAPE_CLASSIFICATION.md')
    parser.add_argument('--no-tablebase-comparison',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();proof=args.proof.resolve()
    output=guard_output_file(args.output,inputs=[ROOT/'proofs',ROOT/'results',ROOT/'verification',proof,*(ROOT/p for p in INPUTS)])
    result=check(proof,not args.no_tablebase_comparison)
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print('PASS: 7 shape-nonloss classes / 22 Black sets; end-pair family 260 states + 12 exits; 29 refuted classes / 98 sets')


if __name__=='__main__':main()
