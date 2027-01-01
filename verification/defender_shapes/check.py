"""Check the straddle-shape proof of Black nonloss on the whole P region.

Only P coordinate definitions and the coordinates of three preceding tactics are
read from older chapters. The ejection criterion, the central-ownership theorem
and tactics T1/T3/T6 remain mathematical premises. The old P strategy table,
the PC/PS certificates, the completed B/F/Q results and stored outcomes are not
premises; the tablebase is compared only after every proof check has passed.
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
from extensions.v3.code.io_utils import guard_output_file

require=g.require
INPUTS=['proofs/DEFENDER_REGION.md','proofs/DEFENDER_TACTICS.md','proofs/PROOFS.md',
        'proofs/PROOF_FOUNDATIONS.md','independent.py','solve.py',
        'verification/split_tactics_compression/check.py','extensions/v3/code/io_utils.py']
SHAPE_IDS={'F1':'cdf','F2':'deg','F3':'bdf','F4':'def'}
SITE_IDS={'A0','A1'}
REPLY_IDS={'R0','R1','Q0','Q1'}
ENTRY_PS=['P00','P01','P02','P03','P05','P06','P07','P08','P09','P10','P12','P13','P14','P15','P16',
          'P17','P54','P55','P56','P57','P58','P59','P60','P61','P62','P63','P64']
ENTRY_IDS={'E'+p[1:] for p in ENTRY_PS}
SUMMARY_KEYS={'PF3 (F 안)':'F','PF4 (A0, A1)':'A','진입 순위 1–6':'E','합계':'ALL'}
HEADERS={'ID','근거'}
CENTER=frozenset((4,5))
L=lambda word:frozenset(g.cells(word))


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def insert(table,key,value):
    require(key not in table,'Duplicate certificate ID: '+key)
    table[key]=value


def read(proof):
    shapes={};exceptions={};sites={};replies={};entries={};summary={}
    for r in g.rows(proof):
        name=r[0]
        if name in HEADERS or re.fullmatch(r':?-+:?',name):continue
        if name in SUMMARY_KEYS:
            require(len(r)==3 and r[1].isdecimal() and r[2].isdecimal(),'Malformed summary row')
            insert(summary,SUMMARY_KEYS[name],(int(r[1]),int(r[2])));continue
        if re.fullmatch(r'F\d',name):
            require(len(r)==4,'Malformed shape row')
            insert(shapes,name,(r[1],r[2],[t.strip() for t in r[3].split(',')]))
        elif re.fullmatch(r'X\d',name):
            require(len(r)==3,'Malformed exception row')
            insert(exceptions,name,(g.parse(r[1]),r[2]))
        elif re.fullmatch(r'A\d',name):
            require(len(r)==3,'Malformed shuttle-site row')
            insert(sites,name,(g.parse(r[1]),r[2]))
        elif re.fullmatch(r'[RQ]\d',name):
            require(len(r)==5,'Malformed shuttle-response row')
            insert(replies,name,r[1:])
        elif re.fullmatch(r'E\d\d',name):
            require(len(r)==6 and r[3].isdecimal(),'Malformed entry row')
            insert(entries,name,{'p':r[1],'state':g.parse(r[2]),'rank':int(r[3]),'action':r[4],'target':r[5]})
        else:raise ValueError('Unknown certificate ID: '+name)
    require(set(shapes)==set(SHAPE_IDS),'Shape IDs differ')
    require(set(exceptions)=={'X1'},'Exception IDs differ')
    require(set(sites)==SITE_IDS,'Shuttle site IDs differ')
    require(set(replies)==REPLY_IDS,'Shuttle response IDs differ')
    require(set(entries)==ENTRY_IDS,'Entry IDs differ')
    require(set(summary)=={'F','A','E','ALL'},'Summary rows differ')
    return shapes,exceptions,sites,replies,entries,summary


def symref(s,ref,table,message='Wrong reference coordinate or symmetry'):
    m=re.fullmatch(r'([A-Z]\d{1,2})\[([ILHR])\]',ref)
    require(m is not None,'Malformed reference or color exchange')
    name,sym=m.groups()
    require(name in table,'Undefined reference')
    require(g.transform(s,sym)==table[name],message)
    return name


def straddle(black):
    """The written definition, independent of the four listed representatives."""
    b=frozenset(black)
    for pair,corners in ((L('df'),L('ah')),(L('eg'),L('cj'))):
        if pair<=b:
            return not (b-pair)<=corners
    return False


# The prose conditions of Lemma PF2, in canonical coordinates. They are checked
# against the computed applicability, so the written rule cannot drift silently.
def _free(u,c):return g.LETTERS.index(c) not in u[0]+u[1]
def _has(u,w):return L(w)<=frozenset(u[1])
CONDITIONS={
    ('F1','cf⇒i'):lambda u:_has(u,'i'),
    ('F1','d→e'):lambda u:_free(u,'e') and not _has(u,'ab'),
    ('F1','c→g'):lambda u:_free(u,'g'),
    ('F1','cf→fi'):lambda u:not _has(u,'ae'),
    ('F1','c→b'):lambda u:True,
    ('F2','g→f'):lambda u:_free(u,'f'),
    ('F2','d→a'):lambda u:_free(u,'a') and not _has(u,'bc'),
    ('F2','d→h'):lambda u:_free(u,'h') and not _has(u,'ij'),
    ('F2','T3'):lambda u:True,
    ('F3','bf⇒j'):lambda u:_has(u,'j'),
    ('F3','d→e'):lambda u:_free(u,'e'),
    ('F3','b→c'):lambda u:_free(u,'c'),
    ('F3','bf→fj'):lambda u:True,
    ('F4','중앙'):lambda u:True,
}


def try_quiet(s,action):
    try:return g.quiet(s,action)
    except ValueError:return None


def safe_center_move(s):
    """Some Black move takes both centers without allowing an immediate reply (Theorem 4)."""
    require(s[2]==0,'Center test requires Black turn')
    return any(not g.terminal(t) and CENTER<=set(t[0]) and not g.immediate(t) for t in g.moves(s))


def check(proof,compare=True):
    shapes,exceptions,sites,replies,entries,summary=read(proof)
    p={}
    for r in g.rows(ROOT/'proofs/DEFENDER_REGION.md'):
        if len(r)==4 and re.fullmatch(r'P\d\d',r[0]) and r[3] in ('B','G'):
            insert(p,r[0],g.parse(r[1]+'/'+r[2]+';'+r[3]))
    require(set(p)=={f'P{i:02}' for i in range(65)},'P definitions differ')
    tactics=[r[0]+';B' for r in g.rows(ROOT/'proofs/DEFENDER_TACTICS.md')
             if len(r)==4 and re.fullmatch('[a-j]{3}/[a-j]{3}',r[0])]
    require(len(tactics)==6,'Preceding tactic statements differ')
    premise={'T1':g.parse(tactics[0]),'T3':g.parse(tactics[2]),'T6':g.parse(tactics[5])}
    t_orbit={g.transform(t,sym):name for name,t in premise.items() for sym in g.MAPS}

    # 1. The four representatives generate exactly the written straddle definition.
    canon={}
    for fid,(word,claim,order) in shapes.items():
        require(word==SHAPE_IDS[fid],'Shape representative differs')
        for sym in g.MAPS:
            image=g.cells(''.join(g.MAPS[sym][i] for i in g.cells(word)))
            canon.setdefault(image,(fid,sym))
    shape_cells={b for b in combinations(range(10),3) if straddle(b)}
    require(set(canon)==shape_cells and len(shape_cells)==12,'Straddle shape set differs')
    states=[]
    for b in sorted(shape_cells):
        rest=[i for i in range(10) if i not in b]
        for w in combinations(rest,3):
            states.extend([(b,w,0),(b,w,1)])
    # 2. Lemma PF1(b): gray immediate ejection is exactly the listed pair.
    excluded=set();family=set()
    for s in states:
        fid,sym=canon[s[0]]
        u=g.transform(s,sym)  # canonical coordinates
        claim=shapes[fid][1]
        if claim=='없음':expected=False
        else:
            m=re.fullmatch(r'([a-j]{2})⇒([a-j])',claim)
            require(m is not None and (m[1],m[2]) in g.PAIRS,'Malformed gray-ejection claim')
            require(g.LETTERS.index(m[2]) in u[0],'Claimed victim is not Black')
            expected=L(m[1])<=frozenset(u[1])
        if s[2]==1:
            require(g.immediate(s)==expected,'Gray ejection claim differs: '+g.show(u))
            if expected:excluded.add(s);continue
        family.add(s)
    require(len(family)==800 and len(excluded)==40,'Family size differs')
    # Lemma PF1(a): Gray never moves a Black marble without ejection; never immobile.
    gray_moves=0
    for s in family:
        if s[2]!=1:continue
        successors=g.moves(s)
        require(successors,'Immobile Gray in family')
        for t in successors:
            require(not g.terminal(t),'Gray ejection inside family')
            require(t[0]==s[0] and t in family,'Gray push changes the straddle shape')
        gray_moves+=len(successors)
    # 3. Lemma PF2: the ordered rule, with prose conditions matched.
    x_states={}
    for name,(s,ref) in exceptions.items():
        require(s[2]==0,'Exception must be Black turn')
        m=re.fullmatch(r'(T\d)\[([ILHR])\]',ref)
        require(m is not None and m[1] in premise,'Malformed tactic reference')
        require(g.transform(s,m[2])==premise[m[1]],'Wrong tactic coordinate or symmetry')
        for sym in g.MAPS:x_states[g.transform(s,sym)]=m[1]
    rule_counts=Counter();t3_reached=set();token_counts=Counter()
    for s in sorted(family):
        if s[2]!=0:continue
        fid,sym=canon[s[0]];u=g.transform(s,sym);order=shapes[fid][2];chosen=None
        for token in order:
            require((fid,token) in CONDITIONS,'Unknown rule token: '+fid+' '+token)
            m=re.fullmatch(r'([a-j]{2})⇒([a-j])',token)
            if m:
                require((m[1],m[2]) in g.PAIRS and L(m[1])<=frozenset(u[0]),'Bad ejection token')
                applicable=g.LETTERS.index(m[2]) in u[1]
                if applicable:require(g.immediate(u),'Ejection token without actual ejection')
                reason='ejection'
            elif token=='중앙':
                applicable=CENTER<=set(u[0]);reason='own_center'
            elif re.fullmatch(r'T\d',token):
                applicable=u in x_states and x_states[u]==token;reason=token
            else:
                t=try_quiet(u,token);applicable=False;reason=None
                if t is not None and not g.immediate(t):
                    if CENTER<=set(t[0]):applicable=True;reason='center'
                    elif t in family:applicable=True;reason='switch'
            require(CONDITIONS[(fid,token)](u)==applicable,'Rule condition differs: '+fid+' '+token+' '+g.show(u))
            if applicable:chosen=reason;token_counts[fid+' '+token]+=1;break
        require(chosen is not None,'Black rule leaves a state unresolved: '+g.show(s))
        rule_counts[chosen]+=1
        if chosen.startswith('T'):t3_reached.add(s)
    require(t3_reached==set(x_states),'Exception set differs from unresolved rule states')
    require(dict(rule_counts)=={'ejection':120,'center':108,'own_center':70,'switch':120,'T3':2},
            'Black rule partition differs')
    # 4. Lemma PF4: the shuttle.
    a_defs={}
    for name,(s,ref) in sites.items():
        require(s[2]==1,'Shuttle site must be Gray turn')
        require(not g.immediate(s) and s not in family,'Shuttle site is not a new Gray-turn site')
        symref(s,ref,p)
        a_defs[name]=s
    covered={n:{} for n in a_defs};exact={}
    for name,(start,gray,black,dest) in replies.items():
        require(start in a_defs,'Undefined response source')
        s=a_defs[start];t=g.quiet(s,gray);u=g.quiet(t,black)
        require(t not in covered[start],'Duplicate opponent response')
        if dest=='F':
            require(name.startswith('Q') and u in family and u[2]==1,'Response does not enter the family')
            label='family'
        else:
            require(name.startswith('R'),'Return row must start with R')
            other=symref(u,dest,a_defs)
            require(other!=start and dest.endswith('[I]'),'Shuttle must alternate exactly')
            exact[start]=u;label='return'
        covered[start][t]=label
    require(set(exact)==SITE_IDS and exact['A0']==a_defs['A1'] and exact['A1']==a_defs['A0'],
            'Not an exact four-ply cycle')
    def boundary(t):
        require(t[2]==0 and not g.terminal(t),'Boundary is not a live Black turn')
        if g.immediate(t):return 'ejection'
        if safe_center_move(t):return 'center'
        if t in t_orbit:return t_orbit[t]
        return None
    shuttle_counts=Counter();site_checks=[]
    for name,s in sorted(a_defs.items()):
        successors=g.moves(s);here=Counter();residual=set()
        require(successors,'Immobile shuttle site')
        for t in successors:
            reason=boundary(t)
            if reason is None:residual.add(t)
            else:here[reason]+=1
        require(residual==set(covered[name]),'Residual opponent-response set differs: '+name)
        shuttle_counts.update(here);shuttle_counts.update(covered[name].values())
        site_checks.append({'id':name,'all_opponent_moves':len(successors),'boundaries':dict(here),
                            'listed_rows':len(residual)})
    require(dict(shuttle_counts)=={'ejection':7,'center':3,'family':2,'return':2},'Shuttle partition differs')
    a_orbit={g.transform(s,sym) for s in a_defs.values() for sym in g.MAPS}
    # 5. Corollary PF5: finite entries with decreasing rank.
    e_defs={n:r['state'] for n,r in entries.items()}
    def target_rank(u,ref):
        if ref=='F':
            require(u in family and u[2]==1,'Entry target is not a Gray-turn family state');return 0
        m=re.fullmatch(r'([AE]\d{1,2})\[([ILHR])\]',ref)
        require(m is not None,'Malformed reference or color exchange')
        if m[1] in a_defs:symref(u,ref,a_defs);return 0
        name=symref(u,ref,e_defs);return entries[name]['rank']
    entry_checks=[];mapped=set()
    for name,r in sorted(entries.items()):
        s=r['state'];rank=r['rank']
        require(r['p'] in p and p[r['p']]==s and name[1:]==r['p'][1:],'Entry/P coordinate mismatch')
        require(r['p'] not in mapped,'Duplicate P mapping');mapped.add(r['p'])
        require(1<=rank<=6,'Entry rank outside 1–6')
        require(s not in family and s not in a_orbit,'Entry already lies in the protected sets')
        if s[2]==0:
            require(r['action']!='ALL','Black choice missing')
            u=g.quiet(s,r['action'])
            require(target_rank(u,r['target'])<rank,'Entry rank does not decrease')
            entry_checks.append({'id':name,'rank':rank,'quantifier':'one Black move'})
        else:
            require(r['action']=='ALL','Opponent universal obligation missing')
            successors=g.moves(s)
            require(successors and not g.immediate(s),'Entry permits opponent win or is immobile')
            listed={}
            for item in r['target'].split(';'):
                parts=item.strip().split(':')
                require(len(parts)==2,'Malformed entry residual response')
                t=g.quiet(s,parts[0])
                require(t not in listed,'Duplicate opponent response')
                require(target_rank_black(t,parts[1],entries,e_defs)<rank,'Entry rank does not decrease')
                listed[t]=parts[1]
            here=Counter();residual=set()
            for t in successors:
                reason=boundary(t)
                if reason is None:residual.add(t)
                else:here[reason]+=1
            require(residual==set(listed),'Entry opponent-response set differs: '+name)
            entry_checks.append({'id':name,'rank':rank,'quantifier':'all opponent moves',
                                 'all_opponent_moves':len(successors),'boundaries':dict(here),'listed_rows':len(listed)})
    require(max(r['rank'] for r in entries.values())==6,'Declared entry maximum differs')
    e_orbit={g.transform(s,sym) for s in e_defs.values() for sym in g.MAPS}
    all_p={g.transform(s,sym):n for n,s in p.items() for sym in g.MAPS}
    require(len(all_p)==254,'P orbit count differs')
    require(not (family&a_orbit) and not (family&e_orbit) and not (a_orbit&e_orbit),'Protected sets overlap')
    parts={'F':{s for s in all_p if s in family},'A':{s for s in all_p if s in a_orbit},
           'E':{s for s in all_p if s in e_orbit}}
    parts['ALL']=parts['F']|parts['A']|parts['E']
    require(parts['ALL']==set(all_p),'P is not fully covered')
    require(e_orbit<=set(all_p) and a_orbit<=set(all_p),'Entries or sites leave P definitions')
    for key,states_ in parts.items():
        claim=(len({all_p[s] for s in states_}),len(states_))
        require(summary[key]==claim,'Summary count differs: '+key)
    # Move-generator symmetry on every state the certificate quantifies over.
    intermediates={g.quiet(a_defs[r[0]],r[1]) for r in replies.values()}
    used=family|a_orbit|e_orbit|{g.transform(s,sym) for s in intermediates for sym in g.MAPS}
    for s in used:
        for sym in g.MAPS:
            require(g.moves(g.transform(s,sym))==frozenset(g.transform(t,sym) for t in g.moves(s)),
                    'Move symmetry covariance differs')
    compared=0;excluded_compared=0
    if compare:
        with (ROOT/'results/tablebase.tsv').open(encoding='utf8',newline='') as stream:
            for row in csv.DictReader(stream,delimiter='\t'):
                if row['terminal']!='0':continue
                s=g.cells(row['black']),g.cells(row['gray']),int(row['turn'])
                if s in used:
                    require(row['pass_value'] in (('W','D') if s[2]==0 else ('L','D')),'Stored Black nonloss differs')
                    compared+=1
                elif s in excluded:
                    require(row['pass_value']=='W','Stored excluded Gray ejection differs')
                    excluded_compared+=1
        require(compared==len(used) and excluded_compared==40,'Incomplete tablebase comparison')
    sources={name:digest(ROOT/name) for name in INPUTS}
    sources[str(proof)]=digest(proof);sources[str(Path(__file__).resolve())]=digest(Path(__file__).resolve())
    if compare:sources['results/tablebase.tsv']=digest(ROOT/'results/tablebase.tsv')
    return {'status':'PASS','python':sys.version,'platform':platform.platform(),'optimization':sys.flags.optimize,
            'protected_player':'Black','straddle_shapes':12,'family_states':800,
            'family_black_turn':sum(1 for s in family if s[2]==0),'family_gray_turn':sum(1 for s in family if s[2]==1),
            'excluded_gray_ejection_states':40,'gray_moves_in_family':gray_moves,
            'black_rule_partition':dict(rule_counts),'black_rule_tokens':dict(token_counts),
            'shuttle_sites':2,'shuttle_opponent_moves':sum(c['all_opponent_moves'] for c in site_checks),
            'shuttle_partition':dict(shuttle_counts),'exact_cycle_plies':4,
            'entry_types':len(entries),'maximum_entry_rank':6,'rank_is_game_termination_bound':False,
            'P_partition':{k:{'types':summary[k][0],'states':summary[k][1]} for k in summary},
            'old_P_strategy_or_conclusion_used_as_premises':False,'PC_PS_certificates_used':False,
            'completed_B_F_Q_results_used':False,
            'preceding_mathematical_premises':['immediate-ejection criterion (Lemma 1)','central ownership Theorem 4',
                                             'DEFENDER_TACTICS Corollary 20 rows T1, T3, T6 (Lemma 19 Q4, Q3, Q1)'],
            'states_with_move_symmetry_checked':len(used),
            'move_engine_states_compared':g.moves.cache_info().currsize,
            'tablebase_comparison':'PASS' if compare else 'NOT_RUN','compared_states':compared,
            'compared_excluded_states':excluded_compared,
            'natural_language_formalization':'NOT_RUN',
            'scope':'Exhaustive local check of the straddle family, shuttle and P entries; no retrograde solve',
            'shuttle_checks':site_checks,'entry_checks':entry_checks,'input_sha256':sources}


def target_rank_black(t,ref,entries,e_defs):
    require(t[2]==0,'Residual reply must give Black the move')
    m=re.fullmatch(r'(E\d\d)\[([ILHR])\]',ref)
    require(m is not None,'Malformed reference or color exchange')
    name=symref(t,ref,e_defs)
    require(e_defs[name][2]==0,'Residual reply must reach a Black-turn entry')
    return entries[name]['rank']


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof',type=Path,default=ROOT/'proofs/DEFENDER_SHAPES.md')
    parser.add_argument('--no-tablebase-comparison',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();proof=args.proof.resolve()
    output=guard_output_file(args.output,inputs=[ROOT/'proofs',ROOT/'results',ROOT/'verification',proof,*(ROOT/p for p in INPUTS)])
    result=check(proof,not args.no_tablebase_comparison)
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print('PASS: straddle family 800 states; 4-ply shuttle; 27 entries; Black nonloss for all 65 P types / 254 states')


if __name__=='__main__':main()
