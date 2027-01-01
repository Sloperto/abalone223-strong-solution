"""Check the threat-boundary certificate: exact ply bounds to the ejection/center boundary.

Proof checks use only the rules, Lemma 1, Theorem 4 (concessions are judged
from the one position after a move) and the F representatives of SPLIT_TACTICS
as the list of claims. No B classification, draw result, F response table or
stored value is a premise. The N/E composition and the exact maxima are then
compared with the boundary retrograde, and finally with the stored tablebase.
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
from verification.defender_shape_classification.check import act
from verification.proof_map import profile as pm
from extensions.v3.code.io_utils import guard_output_file

require=g.require
CENTER={4,5}
INPUTS=['proofs/SPLIT_TACTICS.md','proofs/PROOFS.md','independent.py','solve.py',
        'verification/split_tactics_compression/check.py','verification/defender_shapes/check.py',
        'verification/defender_shape_classification/check.py','verification/proof_map/profile.py',
        'extensions/v3/code/io_utils.py']
B_EXCEPTIONS=['ade/bcg','ade/bch','ade/bcj','cdf/abg','cdf/abh','cdf/abj','aeh/cdg','aeh/cdj','aeh/cgj',
              'beh/aij','beh/cij','beh/dij','beh/gij','ceh/aij','ceh/dij','ceh/gij']  # Theorem 11 list
BOUNDS={'UB-A':'A','UB-B':'B','UB-S':'S','UB-N':'N','UB-E':'E'}
SYMS=[a+c for a in 'ILHR' for c in ('','C')]
HEADERS={'ID'}


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def insert(table,key,value):
    require(key not in table,'Duplicate certificate ID: '+key)
    table[key]=value


def black(t):
    """The same position written with the side to move as Black."""
    return t if t[2]==0 else g.transform(t,'IC')


def win0(t):
    """Side to move: immediate ejection or both centers owned (Lemma 1, Theorem 4.1)."""
    u=black(t);return g.immediate(u) or CENTER<=set(u[0])


def win1(t):
    """Side to move takes both centers safely in one move (Theorem 4.2 after the move)."""
    return pf.safe_center_move(black(t))


def successors(s):
    ts=g.moves(s)
    return list(ts) if ts else [(s[0],s[1],1-s[2])]  # forced pass


def all_concede(s,level):
    """Every move gives the opponent a boundary win (level 1) or a win within one ply (level 2)."""
    require(not win0(s),'Loss claim with a boundary win')
    for t in successors(s):
        require(not g.terminal(t),'Loss claim with an ejection')
        ok=win0(t) or (level==2 and win1(t))
        if not ok:return False
    return True


def read(proof):
    bounds={};bx={};br={};lists={};tw={};tr={};np={}
    for r in g.rows(proof):
        name=r[0]
        if name in HEADERS or re.fullmatch(r':?-+:?',name):continue
        if name in BOUNDS:
            require(len(r)==5 and r[2].isdecimal() and r[3].isdecimal() and r[1]==BOUNDS[name],'Malformed bound row')
            insert(bounds,r[1],(int(r[2]),int(r[3])))
        elif re.fullmatch(r'BX\d',name):
            require(len(r)==6 and r[2] in ('W','L') and r[3].isdecimal(),'Malformed B exception row')
            insert(bx,name,(g.parse(r[1]),r[2],int(r[3]),r[4],r[5]))
        elif re.fullmatch(r'BR\d',name):
            require(len(r)==4,'Malformed B residual row');insert(br,name,r[1:])
        elif name in ('W1','L1','L2'):
            require(len(r)==3,'Malformed list row');insert(lists,name,[x.strip() for x in r[2].split(',')])
        elif re.fullmatch(r'T\d\d',name):
            require(len(r)==5 and r[2].isdecimal(),'Malformed win row');insert(tw,name,(r[1],int(r[2]),r[3],r[4]))
        elif re.fullmatch(r'R\d\d[a-z]',name):
            require(len(r)==4,'Malformed residual row');insert(tr,name,r[1:])
        elif re.fullmatch(r'NP\d',name):
            require(len(r)==4,'Malformed N predecessor row');insert(np,name,(g.parse(r[1]),r[2],r[3]))
        else:raise ValueError('Unknown certificate ID: '+name)
    require(set(bounds)==set('ABSNE'),'Bound rows differ')
    require(set(lists)=={'W1','L1','L2'},'List rows differ')
    return bounds,bx,br,lists,tw,tr,np


def check(proof,compare=True):
    bounds,bx,br,lists,tw,tr,np=read(proof)
    F={}
    for r in g.rows(ROOT/'proofs/SPLIT_TACTICS.md'):
        if len(r)==4 and re.fullmatch(r'F\d\d',r[0]) and re.fullmatch('[a-j]{3}/[a-j]{3}',r[1]):
            insert(F,r[0],(g.parse(r[1]+';B'),r[2],int(r[3])))
    require(len(F)==70,'F representatives differ')
    level={}  # certified (value, level) per named representative
    table={n:v[0] for n,v in F.items()}

    def ref(t,name):
        m=re.fullmatch(r'([A-Z]+\d{1,2})\[([ILHR]C?)\]',name)
        require(m is not None,'Malformed reference')
        require(m[1] in table,'Undefined reference')
        require(g.transform(t,m[2])==table[m[1]],'Wrong reference coordinate or symmetry')
        require(m[1] in level,'Reference to an uncertified row')
        return level[m[1]]

    # Theorem 11's list: every B state outside the 16 exception orbits is a boundary win or a safe center entry.
    exc=set()
    for w in B_EXCEPTIONS:
        s=g.parse(w+';B')
        for x in SYMS:exc.add(g.transform(s,x))
    b_states=[s for s in pm.all_states() if g.kind(s)=='B']
    require(len(b_states)==2240 and len(exc)==120,'B counts differ')
    for s in b_states:
        if s not in exc:require(win0(s) or win1(s),'Theorem 11 list misses a B state')
    # 1. S lists by rule.
    named=[n for v in lists.values() for n in v]
    require(len(named)==len(set(named)) and set(named)<=set(F),'Malformed F lists')
    for n in lists['W1']:
        s=F[n][0];require(F[n][1]=='W' and not win0(s) and win1(s),'W1 rule fails: '+n);level[n]=('W',1)
    for key,k in (('L1',1),('L2',2)):
        for n in lists[key]:
            s=F[n][0];require(F[n][1]=='L' and all_concede(s,k),'All-concede rule fails: '+n)
            if k==2:require(not all_concede(s,1),'L2 type is already L1: '+n)
            level[n]=('L',k)
    # 2. B exceptions; residual rows refer only to S rows certified with W levels, so certify those first.
    def target_level(t,claim,residual_rows,source):
        if claim in ('L1','L2'):
            require(all_concede(t,int(claim[1])),'Target is not '+claim);return int(claim[1])
        if re.fullmatch(r'L\d',claim):
            k=int(claim[1]);listed={}
            for rid,(src,move,dest) in residual_rows.items():
                if src!=source:continue
                u=act(t,move);require(u not in listed,'Duplicate opponent response')
                v=ref(u,dest);require(v[0]=='W' and v[1]<k,'Residual does not decrease');listed[u]=v[1]
            rest=[u for u in successors(t) if u not in listed]
            require(all(not g.terminal(u) and (win0(u) or win1(u)) for u in rest),'Residual opponent-response set differs: '+source)
            require(not win0(t),'Loss claim with a boundary win')
            require(max([1]+list(listed.values()))+1==k,'Target level differs')
            return k
        v=ref(t,claim);require(v[0]=='L','Target is not a loss');return v[1]
    for name,row in bx.items():table[name]=row[0]
    pending=dict(tw);progress=True
    while pending and progress:
        progress=False
        for rid,(n,k,move,claim) in sorted(pending.items()):
            if claim not in ('L1','L2') and re.fullmatch(r'F\d\d\[[ILHR]C?\]',claim) and claim.split('[')[0] not in level:continue
            require(n in F and F[n][1]=='W' and n not in named,'Win row names a wrong F type')
            require(rid=='T'+n[1:],'Win row ID differs')
            s=F[n][0];require(not win0(s) and not win1(s),'Win row at boundary distance below 2')
            t=act(s,move);lv=target_level(t,claim,{},rid)
            require(k==lv+1,'Win level differs: '+n);level[n]=('W',k);del pending[rid];progress=True
        # L-types with residual rows
        for n in sorted({v[0] for v in tr.values()}):
            if n in level:continue
            dests=[re.sub(r'\[.*','',v[2]) for v in tr.values() if v[0]==n]
            if not all(d in level for d in dests):continue
            require(n in F and F[n][1]=='L','Residual row names a wrong F type')
            s=F[n][0];rows_={k_:v for k_,v in tr.items() if v[0]==n}
            listed={}
            for rid_,(src,move,dest) in rows_.items():
                require(rid_[1:3]==n[1:],'Residual row ID differs')
                u=act(s,move);require(u not in listed,'Duplicate opponent response')
                v=ref(u,dest);require(v[0]=='W','Residual does not reach a win');listed[u]=v[1]
            rest=[u for u in successors(s) if u not in listed]
            require(not win0(s) and all(not g.terminal(u) and (win0(u) or win1(u)) for u in rest),
                    'Residual opponent-response set differs: '+n)
            level[n]=('L',1+max([1]+list(listed.values())));progress=True
        for name,(s,value,k,move,claim) in sorted(bx.items()):
            if name in level:continue
            require(s in exc and s[2]==0,'B exception row outside Theorem 11 list')
            if value=='L':
                require(move=='ALL' and all_concede(s,k),'B loss rule fails');level[name]=('L',k);progress=True;continue
            dests=[re.sub(r'\[.*','',v[2]) for v in br.values() if v[0]==name]
            if not all(d in level for d in dests):continue
            require(not win0(s) and not win1(s),'B exception at boundary distance below 2')
            t=act(s,move);lv=target_level(t,claim,br,name)
            require(k==lv+1,'B exception level differs: '+name);level[name]=('W',k);progress=True
    require(not pending,'Uncertifiable win rows: '+', '.join(sorted(pending)))
    require(set(level)>=set(F),'F types left uncertified: '+', '.join(sorted(set(F)-set(level))))
    require(set(bx)=={f'BX{i}' for i in range(1,8)} and all(n in level for n in bx),'B exception rows differ')
    require(all(F[n][1]==level[n][0] for n in F),'F value differs from certified value')
    s_cert=(max(v[1] for n,v in level.items() if n in F and v[0]=='W'),max(v[1] for n,v in level.items() if n in F and v[0]=='L'))
    b_cert=(max([1]+[v[1] for n,v in level.items() if n in bx and v[0]=='W']),max([0]+[v[1] for n,v in level.items() if n in bx and v[0]=='L']))
    require(bounds['S']==s_cert and bounds['B']==b_cert and bounds['A']==(0,0),'Certified A/B/S bounds differ')
    # 3. N predecessors of B/S wins at distance >= 4 (pass included).
    high=set()
    for n,(v,k) in level.items():
        if v=='W' and k>=4:
            for x in SYMS:high.add(g.transform(table[n],x))
    preds=set()
    for s in pm.all_states():
        if g.kind(s)=='N' and any(t in high for t in successors(s)):preds.add(s)
    listed=set()
    for name,(s,move,claim) in sorted(np.items()):
        require(s[2]==0 and g.kind(s)=='N','N predecessor row is not a Black-turn N state')
        if move=='즉시':require(g.immediate(s) and claim=='—','Claimed immediate win fails')
        else:
            require(claim in ('L1','L2') and all_concede(act(s,move),int(claim[1])),'N predecessor win fails: '+name)
        for x in SYMS:listed.add(g.transform(s,x))
    require({min(g.orbit(p)) for p in preds}=={min(g.orbit(s)) for s,_,_ in np.values()},'N predecessor set differs')
    # 4. Exact maxima and N/E composition against the boundary retrograde (computed, not a premise above).
    states=list(pm.all_states());lab=pm.center_levels(states)
    exact={k:(max([0]+[lab[s][1] for s in states if s in lab and g.kind(s)==k and lab[s][0]=='W']),
              max([0]+[lab[s][1] for s in states if s in lab and g.kind(s)==k and lab[s][0]=='L'])) for k in 'ABSNE'}
    require(exact==bounds,'Declared bounds are not the exact maxima')
    for n,(v,k) in level.items():
        for x in SYMS:
            u=g.transform(table[n],x);require(lab.get(u)==(v,k),'Certified level differs from retrograde: '+n)
    s_wl={s for s in states if g.kind(s)=='S' and s in lab and lab[s][1]>=1}
    f_orbit={g.transform(F[n][0],x) for n in F for x in SYMS}
    require(s_wl==f_orbit,'S non-immediate wins/losses are not the F orbit')
    compared=None
    if compare:
        with (ROOT/'results/tablebase.tsv').open(encoding='utf8',newline='') as stream:
            stored={(g.cells(r['black']),g.cells(r['gray']),int(r['turn'])):r['pass_value']
                    for r in csv.DictReader(stream,delimiter='\t') if r['terminal']=='0'}
        for s in states:require(stored[s]==(lab[s][0] if s in lab else 'D'),'Stored W/D/L differs')
        compared=len(states)
    stage=Counter((F[n][2],level[n][1]) for n in F)
    sources={name:digest(ROOT/name) for name in INPUTS}
    sources[str(proof)]=digest(proof);sources[str(Path(__file__).resolve())]=digest(Path(__file__).resolve())
    if compare:sources['results/tablebase.tsv']=digest(ROOT/'results/tablebase.tsv')
    return {'status':'PASS','python':sys.version,'platform':platform.platform(),'optimization':sys.flags.optimize,
            'bounds':{k:{'win':v[0],'loss':v[1]} for k,v in bounds.items()},
            'F_levels':dict(Counter(f'{v[0]}{v[1]}' for n,v in level.items() if n in F)),
            'win_rows':len(tw),'residual_rows':len(tr),'B_rows':len(bx),'B_residual_rows':len(br),
            'N_predecessor_representatives':len(np),'F_stage_equals_level':sum(c for (a,b),c in stage.items() if a==b),
            'F_level_exceeds_stage_by_one':sum(c for (a,b),c in stage.items() if b==a+1),
            'premises':['Lemma 1','Theorem 4 (with Lemmas 2, 3)','Theorem 11 exception list (geometric)',
                        'for N/E bounds only (TB1-global): the DZ classification, checked separately; old Theorem 31/32/EC-5 draw parts not used'],
            'completed_B_classification_used':False,'draw_results_used_in_win_loss_checks':False,
            'boundary_retrograde_comparison':'PASS','tablebase_comparison':'PASS' if compare else 'NOT_RUN',
            'compared_states':compared,'natural_language_formalization':'NOT_RUN','input_sha256':sources}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof',type=Path,default=ROOT/'proofs/THREAT_BOUNDARY.md')
    parser.add_argument('--no-tablebase-comparison',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();proof=args.proof.resolve()
    output=guard_output_file(args.output,inputs=[ROOT/'proofs',ROOT/'results',ROOT/'verification',proof,*(ROOT/p for p in INPUTS)])
    result=check(proof,not args.no_tablebase_comparison)
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print('PASS: all W/L within 6 plies of the ejection/center boundary; F 70 types by 21 win rows + 6 residual rows; B 7 exceptions')


if __name__=='__main__':main()
