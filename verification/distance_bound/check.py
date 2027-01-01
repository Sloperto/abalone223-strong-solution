"""Check the distance-12 upper bound: boundary distance (TB1) plus central conversion (v3).

Boundary costs are the v3 uniform bounds (a premise). Local bounds use only the
one-move concession tests of TB1. Levels are the TB1 boundary distances (the
boundary retrograde, whose agreement with the TB1 certificate is checked there).
Stored distances are compared only after all proof checks.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import platform
import re
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
sys.dont_write_bytecode=True
from verification.split_tactics_compression import check as g
from verification.defender_shape_classification.check import act
from verification.threat_boundary import check as tb
from verification.proof_map import profile as pm
from extensions.v3.code.io_utils import guard_output_file

require=g.require
CENTER={4,5}
SYMS=tb.SYMS
OWN={'achj':3,'bi':5,'dg':7};OPP={'achj':4,'bi':6,'dg':8}
INPUTS=['proofs/THREAT_BOUNDARY.md','extensions/v3/proofs/CENTRAL_CONTROL_THEOREM.ko.md','independent.py','solve.py',
        'verification/split_tactics_compression/check.py','verification/threat_boundary/check.py',
        'verification/defender_shapes/check.py','verification/defender_shape_classification/check.py',
        'verification/proof_map/profile.py','extensions/v3/code/io_utils.py']


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def insert(table,key,value):
    require(key not in table,'Duplicate certificate ID: '+key)
    table[key]=value


def third(cells):
    x=[c for c in cells if c not in CENTER];require(len(x)==1,'Not a center owner')
    letter=g.LETTERS[x[0]]
    return next(k for k in OWN if letter in k)


def kappa(s):
    """v3 boundary cost of a boundary state (side to move = s[2])."""
    m=s[2]
    if g.immediate(s):return 1
    if CENTER<=set(s[m]):return OWN[third(s[m])]
    require(CENTER<=set(s[1-m]),'Not a boundary state')
    return OPP[third(s[1-m])]


def build():
    states=list(pm.all_states());lab=pm.center_levels(states)
    succ={s:tb.successors(s) for s in states}

    @lru_cache(None)
    def local(s):
        v,k=lab[s]
        if k==0:return kappa(s)
        if v=='W' and k==1:
            return 1+min(kappa(t) for t in succ[s] if t in lab and lab[t]==('L',0))
        if v=='L' and k==1:
            require(all(tb.win0(t) for t in succ[s]),'L1 state without all-immediate concessions')
            return 1+max(kappa(t) for t in succ[s])
        if v=='L' and k==2:
            require(all(tb.win0(t) or tb.win1(t) for t in succ[s]),'L2 state without all concessions')
            return 1+max(local(t) for t in succ[s])
        return k+8
    return states,lab,succ,local


def check(proof,compare=True):
    rows={};cert=False
    for line in proof.read_text(encoding='utf8').splitlines():
        if not line.startswith('|'):cert=False;continue
        r=tuple(c.strip() for c in line.strip().strip('|').split('|'));name=r[0]
        if name=='ID':cert=r[1:3]==('국면','부류·값·경계 거리');continue
        if not cert or re.fullmatch(r':?-+:?',name):continue
        if not re.fullmatch(r'D\d\d',name):raise ValueError('Unknown certificate ID: '+name)
        require(len(r)==6 and r[3].isdecimal(),'Malformed bound row')
        m=re.fullmatch(r'([ABSNE]) ([WL])(\d)',r[2]);require(m is not None,'Malformed class column')
        insert(rows,name,(g.parse(r[1]),m[1],m[2],int(m[3]),int(r[3]),r[4],r[5]))
    states,lab,succ,local=build()
    # Lemma DB1: every W/L state with boundary distance <= 4 has a local bound <= 12.
    for s in lab:
        if lab[s][1]<=4:require(local(s)<=12,'Generic bound exceeds 12')
    defs={n:v[0] for n,v in rows.items()};bound={n:v[4] for n,v in rows.items()}

    def ref(t,text,limit):
        m=re.fullmatch(r'(D\d\d)\[([ILHR]C?)\]',text);require(m is not None,'Malformed reference')
        require(m[1] in defs,'Undefined reference')
        require(g.transform(t,m[2])==defs[m[1]],'Wrong reference coordinate or symmetry')
        require(bound[m[1]]<=limit,'Reference bound does not decrease')
    for n,(s,cls,v,k,b,move,just) in sorted(rows.items()):
        require(s[2]==0 and g.kind(s)==cls and lab.get(s)==(v,k),'Row class, value or boundary distance differs: '+n)
        require(b<=12,'Row bound exceeds 12')
        if v=='W':
            t=act(s,move);require(lab.get(t,('D',))[0]=='L','Winning move does not reach a loss: '+n)
            mm=re.fullmatch(r'국소 (\d+)',just)
            if mm:require(int(mm[1])==local(t) and local(t)<=b-1,'Local bound claim fails: '+n)
            else:ref(t,just,b-1)
        else:
            require(move=='ALL','Loss row must quantify over all moves')
            listed={}
            if just!='국소':
                for item in just.split(';'):
                    parts=item.strip().split(':');require(len(parts)==2,'Malformed residual')
                    t=act(s,parts[0]);require(t not in listed,'Duplicate opponent response')
                    ref(t,parts[1],b-1);listed[t]=parts[1]
            for t in succ[s]:
                if t in listed:continue
                require(not g.terminal(t) and t in lab and lab[t][0]=='W' and local(t)<=b-1,'Residual move set differs: '+n)
            require(all(local(t)>b-1 for t in listed),'Listed residual already has a local bound: '+n)
    covered=set()
    for n,(s,*_) in rows.items():covered|={g.transform(s,x) for x in SYMS}
    high={s for s in lab if lab[s][1]>=5}
    require(len(high)==92 and high<=covered,'Boundary distance 5-6 states not covered')
    # Exact min-max value with boundary costs (computed, not a premise): its maximum is 12.
    T={s:kappa(s) for s in lab if lab[s][1]==0}
    changed=True
    while changed:
        changed=False
        for s in lab:
            if lab[s][1]==0:continue
            if lab[s][0]=='W':
                c=[T[t] for t in succ[s] if t in T and lab[t][0]=='L'];val=1+min(c) if c else None
            else:
                val=1+max(T[t] for t in succ[s]) if all(t in T for t in succ[s]) else None
            if val is not None and T.get(s)!=val:T[s]=val;changed=True
    require(len(T)==len(lab) and max(T.values())==12,'Boundary-cost min-max bound differs')
    top=Counter(lab[s][1] for s in T if T[s]==12)
    compared=None;stored_max=None
    if compare:
        dtm={}
        with (ROOT/'results/tablebase.tsv').open(encoding='utf8',newline='') as stream:
            for r in csv.DictReader(stream,delimiter='\t'):
                if r['terminal']=='0' and r['pass_value']!='D':
                    dtm[(g.cells(r['black']),g.cells(r['gray']),int(r['turn']))]=int(r['pass_dtm'])
        require(set(dtm)==set(lab),'Stored decisive set differs')
        for s in lab:
            require(dtm[s]<=T[s],'Stored distance exceeds the proved bound')
            if lab[s][1]==0:require(dtm[s]<=kappa(s),'Stored distance exceeds the v3 boundary cost')
        for n,(s,*rest) in rows.items():require(dtm[s]<=rest[3],'Stored distance exceeds a row bound')
        stored_max=max(dtm.values());require(stored_max==12,'Stored maximum differs')
        require({s for s in lab if dtm[s]==12}=={s for s in lab if T[s]==12},'Distance-12 states differ from bound-12 states')
        compared=len(dtm)
    sources={name:digest(ROOT/name) for name in INPUTS}
    sources[str(proof)]=digest(proof);sources[str(Path(__file__).resolve())]=digest(Path(__file__).resolve())
    if compare:sources['results/tablebase.tsv']=digest(ROOT/'results/tablebase.tsv')
    return {'status':'PASS','python':sys.version,'platform':platform.platform(),'optimization':sys.flags.optimize,
            'rows':len(rows),'boundary_distance_5_6_states':len(high),'max_bound':12,
            'bound_12_states_by_boundary_distance':{str(k):v for k,v in sorted(top.items())},
            'premises':['TB1 boundary distances and concession tests','v3 central conversion bounds 3/5/7 and 4/6/8','Lemma 1'],
            'lower_bound':'not proved here; EXACT_DISTANCE Theorem 44','stored_max_dtm':stored_max,
            'tablebase_comparison':'PASS' if compare else 'NOT_RUN','compared_states':compared,
            'natural_language_formalization':'NOT_RUN','input_sha256':sources}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof',type=Path,default=ROOT/'proofs/DISTANCE_BOUND.md')
    parser.add_argument('--no-tablebase-comparison',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();proof=args.proof.resolve()
    output=guard_output_file(args.output,inputs=[ROOT/'proofs',ROOT/'results',ROOT/'verification',ROOT/'extensions',proof,*(ROOT/p for p in INPUTS)])
    result=check(proof,not args.no_tablebase_comparison)
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print('PASS: every decisive state ends within 12 plies (TB1 boundary + v3 conversion); 27 rows for boundary distance 5-6')


if __name__=='__main__':main()
