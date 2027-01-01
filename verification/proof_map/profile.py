"""Compute the quantitative profile behind docs/PROOF_MAP.ko.md.

1. Center-boundary retrograde: the boundary is an immediate ejection (Lemma 1) or
   ownership of both centers (Theorem 4). Levels count plies to that boundary when
   the winner hurries and the loser delays. States never labelled are the draws.
2. Shape coverage of the draws by the seven shape-nonloss classes (PK5).
3. Markdown table rows per proof chapter and section (reading-size proxy).

Only the rules, Lemma 1 and Theorem 4 are used for (1). The tablebase is read
only afterwards, to compare W/D/L and to relate levels to stored DTM (an
observation, not a proof of distances).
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
from verification.defender_shape_classification import check as pk
from extensions.v3.code.io_utils import guard_output_file

require=g.require
CENTER={4,5}
INPUTS=['independent.py','solve.py','verification/split_tactics_compression/check.py',
        'verification/defender_shape_classification/check.py','proofs/DEFENDER_SHAPE_CLASSIFICATION.md',
        'extensions/v3/code/io_utils.py']
CHAPTERS=['PROOFS.md','PROOF_FOUNDATIONS.md','ANCHOR_REGION.md','DEFENDER_TACTICS.md','DEFENDER_REGION.md',
          'DEFENDER_CORE.md','DEFENDER_SHUTTLE.md','DEFENDER_SHAPES.md','DEFENDER_SHAPE_CLASSIFICATION.md',
          'CENTER_REDUCTION.md','SPLIT_TACTICS.md','SPLIT_TACTICS_COMPRESSED.md','SPLIT_DRAW_REGION.md',
          'SPLIT_DRAW_FINITE_REDUCTION.md','NONOWNER_SOLUTION.md','EMPTY_CENTER_SOLUTION.md',
          'EMPTY_CENTER_ONE_STEP.md','EXACT_DISTANCE.md','NO_MOVE_RULES.md','distance_proof/COVERAGE.md']
# Expected profile (class, value, level) -> count; a change must be deliberate.
EXPECTED_LEVELS={
    'A':{('L',0):520,('W',0):600},
    'B':{('L',1):8,('W',0):968,('W',1):1152,('W',3):24,('W',4):16},
    'S':{('L',1):72,('L',2):128,('L',4):16,('W',0):520,('W',1):160,('W',2):80,('W',3):76,('W',5):8},
    'N':{('L',1):208,('L',2):404,('L',3):144,('L',4):152,('W',0):320,('W',2):48,('W',3):144,('W',5):28},
    'E':{('L',3):16,('L',4):24,('L',6):8,('W',0):240,('W',1):168,('W',2):32,('W',3):208,('W',4):40,('W',5):48},
}
EXPECTED_DRAWS={'A':0,'B':72,'S':620,'N':792,'E':336}
EXPECTED_SHAPE={'one_side':712,'both_sides':56}


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def all_states():
    for b in combinations(range(10),3):
        for w in combinations([i for i in range(10) if i not in b],3):
            for t in (0,1):yield (b,w,t)


def center_levels(states):
    """Retrograde from the ejection/center boundary; returns {state:(value,level)}."""
    lab={}
    for s in states:
        m=s[2]
        if g.immediate(s) or CENTER<=set(s[m]):lab[s]=('W',0)
        elif CENTER<=set(s[1-m]):lab[s]=('L',0)
    succ={}
    for s in states:
        ts=g.moves(s)
        succ[s]=list(ts) if ts else [(s[0],s[1],1-s[2])]  # forced pass
    level=0
    while True:
        level+=1;new={}
        for s in states:
            if s in lab:continue
            ts=succ[s]
            if any(t in lab and lab[t][0]=='L' for t in ts):new[s]=('W',level)
            elif all(t in lab and lab[t][0]=='W' for t in ts):new[s]=('L',level)
        if not new:break
        lab.update(new)
    return lab


def table_rows():
    out={}
    for name in CHAPTERS:
        cur='(top)';sec=Counter()
        for line in (ROOT/'proofs'/name).read_text(encoding='utf8').splitlines():
            if line.startswith('#'):cur=line.strip('# ').strip();continue
            if line.startswith('|') and not re.match(r'^\|\s*:?-',line):sec[cur]+=1
        out[name]={'total':sum(sec.values()),'sections':dict(sec)}
    return out


def check(compare=True):
    states=list(all_states())
    require(len(states)==8400,'State count differs')
    lab=center_levels(states)
    prof={k:Counter() for k in 'ABSNE'};draws=Counter()
    for s in states:
        if s in lab:prof[g.kind(s)][lab[s]]+=1
        else:draws[g.kind(s)]+=1
    require({k:dict(v) for k,v in prof.items()}==EXPECTED_LEVELS,'Center-boundary profile differs')
    require({k:draws[k] for k in 'ABSNE'}==EXPECTED_DRAWS,'Undetermined (draw) counts differ')
    max_level=max(v[1] for v in lab.values())
    # Shape coverage of draws by K1–K7 (PK5): black side, and gray side by color exchange.
    classes=pk.read(ROOT/'proofs/DEFENDER_SHAPE_CLASSIFICATION.md')[0]
    good={b for word,_,_ in classes.values() for b in pk.orbit(word)}
    require(len(good)==22,'Shape class count differs')
    def shape_safe(s):return s[0] in good and (s[2]==0 or not g.immediate(s))
    cov=Counter()
    for s in states:
        if s in lab:continue
        a=shape_safe(s);b=shape_safe(g.transform(s,'IC'))
        cov['one_side']+=a or b;cov['both_sides']+=a and b
    require(dict(cov)==EXPECTED_SHAPE,'Shape coverage differs')
    compared=None;dtm_by_level=None;dtm12=None
    if compare:
        stored={};dtm={}
        with (ROOT/'results/tablebase.tsv').open(encoding='utf8',newline='') as stream:
            for row in csv.DictReader(stream,delimiter='\t'):
                if row['terminal']!='0':continue
                s=(g.cells(row['black']),g.cells(row['gray']),int(row['turn']))
                stored[s]=row['pass_value']
                if row['pass_value']!='D':dtm[s]=int(row['pass_dtm'])
        for s in states:
            require(stored[s]==(lab[s][0] if s in lab else 'D'),'Stored W/D/L differs from the boundary retrograde')
        compared=len(states)
        dtm_by_level={str(c):max(dtm[s] for s in lab if lab[s][1]==c) for c in range(max_level+1)}
        dtm12=dict(Counter(str(lab[s][1]) for s in lab if dtm[s]==12))
    sources={name:digest(ROOT/name) for name in INPUTS}
    sources[str(Path(__file__).resolve())]=digest(Path(__file__).resolve())
    for name in CHAPTERS:sources['proofs/'+name]=digest(ROOT/'proofs'/name)
    if compare:sources['results/tablebase.tsv']=digest(ROOT/'results/tablebase.tsv')
    return {'status':'PASS','python':sys.version,'platform':platform.platform(),'optimization':sys.flags.optimize,
            'boundary':'immediate ejection (Lemma 1) or both centers owned (Theorem 4); forced pass when immobile',
            'center_levels':{k:{f'{v}{d}':c for (v,d),c in sorted(p.items())} for k,p in prof.items()},
            'max_center_level':max_level,'undetermined_draws':dict(draws),
            'draw_shape_coverage':dict(cov),
            'tablebase_comparison':'PASS' if compare else 'NOT_RUN','compared_states':compared,
            'observed_max_dtm_by_center_level':dtm_by_level,'observed_center_level_of_dtm12':dtm12,
            'dtm_relation_status':'observation only; not a distance proof',
            'table_rows_per_chapter':table_rows(),'input_sha256':sources}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-tablebase-comparison',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    output=guard_output_file(args.output,inputs=[ROOT/'proofs',ROOT/'results',ROOT/'verification',ROOT/'docs',
                                                *(ROOT/p for p in INPUTS)])
    result=check(not args.no_tablebase_comparison)
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print(f"PASS: W/L decided within {result['max_center_level']} plies of the ejection/center boundary; 1,820 draws; shape coverage 712/56")


if __name__=='__main__':main()
