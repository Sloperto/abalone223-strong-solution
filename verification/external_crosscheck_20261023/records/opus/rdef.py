"""Independent implementation of v1 R0 ∪ C from the prose of LEMMA_R_INVARIANT §1–2 / v1.1 §7."""
import re
from collections import Counter
from itertools import combinations
exec(open('solver.py').read().split('states=[]')[0])
PAIRS=[('ab','c'),('bc','a'),('hi','j'),('ij','h'),('ae','i'),('ei','a'),('bf','j'),('fj','b'),('be','h'),('eh','b'),('cf','i'),('fi','c'),('ef','d'),('ef','g')]
C=frozenset('ef')
def victims(att,vic): return {v for p,v in PAIRS if set(p)<=att and v in vic}
def imm(att,vic): return bool(victims(att,vic))
def safe_center(me,op):
    """mover me has a move taking both centers leaving opponent no immediate ejection"""
    for m2,o2 in moves(me,op):
        if len(o2)<3: continue
        if C<=m2 and not imm(o2,m2): return True
    return False
def black_succ(b,w):
    out={(m2,o2) for m2,o2 in moves(b,w)}
    if not out: out={(b,w)}  # forced pass
    return out
def classify(b,w):
    if imm(b,w) or C<=b: return 'W0'
    if C<=w: return 'L0'
    v=victims(w,b); ct=safe_center(w,b)
    if len(v)>=2: return 'I'
    if len(v)==1: return 'III' if ct else 'II'
    return 'IV' if ct else 'V'
def answers(b,w):
    A=set()
    for b2,w2 in black_succ(b,w):
        if len(w2)<3: continue
        if imm(w2,b2) or C<=w2 or safe_center(w2,b2): continue
        A.add((b2,w2))
    return A
MAPS=dict(zip('ILHR',('abcdefghij','cbagfedjih','hijdefgabc','jihgfedcba')))
def tr(X,s): return frozenset(MAPS[s][CELLS.index(x)] for x in X)
def copies(lst):
    out=set()
    for k in lst:
        b,w=k.split('/')
        for s in 'ILHR': out.add((tr(b,s),tr(w,s)))
    return out
X=copies(['adi/cfj','aeh/cfj','afh/deg'])
BR=copies(['ace/bfg','ace/fgh','abj/fgi'])
R0=set();cnt=Counter()
for bb in combinations(CELLS,3):
    rest=[c for c in CELLS if c not in bb]
    for ww in combinations(rest,3):
        b,w=frozenset(bb),frozenset(ww)
        k=classify(b,w)
        if k in ('W0','L0','I'):continue
        n=len(answers(b,w))
        if (k in ('II','V') and n>=1 and (b,w) not in X) or (k in ('III','IV') and n>=2):
            R0.add((b,w));cnt[k]+=1
print('R0',dict(cnt),len(R0),'X',len(X),'C',len(BR),'C∩R0',len(BR&R0))
R=R0|BR;print('R0∪C',len(R))
# breakdown 740/432/612 and OE/EE
safe=sum(1 for b,w in R if safe_center(b,w))
one=sum(1 for b,w in R if not safe_center(b,w) and (b&C))
outer=[(b,w) for b,w in R if not safe_center(b,w) and not (b&C)]
print('safe-center',safe,'one-center',one,'outer',len(outer),'OE',sum(1 for b,w in outer if w&C),'EE',sum(1 for b,w in outer if not (w&C)))
# compare with Lean table
txt=open('/tmp/claude-0/-home-claude/210c1da1-2628-5596-a7a1-0e64863e81f9/scratchpad/xc/pkg/abalone223_strong_solution/formal/Abalone/RSourceTable.lean').read()
val=int(re.search(r'table : Nat := 0x([0-9a-f]+)',txt).group(1),16)
from math import comb
def rank(cells): return sum(comb(i,k+1) for k,i in enumerate(sorted(CELLS.index(c) for c in cells)))
tab={(b,w) for bb in combinations(CELLS,3) for ww in combinations([c for c in CELLS if c not in bb],3)
     for b,w in [(frozenset(bb),frozenset(ww))] if (val>>(240*rank(b)+2*rank(w)))&1}
print('table bits (black turn)',len(tab),'gray-turn bits',sum(1 for i in range(8400) if i%2 and (val>>i)&1))
print('mine==table',R==tab,'only mine',len(R-tab),'only table',len(tab-R))
