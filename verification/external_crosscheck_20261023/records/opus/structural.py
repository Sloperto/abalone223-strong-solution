exec(open('rdef.py').read().split("# compare with Lean")[0].replace("print(","(lambda *a,**k:None)("))
import json
from collections import Counter
D=json.load(open('indep.json'))
def key(b,w,t):return '%s/%s;%s'%(''.join(sorted(b)),''.join(sorted(w)),'BG'[t])
def kind(b,w,t):
    ab,aw=b&C,w&C
    if len(ab)==2 or len(aw)==2:return 'A'
    if ab and aw:return 'S'
    if not ab and not aw:return 'E'
    return 'B' if (ab if t==0 else aw) else 'N'
ST=[]
for bb in combinations(CELLS,3):
    for ww in combinations([c for c in CELLS if c not in bb],3):
        for t in (0,1): ST.append((frozenset(bb),frozenset(ww),t))
def mv(s):
    b,w,t=s;me,op=(b,w) if t==0 else (w,b)
    return me,op
def succ(s):
    b,w,t=s;me,op=mv(s);out=[];term=False
    for m2,o2 in moves(me,op):
        if len(o2)<3: term=True;continue
        out.append((m2,o2,1-t) if t==0 else (o2,m2,1-t))
    if not out and not term: out=[(b,w,1-t)]
    return term,out
def C0(s): me,op=mv(s); return imm(me,op) or C<=me
def C1(s): me,op=mv(s); return safe_center(me,op)
def Q(s):
    if C0(s):return False
    term,out=succ(s)
    return not term and all(C0(t) or C1(t) for t in out)
# B candidates
Bc=[s for s in ST if kind(*s)=='B' and not C0(s) and not C1(s)]
print('B candidates',len(Bc),Counter(D[key(*s)][0] for s in Bc))
# S structural
Sstates=[s for s in ST if kind(*s)=='S']
def sym(lst):
    out=set()
    for k in lst:
        bw,tt=k.split(';');b,w=bw.split('/')
        for s_ in 'ILHR':
            B_,W_=tr(b,s_),tr(w,s_)
            out.add((B_,W_,0 if tt=='B' else 1)); out.add((W_,B_,1 if tt=='B' else 0))
    return out
HL=sym(['aeh/cfj;B','ace/fgj;B','afh/deg;B']);HW=sym(['aei/cfj;B'])
LS={s for s in Sstates if Q(s)}|(HL&set(Sstates))
WS={s for s in Sstates if C0(s) or C1(s) or any(t in Q_set for t in succ(s)[1])} if False else None
Qset={s for s in ST if Q(s)}
WS={s for s in Sstates if C0(s) or C1(s) or any(t in Qset for t in succ(s)[1])}|(HW&set(Sstates))
truth=lambda v:{s for s in Sstates if D[key(*s)][0]==v}
print('S: L_S',len(LS),LS==truth('L'),' W_S',len(WS),WS==truth('W'))
V={s:D[key(*s)][0] for s in ST}
Ns=[s for s in ST if kind(*s)=='N'];Es=[s for s in ST if kind(*s)=='E']
print('N succ kinds',Counter(kind(*t) for s in Ns for t in succ(s)[1]))
WN={s for s in Ns if imm(*mv(s)) or any(V[t]=='L' and kind(*t) in 'BS' for t in succ(s)[1])}
LN={s for s in Ns if s not in WN and all(V[t]=='W' and kind(*t) in 'BS' for t in succ(s)[1])}
print('N',len(WN),len(LN),WN=={s for s in Ns if V[s]=='W'},LN=={s for s in Ns if V[s]=='L'})
WE={s for s in Es if imm(*mv(s)) or any(V[t]=='L' and kind(*t) in 'AN' for t in succ(s)[1])}
W_all={s for s in ST if V[s]=='W' and kind(*s)!='E'}|WE
LE={s for s in Es if s not in WE and all(t in W_all for t in succ(s)[1])}
print('E',len(WE),len(LE),WE=={s for s in Es if V[s]=='W'},LE=={s for s in Es if V[s]=='L'})
