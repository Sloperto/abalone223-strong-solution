"""Independent solver written from the natural-language rules only (not from repo code)."""
from itertools import combinations
from collections import Counter
# hex board rows: "a b c" offset, "d e f g", "h i j" offset -> cube-ish axial coords
POS={'a':(0,0),'b':(1,0),'c':(2,0),'d':(-1,1),'e':(0,1),'f':(1,1),'g':(2,1),'h':(-1,2),'i':(0,2),'j':(1,2)}
CELLS='abcdefghij'; AT={v:k for k,v in POS.items()}
DIRS=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
def nb(c,d):
    x,y=POS[c];return AT.get((x+d[0],y+d[1]))
# groups: single, and straight contiguous 2/3 along any direction (dedupe as sets with axis)
groups=set()
for c in CELLS:
    groups.add((frozenset([c]),None))
    for d in DIRS[::2]:  # (1,0),(0,1),(1,-1) representatives
        n1=nb(c,d)
        if n1:
            groups.add((frozenset([c,n1]),d))
            n2=nb(n1,d)
            if n2: groups.add((frozenset([c,n1,n2]),d))
def along(d,ax): return ax is not None and (d==ax or d==(-ax[0],-ax[1]))
def moves(me,op):
    """me, op: frozensets. returns list of (me',op') ; op' may have 2 marbles (ejection)."""
    out=set()
    for g,ax in groups:
        if not g<=me: continue
        for d in DIRS:
            dest=[nb(c,d) for c in g]
            if None in dest: continue        # own marble cannot leave the board
            new=set(dest)-g                  # newly entered cells
            if new & me: continue            # blocked by own marble outside group
            if not (new & op):
                out.add((frozenset((me-g)|set(dest)),op)); continue
            if not along(d,ax): continue     # broadside cannot push
            (front,)=new
            run=[];c=front
            while c is not None and c in op: run.append(c);c=nb(c,d)
            if c is not None and c in me: continue   # blocked behind
            if len(run)>=len(g): continue            # need strict superiority
            shifted={nb(x,d) for x in run}-{None}
            out.add((frozenset((me-g)|set(dest)),frozenset((op-set(run))|shifted)))
    return out
states=[]
for b in combinations(CELLS,3):
    rest=[c for c in CELLS if c not in b]
    for w in combinations(rest,3):
        for t in (0,1): states.append((frozenset(b),frozenset(w),t))
idx={s:i for i,s in enumerate(states)}
def succ(s):
    b,w,t=s
    me,op=(b,w) if t==0 else (w,b)
    res=[];term=False
    for m2,o2 in moves(me,op):
        if len(o2)<3: term=True;continue
        nb_,nw=(m2,o2) if t==0 else (o2,m2)
        res.append((nb_,nw,1-t))
    if not res and not term: res=[(b,w,1-t)]   # forced pass
    return term,res
S={s:succ(s) for s in states}
val={};dist={}
for s,(term,_) in S.items():
    if term: val[s]='W';dist[s]=1
pred={s:[] for s in states}
for s,(term,res) in S.items():
    for t in res: pred[t].append(s)
remaining={s:len(S[s][1]) for s in states}
frontier=[s for s in val]
# retrograde by layers with exact DTM (min for win, max for loss)
k=1
changed=True
while changed:
    changed=False
    for s in states:
        if s in val: continue
        term,res=S[s]
        lossmoves=[dist[t] for t in res if val.get(t)=='L']
        if lossmoves:
            val[s]='W';dist[s]=1+min(lossmoves);changed=True;continue
        if res and all(val.get(t)=='W' for t in res):
            val[s]='L';dist[s]=1+max(dist[t] for t in res);changed=True
# iterate until stable distances (Bellman-style fix for ordering issues)
for _ in range(50):
    ch=False
    for s in states:
        if s not in val or S[s][0]:continue
        res=S[s][1]
        if val[s]=='W': nd=1+min(dist[t] for t in res if val.get(t)=='L')
        else: nd=1+max(dist[t] for t in res)
        if nd!=dist[s]: dist[s]=nd;ch=True
    if not ch:break
for s in states: val.setdefault(s,'D')
c=Counter(val.values());print('WDL',c['W'],c['D'],c['L'])
mx=max(dist.values());print('max dist',mx,'count',sum(1 for v in dist.values() if v==mx))
print('passes',sum(1 for s,(term,res) in S.items() if not term and res==[(s[0],s[1],1-s[2])] and not moves(*( (s[0],s[1]) if s[2]==0 else (s[1],s[0]) ))))
print('raw edges',sum(len(r)+(1 if t else 0) for t,r in S.values()))
import json
json.dump({'%s/%s;%s'%(''.join(sorted(b)),''.join(sorted(w)),'BG'[t]):[val[(b,w,t)],dist.get((b,w,t))] for (b,w,t) in states},open('/tmp/claude-0/-home-claude/210c1da1-2628-5596-a7a1-0e64863e81f9/scratchpad/indep/indep.json','w'))
