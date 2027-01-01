import json
from collections import Counter,defaultdict
exec(open('solver.py').read().split('states=[]')[0])
D=json.load(open('indep.json'))
def key(b,w,t):return '%s/%s;%s'%(''.join(sorted(b)),''.join(sorted(w)),'BG'[t])
def parse(k):
    bw,t=k.split(';');b,w=bw.split('/');return frozenset(b),frozenset(w),'BG'.index(t)
C={'e','f'}
def kind(b,w,t):
    ab,aw=b&C,w&C
    if len(ab)==2 or len(aw)==2:return 'A'
    if ab and aw:return 'S'
    if not ab and not aw:return 'E'
    mine=(ab if t==0 else aw)
    return 'B' if mine else 'N'
tab=defaultdict(Counter)
for k,(v,d) in D.items():
    b,w,t=parse(k);tab[kind(b,w,t)][v]+=1
for c in 'ABSNE':print(c,tab[c]['W'],tab[c]['D'],tab[c]['L'],sum(tab[c].values()))
# 14 ejection pairs completeness
PAIRS=['ab⇒c','bc⇒a','hi⇒j','ij⇒h','ae⇒i','ei⇒a','bf⇒j','fj⇒b','be⇒h','eh⇒b','cf⇒i','fi⇒c','ef⇒d','ef⇒g']
bad=0
for k in D:
    b,w,t=parse(k);me,op=(b,w) if t==0 else (w,b)
    geo=any(set(p.split('⇒')[0])<=me and p.split('⇒')[1] in op for p in PAIRS)
    act=any(len(o2)<3 for _,o2 in moves(me,op))
    bad+=geo!=act
print('ejection criterion mismatches',bad)
# non-ejecting pushes
pushes=set()
for k in D:
    b,w,t=parse(k);me,op=(b,w) if t==0 else (w,b)
    for m2,o2 in moves(me,op):
        if o2!=op and len(o2)==3:
            pushes.add((''.join(sorted(me-m2)),''.join(sorted(m2-me)),''.join(sorted(op-o2)),''.join(sorted(o2-op))))
print('non-ejecting push patterns',sorted(pushes))
# pairs/triples
pairs=sorted(''.join(sorted(g)) for g,ax in groups if len(g)==2);tri=sorted(''.join(sorted(g)) for g,ax in groups if len(g)==3)
print(len(pairs),' '.join(pairs));print(len(tri),' '.join(tri))
# center rho bounds
mx=defaultdict(int)
for k,(v,d) in D.items():
    b,w,t=parse(k)
    for own,col in ((b,0),(w,1)):
        if C<=own:
            third=next(iter(own-C))
            cls={'a':'corner','c':'corner','h':'corner','j':'corner','b':'bi','i':'bi','d':'dg','g':'dg'}[third]
            other=w if col==0 else b
            mover=(t==col)
            omove,oop=(other,own)
            if mover: mx[(cls,'owner')] = max(mx[(cls,'owner')], d); assert v=='W'
            else:
                imm=any(len(o2)<3 for _,o2 in moves(other,own))
                if imm: assert v=='W'
                else: assert v=='L'; mx[(cls,'waiting')]=max(mx[(cls,'waiting')],d)
print('center max DTM',dict(mx))
for k in ['aeh/cfj;B','ace/fgj;B','afh/deg;B','aei/cfj;B','ace/bfg;B','ace/fgh;B','aei/bfg;B','aei/fgh;B','afi/deh;B','bei/cfg;B','afg/cej;G','bef/aci;B','efg/abj;B','deg/afh;B','bde/cfg;B','abe/cfg;G']:
    print(k,D[k])
# 24 dist-12 = orbit of 3 roots under I/L/H/R x C
MAPS=dict(zip('ILHR',('abcdefghij','cbagfedjih','hijdefgabc','jihgfedcba')))
def tr(k,s,c):
    b,w,t=parse(k);f=lambda X:frozenset(MAPS[s][CELLS.index(x)] for x in X)
    b,w=f(b),f(w)
    return key(w,b,1-t) if c else key(b,w,t)
orb=set(tr(r,s,c) for r in ['abh/deg;B','ach/deg;B','chj/abd;B'] for s in 'ILHR' for c in (0,1))
twelve={k for k,(v,d) in D.items() if d==12}
print('24 orbit',len(orb),orb==twelve)
# value symmetry sanity
print('sym consistent',all(D[tr(k,s,c)][0]==D[k][0] and D[tr(k,s,c)][1]==D[k][1] for k in D for s in 'ILHR' for c in (0,1)))
