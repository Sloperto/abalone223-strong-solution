"""Independent review engine. Standard library; no project imports.

The labeled geometry is reconstructed from Gutstadt et al., Fig. 6, rotated
into the project's printed orientation. Movement is implemented by selecting
subsets of a player's pieces, testing contiguity geometrically, and translating
an explicit board occupancy. It does not use project move generators, stored
successors, or outcome data to generate or solve the game.
"""
from __future__ import annotations
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
import argparse,gzip,json,hashlib,platform,sys,time

LETTERS='abcdefghij'
XY=dict(zip(LETTERS,[(0,0),(1,0),(2,0),(-1,1),(0,1),(1,1),(2,1),(-1,2),(0,2),(1,2)]))
AT={p:c for c,p in XY.items()}
DIRECTIONS=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
State=tuple[str,str,int]

def require(cond:bool,msg:str)->None:
    if not cond: raise ValueError(msg)

def parse(text:str)->State:
    a,rest=text.split('/'); b,_,turn=rest.partition(';')
    require(len(a)==len(set(a))==3 and len(b)==len(set(b))==3 and not set(a)&set(b),f'invalid state {text}')
    require(set(a+b)<=set(LETTERS) and turn in ('','B','G'),f'invalid state {text}')
    return ''.join(sorted(a)),''.join(sorted(b)),int(turn=='G')

def text(s:State)->str: return s[0]+'/'+s[1]+';'+'BG'[s[2]]

def step(c:str,d:tuple[int,int])->str|None:
    x,y=XY[c]; dx,dy=d
    return AT.get((x+dx,y+dy))

def normalized(s:State,code:str='I')->State:
    swap='C' in code
    code=code.replace('C','') or 'I'
    def mapchar(c:str)->str:
        x,y=XY[c]
        if code=='L': p=(2-x-y,y)
        elif code=='H': p=(x+y-1,2-y)
        elif code=='R': p=(1-x,2-y)
        elif code=='I': p=(x,y)
        else: raise ValueError(code)
        return AT[p]
    a,b=(''.join(sorted(mapchar(c) for c in side)) for side in s[:2])
    return (b,a,1-s[2]) if swap else (a,b,s[2])

def orbit(s:State,swap=True)->set[State]:
    return {normalized(s,k+('C' if c else '')) for k in 'ILHR' for c in ((0,1) if swap else (0,))}

def category(s:State)->str:
    b,g,t=s; nb=len(set(b)&set('ef')); ng=len(set(g)&set('ef'))
    if nb==2 or ng==2:return 'A'
    if nb==ng==1:return 'S'
    if nb+ng==0:return 'E'
    return 'B' if (nb,ng)[t] else 'N'

@lru_cache(None)
def legal(s:State)->dict[str,dict]:
    b,g,t=s
    if len(b)!=3 or len(g)!=3:return {}
    own=set(s[t]); enemy=set(s[1-t]); board={c:t for c in own}|{c:1-t for c in enemy}
    result={}
    for size in (1,2,3):
        for group_tuple in combinations(sorted(own),size):
            group=set(group_tuple)
            axes=set()
            if size>1:
                # Every member must be one of start,start+d,...,start+(n-1)d.
                for d in DIRECTIONS:
                    for start in group:
                        chain=[start]
                        for _ in range(size-1):
                            nxt=step(chain[-1],d)
                            if nxt is None:break
                            chain.append(nxt)
                        if len(chain)==size and set(chain)==group:axes.add(d)
                if not axes:continue
            for d in DIRECTIONS:
                dest={step(c,d) for c in group}
                if None in dest:continue
                entering=dest-group
                if entering&own:continue
                hit=entering&enemy
                pushed=[]; ejected=False
                if hit:
                    if d not in axes or len(hit)!=1:continue
                    cursor=next(iter(hit))
                    while cursor in enemy:
                        pushed.append(cursor); cursor=step(cursor,d)
                    if len(pushed)>=size or cursor in own:continue
                    ejected=cursor is None
                after={c:v for c,v in board.items() if c not in group and c not in pushed}
                for c in pushed:
                    nxt=step(c,d)
                    if nxt is not None:after[nxt]=1-t
                for c in dest:after[c]=t
                nb=''.join(sorted(c for c,v in after.items() if v==0))
                ng=''.join(sorted(c for c,v in after.items() if v==1))
                nxt=(nb,ng,1-t)
                require(len(nxt[t])==3 and len(nxt[1-t])==3-int(ejected),'piece count')
                tag=''.join(group_tuple)+'→'+''.join(sorted(dest))
                action={'state':nxt,'ejection':ejected,'pushed':''.join(sorted(pushed)),'direction':d,'group':''.join(group_tuple),'destination':''.join(sorted(dest))}
                require(tag not in result or result[tag]==action,'ambiguous action')
                result[tag]=action
    return result

def successors(s:State,policy='pass')->set[State]:
    actual={a['state'] for a in legal(s).values()}
    return actual or ({(s[0],s[1],1-s[2])} if policy=='pass' and len(s[0])==len(s[1])==3 else set())

def ejection(s:State,tag:str)->bool:
    import re
    m=re.search(r'([a-j]{2,3})⇒([a-j])',tag)
    require(m is not None,'malformed ejection '+tag)
    return any(a['ejection'] and a['group']==m[1] and a['pushed']==m[2] for a in legal(s).values())

def safe_center(s:State,action:str)->bool:
    a=legal(s).get(action)
    if not a or a['ejection']:return False
    t=a['state']; p=s[2]
    return set('ef')<=set(t[p]) and not any(x['ejection'] for x in legal(t).values())

def all_states()->list[State]:
    return [( ''.join(b),''.join(g),t) for b in combinations(LETTERS,3) for g in combinations(sorted(set(LETTERS)-set(b)),3) for t in (0,1)]

def solve(states:list[State],policy:str)->tuple[dict,dict,dict]:
    adj={s:successors(s,policy) for s in states}
    terminals=set().union(*adj.values())-set(states)
    values={s:'L' for s in terminals}; distance={s:0 for s in terminals}
    if policy=='loss':
        for s in states:
            if not adj[s]:values[s]='L';distance[s]=0
    unknown=set(states)-values.keys()
    layers=[]
    while True:
        pending={}
        for s in unknown:
            children=adj[s]
            losses=[distance[c] for c in children if values.get(c)=='L']
            if losses:pending[s]=('W',1+min(losses))
            elif children and all(values.get(c)=='W' for c in children):pending[s]=('L',1+max(distance[c] for c in children))
        if not pending:break
        layers.append(len(pending))
        for s,(v,d) in pending.items():values[s]=v;distance[s]=d
        unknown-=pending.keys()
    for s in unknown:values[s]='D';distance[s]=None
    for s in states:
        ch=adj[s];v=values[s];d=distance[s]
        if not ch:require(v==('L' if policy=='loss' else 'D'),'immobility outcome');continue
        if v=='W':require(d==1+min(distance[c] for c in ch if values[c]=='L'),'min DTM')
        elif v=='L':require(all(values[c]=='W' for c in ch) and d==1+max(distance[c] for c in ch),'max DTM')
        else:require(all(values[c]!='L' for c in ch) and any(values[c]=='D' for c in ch),'draw closure')
    return values,distance,{'counts':dict(Counter(values[s] for s in states)),'maximum_dtm':max(d for d in distance.values() if d is not None),'layers':layers}

def run(repo:Path,output:Path)->dict:
    start=time.monotonic(); states=all_states()
    graph=json.loads(gzip.decompress((repo/'results/full_graph.json.gz').read_bytes()))
    cert=json.loads(gzip.decompress((repo/'results/certificate.json.gz').read_bytes()))
    decode=lambda x:(''.join(c for i,c in enumerate(LETTERS) if x[0]>>i&1),''.join(c for i,c in enumerate(LETTERS) if x[1]>>i&1),x[2])
    indexed=[decode(s) for s in graph['states']]
    require(set(states)==set(indexed[:graph['active_count']]),'active state set mismatch')
    terminals=set(); edges=0;action_count=0; checked_witnesses=0;immobile=[]
    for i,s in enumerate(indexed):
        moves=legal(s); dest={x['state'] for x in moves.values()}
        require(dest=={indexed[j] for j in graph['successors'][i]},'edge mismatch '+text(s))
        if i>=8400:require(not moves,'terminal continuing');continue
        edges+=len(dest);action_count+=len(moves);terminals|={t for t in dest if len(t[0])!=3 or len(t[1])!=3}
        if not dest:immobile.append(text(s))
        for j,a in graph['actions'][i].items():
            tag=a['group']+'→'+a['destination']; actual=moves.get(tag)
            require(actual is not None and actual['state']==indexed[int(j)] and actual['pushed']==a['pushed'] and actual['ejection']==a['ejection'] and actual['direction']==tuple(a['direction']),'witness mismatch '+text(s)+' '+tag)
            checked_witnesses+=1
    require(terminals==set(indexed[8400:]),'terminal set mismatch')
    report={'status':'PASS','implementation':'independent subset/occupancy rules and synchronous attractor layers; no project imports','python':sys.version,'platform':platform.platform(),'active_states':len(states),'geometric_edges':edges,'unmerged_actions':action_count,'stored_action_witnesses_checked':checked_witnesses,'terminal_states':len(terminals),'immobile':immobile,'policies':{}}
    all_values={};all_dtm={}
    for policy in ['pass','loss','draw']:
        v,d,stats=solve(states,policy)
        vc=[text(s) for i,s in enumerate(indexed) if cert['policies'][policy]['value'][i]!=v[s]]
        dc=[text(s) for i,s in enumerate(indexed) if cert['policies'][policy]['dtm'][i]!=d[s]]
        require(not vc and not dc,f'{policy} WDL/DTM mismatch {vc[:2]} {dc[:2]}')
        stats.update(wdl_compared=len(indexed),dtm_compared=len(indexed),wdl_mismatches=len(vc),dtm_mismatches=len(dc))
        report['policies'][policy]=stats;all_values[policy]=v;all_dtm[policy]=d
    report['class_counts']={c:dict(Counter(all_values['pass'][s] for s in states if category(s)==c)) for c in ['A','B','S','N','E']}
    report['dtm_policy_differences']={p:[{'state':text(s),'pass':all_dtm['pass'][s],p:all_dtm[p][s]} for s in states if all_dtm['pass'][s]!=all_dtm[p][s]] for p in ['loss','draw']}
    report['seconds']=time.monotonic()-start
    output.write_text(json.dumps(report,ensure_ascii=False,indent=2))
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('repository',type=Path);p.add_argument('--output',type=Path,default=Path('independent_review.json'));a=p.parse_args()
    r=run(a.repository,a.output);print(json.dumps({k:v for k,v in r.items() if k!='dtm_policy_differences'},ensure_ascii=False,indent=2))
