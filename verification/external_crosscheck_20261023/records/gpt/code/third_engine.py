"""Independent implementation of the 10-cell 3-v-3 first-ejection Abalone.
Does not import or execute project code; reads provided graph only for comparison.
Uses explicit coordinate translations of straight groups; fixed-point + finite-horizon
minimax independent of the submitted retrograde solver.
"""
import gzip,json,itertools,collections,time,pathlib,sys,re,math
ROOT=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path('.')
LOG=pathlib.Path(sys.argv[2]) if len(sys.argv)>2 else pathlib.Path('/mnt/data/abalone223_oct22_audit/third_engine_results.json')
g=json.load(gzip.open(ROOT/'results/full_graph.json.gz','rt'))
c=json.load(gzip.open(ROOT/'results/certificate.json.gz','rt'))['policies']['pass']
coords=((0,0),(1,0),(2,0),(-1,1),(0,1),(1,1),(2,1),(-1,2),(0,2),(1,2))
lookup={q:i for i,q in enumerate(coords)}
axes=((1,0),(0,1),(-1,1))
directions=axes+tuple((-u,-v) for u,v in axes)
ALL=(1<<10)-1
N=g['active_count'];states=[tuple(s) for s in g['states']];idx={s:i for i,s in enumerate(states)}
assert len(states)==10848 and N==8400 and len(idx)==10848
# Prove the submitted indexing universe is exactly the combinatorial 3+3 set.
triples=[sum(1<<i for i in grp) for grp in itertools.combinations(range(10),3)]
expected_universe={(b,w,t) for b in triples for w in triples if not b&w for t in (0,1)}
assert expected_universe==set(states[:N]) and len(expected_universe)==8400

def nb(cell,d):
 x,y=coords[cell];return lookup.get((x+d[0],y+d[1]))

# Enumerate all straight contiguous selections, no pre-computed rays / segments.
straight={frozenset((i,)) for i in range(10)}
for i in range(10):
 for axis in axes:
  j=nb(i,axis)
  if j is None:continue
  straight.add(frozenset((i,j)))
  k=nb(j,axis)
  if k is not None:straight.add(frozenset((i,j,k)))

MASK={group:sum(1<<i for i in group) for group in straight}

def generate(st):
 b,w,t=st;mine,opp=(b,w) if t==0 else (w,b)
 found={};all_witnesses=collections.defaultdict(set)
 def after(mnew,onew):return (mnew,onew,1-t) if t==0 else (onew,mnew,1-t)
 for group in straight:
  m=MASK[group]
  if m & mine!=m:continue
  for d in directions:
   dest=[nb(i,d) for i in group]
   if None in dest:continue
   ndest=set(dest);enter=ndest-group
   if any(mine>>a&1 for a in enter):continue
   push=any(opp>>a&1 for a in enter)
   omore=opp;pushed=set()
   if push:
    if len(group)==1 or len(enter)!=1:continue
    # Exactly inline direction: selected cells are a translated segment on this axis.
    if not all(any(nb(i,d)==j or nb(j,d)==i for j in group if i!=j) for i in group):continue
    front=next(iter(enter));cursor=front
    while cursor is not None and (opp>>cursor&1):
     pushed.add(cursor);cursor=nb(cursor,d)
    if not pushed or len(pushed)>=len(group):continue
    if cursor is not None and (mine>>cursor&1):continue
    omore=opp
    for x in pushed:omore &= ~(1<<x)
    for x in pushed:
     y=nb(x,d)
     if y is not None:omore |= 1<<y
   dm=sum(1<<x for x in ndest)
   newmine=(mine & ~m) | dm
   target=after(newmine,omore)
   if newmine.bit_count()!=3 or omore.bit_count() not in (2,3) or newmine&omore:raise RuntimeError(('bad generated',st,target))
   tid=idx.get(target)
   if tid is None:raise RuntimeError(('missing terminal state',st,target))
   found[tid]=target
   groupstr=''.join(chr(97+i) for i in sorted(group));deststr=''.join(chr(97+i) for i in sorted(ndest))
   pushedstr=''.join(chr(97+i) for i in sorted(pushed))
   meta=(groupstr,deststr,pushedstr,len(pushed)>0, omore.bit_count()==2)
   all_witnesses[tid].add(meta)
 return found,all_witnesses

mismatch=[];witness_bad=[];missing=[];sources=[];total=0;terminal_edges=0;terminals_generated=set()
start=time.monotonic()
for i in range(N):
 cur=states[i];gen,wits=generate(cur)
 supplied=set(g['successors'][i]);ours=set(gen)
 if supplied!=ours:
  mismatch.append({'id':i,'missing':sorted(supplied-ours),'extra':sorted(ours-supplied)})
 if not gen:
  missing.append(i)
 elif i in map(int,g['pass_successors']):raise AssertionError(('pass when moves',i))
 for t,actions in g['actions'][i].items():
  j=int(t);a=actions
  meta=(a['group'],a['destination'],a['pushed'],a['kind']=='push',a['ejection'])
  if meta not in wits.get(j,()):witness_bad.append((i,j,a,list(wits.get(j,()))))
 total+=len(gen);terminal_edges+=sum(j>=N for j in gen);terminals_generated.update(j for j in gen if j>=N)
print('third-engine movements',time.monotonic()-start,'sec',len(mismatch),'edge mismatches',len(witness_bad),'witness mismatches')
if mismatch or witness_bad:print('MISMATCH SAMPLE',mismatch[:2],witness_bad[:1]);raise SystemExit(2)
assert len(missing)==4 and sorted(missing)==sorted(map(int,g['pass_successors']))
assert total==55736 and terminal_edges==3000 and terminals_generated==set(range(N,len(states)))

# Draw/W/L via forward monotone certification fixed point using generated edges,
# with explicit pass for four blocked states. Terminal after first ejection is L.
all_succ={}
for i in range(N):
 m,_=generate(states[i]);all_succ[i]=tuple(m) if m else tuple(g['pass_successors'][str(i)])
for i in range(N,len(states)):all_succ[i]=()
value=['?']*len(states)
for i in range(N,len(states)):value[i]='L'
rounds=[]
for cycle in range(30):
 additions={}
 for i in range(N):
  if value[i]!='?':continue
  v=[value[j] for j in all_succ[i]]
  if 'L' in v:additions[i]='W'
  elif v and all(z=='W' for z in v):additions[i]='L'
 if not additions:break
 for i,s in additions.items():value[i]=s
 rounds.append({'wave':cycle+1,'new_wins':sum(v=='W' for v in additions.values()),'new_losses':sum(v=='L' for v in additions.values())})
for i in range(N):
 if value[i]=='?':value[i]='D'
counts=collections.Counter(value[:N])
assert counts=={'W':4880,'D':1820,'L':1700},counts

# Independent finite horizon minimax: For a fixed winner p, a k-ply winning
# guarantee exists iff a winning terminal is already reached, or p can choose
# a successor with the k-1 property, or opponent must take a successor with it.
# This is distinct from reverse retrograde DTM construction.
force=[[(False,False)]*len(states)]
for i in range(N,len(states)):
 b,w,t=states[i];winner=1-t
 force[0][i]=tuple(j==winner for j in (0,1))
# build all finite horizons until all W/L received an exact first forcing length
first=[None]*N
for depth in range(1,19):
 last=force[-1];nxt=list(last)
 for i in range(N):
  move=states[i][2];ch=all_succ[i]
  nxt[i]=tuple((any(last[j][p] for j in ch) if p==move else all(last[j][p] for j in ch)) for p in (0,1))
  win_player=(move if value[i]=='W' else 1-move if value[i]=='L' else None)
  if win_player is not None and first[i] is None and nxt[i][win_player]:first[i]=depth
 force.append(nxt)
 if all((first[i] is not None or value[i]=='D') for i in range(N)):break

# Compare WDL and exact DTM to a fully independent monotone+minimax calculation.
value_diff=[i for i in range(N) if value[i]!=c['value'][i]]
dtm_diff=[i for i in range(N) if first[i]!=c['dtm'][i]]
root=[('abh/deg;B',(sum(1<<i for i in [0,1,7]),sum(1<<i for i in [3,4,6]),0)),('ach/deg;B',(sum(1<<i for i in [0,2,7]),sum(1<<i for i in [3,4,6]),0)),('chj/abd;B',(sum(1<<i for i in [2,7,9]),sum(1<<i for i in [0,1,3]),0))]
rootd={name:first[idx[s]] for name,s in root}
# Read the actual committed Lean certificate literals rather than relying on
# the project's generator or Python decoder; independently implement the
# colex index and the 4-bit W/L/stored-distance format.
def lean_literal(name):
 text=(ROOT/'formal/Abalone'/name).read_text(encoding='utf-8')
 m=re.search(r'def table\s*:\s*Nat\s*:=\s*0x([0-9a-fA-F]+)',text)
 assert m,name
 return int(m.group(1),16)
level_literal=lean_literal('LevelTable.lean')
dist_literal=lean_literal('DistanceTable.lean')
rbit_literal=lean_literal('RSourceTable.lean')
def rank(mask):
 cells=[i for i in range(10) if mask>>i&1]
 assert len(cells)==3
 return sum(math.comb(i,j+1) for j,i in enumerate(cells))
def lean_index(s):return 240*rank(s[0])+2*rank(s[1])+s[2]
lean_wdl_mismatch=[];lean_distance_mismatch=[];lean_index_collision=[];seen=set()
for i,s in enumerate(states[:N]):
 ix=lean_index(s)
 if ix in seen:lean_index_collision.append(i)
 seen.add(ix)
 code=(level_literal>>(4*ix))&15
 v='W' if 1<=code<=6 else 'L' if 7<=code<=13 else 'D'
 dt=(dist_literal>>(4*ix))&15
 if v!=value[i]:lean_wdl_mismatch.append(i)
 if dt!=(first[i] if first[i] is not None else 0):lean_distance_mismatch.append(i)
assert len(seen)==8400 and len(lean_index_collision)==0
assert len(lean_wdl_mismatch)==0 and len(lean_distance_mismatch)==0
assert sum((rbit_literal>>lean_index(s))&1 for s in states[:N])==1784
result={'status':'PASS' if not value_diff and not dtm_diff and not lean_wdl_mismatch and not lean_distance_mismatch else 'FAIL','lean_table_level_mismatches':len(lean_wdl_mismatch),'lean_table_distance_mismatches':len(lean_distance_mismatch),'lean_rbit_popcount':1784,'lean_index_collisions':len(lean_index_collision),'code_scope':'Self-contained coordinate+subset move generation, simultaneous monotone WDL, finite-horizon winner minimax; no project Python imports or re-used move algorithm. Graph and certificate loaded for final comparison only, but state list used as index universe.','states_active':N,'edges':total,'terminal_edges':terminal_edges,'unique_terminal_states':len(terminals_generated),'complete_combinatorial_universe':True,'blocked_positions':missing,'detailed_move_witness_mismatches':len(witness_bad),'edge_set_mismatches':len(mismatch),'win_loss_draw_counts':dict(counts),'wdl_mismatches':len(value_diff),'dtm_mismatches':len(dtm_diff),'max_finite_dtm':max(x for x in first if x is not None),'count_dtm12':sum(x==12 for x in first),'three_roots':rootd,'rounds':rounds,'elapsed_seconds':round(time.monotonic()-start,3)}
LOG.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(result,ensure_ascii=False,indent=2))
if result['status']!='PASS':raise SystemExit(3)
