"""Discover the finite certificate using the attached engine's solver.

The emitted JSON is checked by check_local_certificate.py without solve(),
WDL tables, distance tables, the original repository, or this builder.
"""
from __future__ import annotations
import argparse,importlib.util,json
from functools import lru_cache
from pathlib import Path
from io_utils import guard_output_file

HERE=Path(__file__).resolve().parent
DEFAULT_ENGINE=HERE.parent/'source_input/review_engine.py'

def main():
 p=argparse.ArgumentParser();p.add_argument('--engine',type=Path,default=DEFAULT_ENGINE);p.add_argument('--output',type=Path,default=HERE.parent/'recomputed_local_certificate.json');a=p.parse_args()
 a.output=guard_output_file(a.output,inputs=(a.engine,))
 spec=importlib.util.spec_from_file_location('engine',a.engine);e=importlib.util.module_from_spec(spec);spec.loader.exec_module(e)
 states=e.all_states();v,d,_=e.solve(states,'pass')
 def canon(s):return min(e.normalized(s,k) for k in 'ILHR')
 def edge(tag,act):
  t=act['state']
  if act['ejection']:
   return {'move':tag,'after':e.text(t),'ejected':act['pushed'],'terminal':'black_wins'}
  q=canon(t);code=next(k for k in 'ILHR' if e.normalized(t,k)==q)
  return {'move':tag,'after':e.text(t),'target':e.text(q),'symmetry':code}
 # Fixed small nonloss policy selected during discovery; protected player is Black.
 strategy={
  'aei/bfj;B':'ae→dh',
  'abd/fgi;B':'a→e',
  'ade/bfg;B':'a→b',
  'bde/fgj;B':'b→a',
 }
 nonloss_names=set(strategy)|{'abd/cfi;G','ade/fgj;G','bde/fgi;G'}
 nonloss={e.parse(x) for x in nonloss_names}
 ns=[];win_roots=set()
 for s in sorted(nonloss):
  acts=e.legal(s)
  if s[2]==0:
   tag=strategy[e.text(s)]
   # Discovery policy stored canonical destination; actual suitable move is recovered.
   target={'abd/fgi;B':'bde/fgi;G','ade/bfg;B':'bde/fgi;G','bde/fgj;B':'ade/fgj;G','aei/bfj;B':'abd/cfi;G'}[e.text(s)]
   candidates=[(t,act) for t,act in acts.items() if not act['ejection'] and e.text(canon(act['state']))==target]
   if not candidates:raise ValueError('no nonloss choice '+e.text(s))
   tag,act=min(candidates);rows=[edge(tag,act)]
  else:
   rows=[edge(tag,act) for tag,act in sorted(acts.items())]
   for act in acts.values():
    q=canon(act['state'])
    if q not in nonloss:
     if act['ejection'] or v[q]!='W':raise ValueError('unsafe boundary')
     win_roots.add(q)
  ns.append({'state':e.text(s),'obligation':'one_black_choice' if s[2]==0 else 'all_gray_moves','edges':rows})
 reps=['ade/bfi;B','ade/bfj;B','ade/cfi;B','adi/bfj;B','aeh/bfi;B','aeh/bfj;B']
 win_roots.update(e.parse(x) for x in reps)
 choices={}
 @lru_cache(None)
 def proof_nodes(s):
  if len(s[0])<3 or len(s[1])<3:return frozenset()
  acts=e.legal(s)
  if (s[2]==0 and v[s]!='W') or (s[2]==1 and v[s]!='L'):raise ValueError('wrong protected winner')
  if s[2]==0:
   opts=[]
   for tag,act in acts.items():
    t=act['state']
    if v[t]=='L' and d[t]==d[s]-1:
     nodes=proof_nodes(canon(t))
     opts.append((len(nodes),sum(len(e.legal(q)) if q[2] else 1 for q in nodes),tag,nodes))
   _,_,tag,nodes=min(opts);choices[s]=tag
   return nodes|{s}
  nodes=frozenset({s})
  for act in acts.values():nodes=nodes|proof_nodes(canon(act['state']))
  return nodes
 winning=frozenset()
 for s in sorted(win_roots):winning=winning|proof_nodes(s)
 ws=[]
 for s in sorted(winning,key=lambda q:(d[q],q)):
  acts=e.legal(s)
  es=[edge(choices[s],acts[choices[s]])] if s[2]==0 else [edge(t,act) for t,act in sorted(acts.items())]
  ws.append({'state':e.text(s),'rank_upper_bound':d[s],'obligation':'one_black_choice' if s[2]==0 else 'all_gray_moves','edges':es})
 payload={'schema':'abalone223.local-nonloss-certificate.v1','scope':'Finite Black winning upper bounds and Black nonloss only; not an exact D proof or an independent rules implementation. Discovery uses solve; checker does not.','engine':a.engine.name,'symmetry_codes':{'I':'(x,y)','L':'(2-x-y,y)','H':'(x+y-1,2-y)','R':'(1-x,2-y)'},'nonloss_root':'aei/bfj;B','predecessor_nonloss_representatives':reps+['aei/bfj;B'],'nonloss_nodes':ns,'winning_roots':[e.text(s) for s in sorted(win_roots)],'winning_nodes':ws}
 a.output.parent.mkdir(parents=True,exist_ok=True)
 a.output.write_text(json.dumps(payload,ensure_ascii=False,indent=2)+'\n')
 print(json.dumps({'output':str(a.output),'nonloss_nodes':len(ns),'nonloss_edges':sum(len(x['edges']) for x in ns),'winning_nodes':len(ws),'winning_edges':sum(len(x['edges']) for x in ws),'winning_roots':len(win_roots)},indent=2))

if __name__=='__main__':main()
