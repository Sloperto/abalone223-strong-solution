"""Check the theorem-A local certificate with no solver or WDL/DTM input.

Usage: python3 check_local_certificate.py [--engine review_engine.py]
       [--certificate local_certificate.json] [--output local_check.json]

The only rules dependency is legal(), normalized(), orbit(), all_states(), and
the basic state parser from the attached review engine. No calls to solve().
All checks are explicit exceptions and remain active with Python -O / -OO.
"""
from __future__ import annotations
import argparse,hashlib,importlib.util,json
from pathlib import Path
from io_utils import guard_output_file, load_json

HERE=Path(__file__).resolve().parent
DEFAULT_ENGINE=HERE/'independent_compat.py'

def require(ok,message):
 if not ok:raise ValueError(message)

def load_engine(path):
 spec=importlib.util.spec_from_file_location('checked_engine',path)
 require(spec is not None and spec.loader is not None,'cannot import rules engine')
 e=importlib.util.module_from_spec(spec);spec.loader.exec_module(e)
 # Any accidental solver use during checking must fail, even if introduced later.
 def no_solve(*args,**kwargs):raise RuntimeError('solver use is forbidden in certificate checking')
 e.solve=no_solve
 return e

def check(engine,certificate):
 e=engine;c=certificate
 require(c.get('schema')=='abalone223.local-nonloss-certificate.v1','unknown certificate schema')
 canon=lambda s:min(e.normalized(s,k) for k in 'ILHR')
 def index(rows):
  out={}
  for row in rows:
   s=e.parse(row['state']);require(s==canon(s),'noncanonical node '+row['state'])
   require(s not in out,'duplicate node '+row['state']);out[s]=row
  return out
 ns=index(c['nonloss_nodes']);ws=index(c['winning_nodes'])
 require(not set(ns)&set(ws),'node sets overlap')
 require(e.parse(c['nonloss_root']) in ns,'nonloss root missing')
 edges_checked=0;opponent_rows=0;terminal_witnesses=0
 for finite,rows in ((True,ws),(False,ns)):
  for s,node in rows.items():
   if finite:
    rank=node['rank_upper_bound'];require(type(rank) is int and rank>=1,'invalid positive rank')
   acts=e.legal(s)
   require(bool(acts),'certificate has an unhandled immobility state '+e.text(s))
   recorded=node['edges'];tags=[row['move'] for row in recorded]
   require(len(tags)==len(set(tags)),'duplicate recorded action '+e.text(s))
   expected='one_black_choice' if s[2]==0 else 'all_gray_moves'
   require(node['obligation']==expected,'wrong quantifier at '+e.text(s))
   if s[2]==0:require(len(tags)==1,'Black must select exactly one move')
   else:
    require(set(tags)==set(acts),'all-Gray-response mismatch at '+e.text(s))
    opponent_rows+=len(tags)
   for row in recorded:
    tag=row['move'];require(tag in acts,'illegal action '+e.text(s)+' '+tag)
    act=acts[tag];t=act['state'];edges_checked+=1
    require(row['after']==e.text(t),'incorrect landing '+e.text(s)+' '+tag)
    if act['ejection']:
     require(s[2]==0,'Gray ejection refutes protected-Black certificate')
     require(row.get('terminal')=='black_wins','missing winning terminal')
     require(row.get('ejected')==act['pushed'],'wrong ejected stone')
     require('target' not in row and 'symmetry' not in row,'terminal has spurious reference')
     terminal_witnesses+=1
    else:
     require('terminal' not in row and 'ejected' not in row,'false ejection witness')
     require(row.get('symmetry') in 'ILHR' and len(row['symmetry'])==1,'invalid geometric symmetry')
     q=e.parse(row['target'])
     require(q==canon(t) and e.normalized(t,row['symmetry'])==q,'incorrect transformed target')
     if finite:
      require(q in ws,'undefined finite-rank target '+row['target'])
      require(ws[q]['rank_upper_bound']<rank,'rank fails to decrease')
     else:require(q in ns or q in ws,'undefined nonloss target '+row['target'])
 for name in c['winning_roots']:
  require(e.parse(name) in ws,'missing declared winning root')
 certified=[e.parse(name) for name in c['predecessor_nonloss_representatives']]
 for s in certified:
  require(s[2]==0 and (s in ws or s in ns),'predecessor lacks a Black-nonloss certificate')

 # Exhaustive local-support coverage using geometry only; no global outcomes.
 states=e.all_states();active=set(states)
 I={s for s in states if not e.legal(s)}
 expected_I={e.parse(t) for t in ['adh/bei;B','bei/adh;G','cgj/bfi;B','bfi/cgj;G']}
 require(I==expected_I,'immobility-state set mismatch')
 predI={s for s in states if any(a['state'] in I for a in e.legal(s).values())}
 P={s for s in predI if not any(a['ejection'] for a in e.legal(s).values())}
 require(len(predI)==28 and len(P)==12,'local-support cardinality mismatch')
 predP={s for s in states if any(a['state'] in P for a in e.legal(s).values())}
 covered=set().union(*(e.orbit(s) for s in certified))
 require(predP==covered,'seven-orbit predecessor coverage mismatch')
 for s in I:
  q=(s[0],s[1],1-s[2])
  require(any(a['ejection'] for a in e.legal(q).values()),'pass is not followed by immediate opponent win')
 # Independent of computed d: P has no immediate win and reaches L distance 2,
 # so alternating-play parity gives exact pass distance 3.
 # Verify the non-immobilizing replacement tactics for all seven predecessors
 # of the fixed target. The other targets are symmetry/color-turn copies.
 target=e.parse('cgj/bfi;B')
 base_rows=[('bef','bf→fj'),('bfh','bf→fj'),('afi','fi→cf'),('efi','ef→fg'),('beh','b→f'),('aei','i→f'),('bei','b→f')]
 bases={('cgj',g,1) for g,_ in base_rows}
 actual_bases={s for s in states if any(a['state']==target for a in e.legal(s).values())}
 require(actual_bases==bases,'seven direct predecessors of fixed target incomplete')
 require(set().union(*(e.orbit(s) for s in bases))==predI,'pred-I symmetry coverage mismatch')
 tactic_replies=0;tactic_ejections=0
 for g,tag in base_rows:
  s=('cgj',g,1);acts=e.legal(s);require(tag in acts,'replacement first move illegal')
  first=acts[tag]
  if first['ejection']:
   tactic_ejections+=1;continue
  replies=e.legal(first['state']);require(bool(replies),'replacement immobilizes opponent')
  for r,reply in replies.items():
   require(not reply['ejection'],'opponent wins during replacement tactic')
   finish=e.legal(reply['state']).get('ef→fg')
   require(finish is not None and finish['ejection'] and finish['pushed']=='g','replacement third-ply ejection fails')
   tactic_replies+=1;tactic_ejections+=1
 return {'all_checks_passed':True,'scope':'Local geometry, exact local-support coverage, finite winning upper bounds, and one protected-player nonloss closure only. No original repository and no WDL/DTM lookup or solver call.','immobile_count':len(I),'immobile_predecessors':len(predI),'non_immediate_predecessors':len(P),'predecessors_of_P':len(predP),'predecessor_orbit_sizes':[{'state':e.text(s),'orbit_size':len(e.orbit(s))} for s in certified],'nonloss_nodes':len(ns),'finite_winning_nodes':len(ws),'certificate_edges':edges_checked,'all_opponent_response_rows':opponent_rows,'finite_or_nonloss_ejection_witnesses':terminal_witnesses,'replacement_tactic_reply_rows':tactic_replies,'replacement_tactic_ejection_witnesses':tactic_ejections,'maximum_winning_rank':max(n['rank_upper_bound'] for n in ws.values())}

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--engine',type=Path,default=DEFAULT_ENGINE);p.add_argument('--certificate',type=Path,default=HERE.parent/'certificates/local_certificate.json');p.add_argument('--output',type=Path,default=HERE.parent/'recomputed_local_check.json');a=p.parse_args()
 a.output=guard_output_file(a.output,inputs=(a.engine,a.certificate))
 result=check(load_engine(a.engine),load_json(a.certificate))
 result['inputs']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (a.engine,a.certificate)}
 a.output.parent.mkdir(parents=True,exist_ok=True)
 a.output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print(json.dumps(result,ensure_ascii=False,indent=2))

if __name__=='__main__':main()
