"""Exercise concrete false local certificates; run normally and with -OO."""
from __future__ import annotations
import argparse,copy,json
from pathlib import Path
import check_local_certificate as checker
from io_utils import guard_output_file, load_json

HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--engine',type=Path,default=checker.DEFAULT_ENGINE)
parser.add_argument('--output',type=Path,default=HERE.parent/('recomputed_local_mutations_optimized.json' if not __debug__ else 'recomputed_local_mutations_normal.json'))
args=parser.parse_args()
args.output=guard_output_file(args.output,inputs=(args.engine,))
e=checker.load_engine(args.engine)
c=load_json(HERE.parent/'certificates/local_certificate.json')
scenarios=[]

def scenario(name,mutate):
 bad=copy.deepcopy(c);mutate(bad);scenarios.append((name,bad))

scenario('missing_gray_response',lambda x:next(n for n in x['winning_nodes'] if n['obligation']=='all_gray_moves')['edges'].pop())
scenario('missing_nonloss_opponent_response',lambda x:next(n for n in x['nonloss_nodes'] if n['obligation']=='all_gray_moves')['edges'].pop())
scenario('nondecreasing_rank',lambda x:next(n for n in x['winning_nodes'] if n['rank_upper_bound']==2).update(rank_upper_bound=1))
scenario('wrong_landing',lambda x:x['winning_nodes'][0]['edges'][0].update(after='abc/def;G'))
scenario('missing_predecessor_orbit',lambda x:x['predecessor_nonloss_representatives'].pop())
scenario('missing_finite_reference',lambda x:x['winning_nodes'].pop(0))
def bad_symmetry(x):
 row=next(n for n in x['winning_nodes'] if n['rank_upper_bound']==3)['edges'][0]
 after=e.parse(row['after']);target=e.parse(row['target'])
 row['symmetry']=next(k for k in 'ILHR' if e.normalized(after,k)!=target)
scenario('false_symmetry',bad_symmetry)
def false_ejection(x):
 for node in x['winning_nodes']:
  if node['rank_upper_bound']!=1:continue
  s=e.parse(node['state'])
  for tag,action in e.legal(s).items():
   if not action['ejection']:
    row=node['edges'][0];row['move']=tag;row['after']=e.text(action['state']);return
 raise RuntimeError('no non-ejection mutation found')
scenario('legal_move_falsely_marked_ejection',false_ejection)

normal=checker.check(e,c)
rows=[]
for name,bad in scenarios:
 try:checker.check(e,bad)
 except (ValueError,KeyError,TypeError) as exc:rows.append({'scenario':name,'rejected':True,'reason':str(exc)})
 else:raise RuntimeError('accepted false certificate: '+name)
report={'python_optimized':not __debug__,'correct_certificate_passed':normal['all_checks_passed'],'mutations_rejected':len(rows),'mutations':rows,'solver_calls_forbidden':True}
out=args.output;out.parent.mkdir(parents=True,exist_ok=True);out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n');print(json.dumps(report,ensure_ascii=False,indent=2))
