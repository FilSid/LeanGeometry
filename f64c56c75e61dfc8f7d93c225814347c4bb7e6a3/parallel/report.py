import json
from pathlib import Path
d=Path(__file__).parent
def rows(p):return [json.loads(x) for x in p.read_text().splitlines()]
logs=[r for p in (d/'gate/log').glob('*.jsonl') for r in rows(p)]
for arm in ('solo','team'):
  pieces=[rows(p) for p in sorted((d/arm).glob('*/trace.jsonl'))]
  end=rows(d/arm/'trace.jsonl')
  full=end[-1]['time']-pieces[0][0]['time']
  scores=[p[-1]['time']-p[0]['time'] for p in pieces]
  rows_=[r for r in logs if f'/{arm}/' in r['file']]
  print(arm,'to joint',round(full,3),'sum of worker windows',round(sum(scores),3),'workers', [round(x,3) for x in scores], 'joint',round(end[-1]['time']-end[0]['time'],3))
  print(len(rows_),'attempts',sum(r['exit']!=0 for r in rows_),'repeat', *(f"{key} {sum(r[key] for r in rows_):.3f}" for key in ['run_s','wait_s','cpu_s']), 'maxrss',max(r['max_rss_mb'] for r in rows_))
