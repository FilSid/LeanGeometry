from pathlib import Path
import json
m=json.loads(Path('metrics.json').read_text())
for arm,t in zip('AB',[(1798045347,1798045352.608,1798045477.466,1798045570.213,1798045694.391,1798045725.403,1798045843.118),(1798046393.067,1798046386.450,1798046565.992,1798046660.377,1798046755.300,1798046760.378,1798046881.311)]):
 o=m[arm]
 x,y,z=o['phases'].values()
 a=x['session'];b=y['session'];c=z['session']
 start=o['start']
 print(arm)
 for k,s in zip(('localization','build','checkpoint','rechecked','new step','complete proof','client','exit before review','end reviewer tty'),(*t,b[-1],c[-1])):
  print(k,round(s-start,3))
 print('start-to-first-session',a[0]-start,'checkpoint to exit',a[-1]-t[2])
 print('from localized to estimate',t[2]-t[0])
 print('restart gap',b[0]-a[-1],'restart to recheck',t[3]-b[0], 'recheck to new',t[4]-t[3], 'restart to new',t[4]-b[0], 'recheck to full',t[5]-t[3],'exit to recheck',t[3]-a[-1])
 print('full to client',t[6]-t[5],'client to research exit',b[-1]-t[6], 'handover',c[0]-b[-1], 'review session',c[-1]-c[0], 'review with allocation to exit',c[-1]-(o['end']-o['review']))
 print('research foreground',x['foreground']+y['foreground'],'sum tool excl daemon',x['tool_union_ex_daemon']+y['tool_union_ex_daemon'])
 print('session only to exit',c[-1]-a[0])
