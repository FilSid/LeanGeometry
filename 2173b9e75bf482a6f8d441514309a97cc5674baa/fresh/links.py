from pathlib import Path
from urllib.parse import urlsplit,unquote
import subprocess as sp,re
def scan(root,files):
 counts=[0,0,0,0]
 for name in files:
  p=root/name
  s=p.read_text()
  counts[0]+=1
  blocks=re.findall(r'^`{3}lean\s*\n(.*?)^`{3}',s,re.M|re.S)
  if blocks: print('Lean blocks',name,len(blocks))
  s=re.sub(r'^`{3}.*?^`{3}', '', s,flags=re.M|re.S)
  for link in re.findall(r'\]\(([^ ()]+)\)',s):
   url=urlsplit(link)
   if url.scheme or url.netloc or not url.path:continue
   t=p.parent /unquote(url.path)
   counts[1]+=1
   if not t.exists():
    print('Check path',name,link)
    counts[3]+=1
   elif t.is_file() and re.fullmatch('L[0-9]+(-L[0-9]+)?',url.fragment):
    counts[2]+=1
    if len(t.read_bytes().splitlines()) < int(url.fragment.split('L')[-1]):
     print('Check line',name,link)
     counts[3]+=1
 print('Markdown, inline local links, line ranges, flags:',counts)
scan(Path('.'),sp.check_output(['git','ls-files','*.md'],text=True).splitlines())
