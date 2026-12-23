from pathlib import Path
import sys
sys.path.insert(0,'scripts')
import prepare_paperlib_checkout as p
git=p.git
def fetch(repo,*args,**options):
 if args[0]=='fetch':
  git(repo,'config','remote.origin.promisor','true')
  git(repo,'config','remote.origin.partialclonefilter','blob:none')
  args=(args[0],'--filter=blob:none',*args[1:])
 return git(repo,*args,**options)
p.git=fetch
p.main()
