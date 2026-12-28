"""Use fresh objects and a single Lean worker. Run with main or full."""
from pathlib import Path
import re,os,shutil,subprocess,sys,time
from split14 import divide
full=sys.argv[1]=='full'
src=Path('lean')
work=Path('proof')
work.mkdir()
for p in src.glob('*.lean'):shutil.copyfile(p, work/p.name)
if full:divide(work)
os.chdir(work)
os.environ['LEAN_PATH']=os.getcwd()
os.environ['LEAN_NUM_THREADS']='1'
version=subprocess.check_output(['lean','--version'],text=True).strip()
print(version,flush=True)
assert '4.37.1' in version
seen=set(); start=time.time()
def proof(m):
    if m in seen:return
    p=Path(m+'.lean')
    for d in re.findall(r'^import (\w+)',p.read_text(),flags=re.M):
        if d!='Std':proof(d)
    result=subprocess.run(['lean','-j1','-o',m+'.olean',p.name],capture_output=True,text=True)
    log=result.stdout+result.stderr
    Path(m+'.log').write_text(log)
    if result.returncode:
        print(log);result.check_returncode()
    names=[l.split()[-1] for l in p.read_text().splitlines() if l.startswith('#print axioms ')]
    for name in names:
        if m=="Lin" and name=="gordan": name="F7.Lin.gordan"
        msg=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        assert msg in log,msg
        print(msg,flush=True)
    print('Built',m,round(time.time()-start,1),'s',flush=True)
    seen.add(m)
for target in (['CheckNine','Refute'] if full else ['CheckNine']):
    proof(target)
    subprocess.run(['leanchecker','--fresh','-v',target],check=True)
    print('Successful fresh kernel replay',target,flush=True)
print('PASS',len(seen),'modules')
