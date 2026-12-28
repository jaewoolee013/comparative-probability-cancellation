"""Run in a fresh build directory with Core through Els compiled and cert/ complete."""
from pathlib import Path as P
import subprocess,os,hashlib,sys,time,concurrent.futures as cf
def digest(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def ensure(test,msg):
    if not test:raise SystemExit(msg)
def ln(rel,cmd):
    start=time.monotonic()
    res=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=dict(os.environ,LEAN_PATH='.'),text=True)
    P(rel).write_text(res.stdout)
    return res.returncode,res.stdout,time.monotonic()-start
def deps(thm):return "'"+thm+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
T=time.monotonic()
n=int(P('cert/top.txt').open().readline())
print('modules',n,'threads',sys.argv[1],time.asctime(),flush=True)
assert 1<=n<100000
files=sorted(P('cert').glob('*.txt'))
assert len(files)==n+1
manifest=''.join(digest(x)+'  ./'+x.name+'\n' for x in files)
P('cert.sha256').write_text(manifest)
old=P('../reference/cert.sha256').read_text().splitlines()
print('manifest',digest('cert.sha256'),'reference files',len(old),'matching name+hash',len(set(old)&set(manifest.splitlines())),flush=True)
for d in ['M','log']:P(d).mkdir(exist_ok=True)
def run(i):
    name=f'M/M{i}'
    src=P(name+'.lean')
    src.write_text(f'import Els\nset_option maxRecDepth 100000\n#f7_module {i} "cert/m{i}.txt"\n#print axioms F7.Star.M.m{i}\n')
    rc,r,sec=ln(f'log/m{i}.log',['lean','-t0','-j1','-M','3300','-o',name+'.olean',str(src)])
    passed=rc==0 and r.strip()==deps(f'F7.Star.M.m{i}') and P(name+'.olean').is_file()
    return i,passed,sec,rc
def emit(log,t):
    i,ok,sec,rc=t
    log.write(f'{i}\t{int(ok)}\t{rc}\t{sec:.3f}\t{time.monotonic()-T:.2f}\n');log.flush()
    if not ok:print('FAIL',i,rc,flush=True)
    return ok
with open('trial.tsv','w') as f:
    f.write('id\tpass\treturncode\tseconds\tcumulative_wall_s\n')
    first=run(0);print('pilot',first,flush=True)
    ensure(emit(f,first),'pilot failed, inspect log/m0.log')
    fail=[]
    with cf.ThreadPoolExecutor(int(sys.argv[1])) as ex:
        for row in ex.map(run,range(1,n)):
            if not emit(f,row):fail.append(row[0])
            if row[0]%200==0:print('done',row[0]+1,'wall',round(time.monotonic()-T,1),flush=True)
    ensure(not fail,'failures '+str(fail[:30]))
print('all leaves passed',n,flush=True)
P('Top.lean').write_text('import Els\n'+''.join(f'import M.M{i}\n' for i in range(n))+'set_option maxRecDepth 100000\n#f7_top "cert/top.txt"\n#print axioms F7.Star.root\n')
for m,names in [('Top',['Star.root']),('Full',['coverInit','seven','criterion']),('Paper',['Paper.noThree','Paper.f_seven'])]:
    rc,r,s=ln(m+'.log',['lean','-t0','-s','65536','-o',m+'.olean',m+'.lean'])
    print(m,rc,round(s,2),r[-750:],flush=True)
    ensure(rc==0 and all(deps('F7.'+x) in r.splitlines() for x in names) and 'sorryAx' not in r,m+' failed')
print('REPLAY_OK',round(time.monotonic()-T,2),time.asctime())
