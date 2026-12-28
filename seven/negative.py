"""Adulterate exactly one numeric entry in a copy of a structurally well-formed certificate."""
from pathlib import Path as P
import subprocess as sp,os
D=P('negative')
D.mkdir(exist_ok=True)
for f in ['top.txt','m0.txt']:(D/f).write_bytes((P('cert')/f).read_bytes())
l=(D/'m0.txt').read_text().splitlines()
a=list(map(int,l[2].split()))
j=0
while a[j]!=0:
 j+=4+2*a[j+3] if a[j]==3 else 2
w=a[j+1:j+8]
a[j+1]=0
print('block=0 module=0 leaf token=',j,'weight=',w,'new=',a[j+1:j+8],flush=True)
l[2]=' '.join(map(str,a))+' '
(D/'m0.txt').write_text('\n'.join(l)+'\n')
P('Bad.lean').write_text('import Els\nset_option maxRecDepth 100000\n#f7_module 0 "negative/m0.txt"\n')
for cmd,name in [(['./direct','negative'],'direct_bad.log'),(['lean','-t0','-j1','Bad.lean'],'lean_bad.log')]:
 r=sp.run(cmd,stdout=sp.PIPE,stderr=sp.STDOUT,env=dict(os.environ,LEAN_PATH='.'))
 P(name).write_bytes(r.stdout)
 print(name,r.returncode,r.stdout[:290].decode(errors='replace'),flush=True)
 assert r.returncode!=0 and (b'bad weight' in r.stdout if name.startswith('direct') else b'kernel' in r.stdout.lower())
print('NEGATIVE_OK')
