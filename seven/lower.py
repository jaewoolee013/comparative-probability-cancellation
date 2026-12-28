"""Independently transcribed from the image of Theorem 2 on PDF p.9.
Use EXACT arithmetic and no separating witnesses from the Lean source."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import re
basis=(27,25,24,22,19,15,11)
rows=[(-1,1,1,-1,0,0,0),(1,0,-1,-1,1,0,0),(1,-1,1,0,0,-1,-1),(-1,-1,0,1,1,0,1),(-1,1,-1,1,0,1,-1),(1,-1,1,-1,-1,1,0),(0,1,-1,1,-1,-1,1)]
zero=(0,)*7
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def rank(A):
 a=[list(map(Fraction,x)) for x in A]
 h=0
 for j in range(7):
  i=next((i for i in range(h,len(A)) if a[i][j]),None)
  if i is None:continue
  a[i],a[h]=a[h],a[i]
  line=[x/a[h][j] for x in a[h]]
  for k in range(h+1,len(A)):a[k]=[x-a[k][j]*y for x,y in zip(a[k],line)]
  h+=1
 return h
s=Path('LowerData.lean').read_text().split('def seps')[0]
vs=[tuple(map(int,x.split(','))) for x in re.findall('⟨([^⟩]+)⟩',s)]
assert vs==[basis]+rows
assert tuple(map(sum,zip(*rows)))==zero
assert sum(basis)==143
tie={x for x in product((-1,0,1),repeat=7) if dot(x,basis)==0 and x!=zero}
assert tie==set(rows)|set(map(neg,rows)) and len(tie)==14
assert all(rank(rows[:j]+rows[j+1:])==6 for j in range(7))
# A positive cancellation has dot product zero, so it can use only the seven tie rows.
# Removing any of the seven rows leaves an independent system.
ev=list(product((0,1),repeat=7))
better=lambda x:dot(basis,x)>0 or x in rows
M=[[better(sub(x,y)) for y in ev] for x in ev]
assert all(not M[i][i] and (i==0 or M[i][0]) for i in range(128))
assert all(M[i][j]!=M[j][i] for i in range(128) for j in range(i))
assert all(not M[j][k] or M[i][k] for i in range(128) for j in range(128) if M[i][j] for k in range(128))
ctx=0
for i,j in product(range(128),repeat=2):
 free=127^(i|j)
 t=free
 while True:
  assert M[i][j]==M[i|t][j|t];ctx+=1
  if not t:break
  t=(t-1)&free
assert ctx==5**7
print('LOWER_OK paper_rows=Lean_rows sum_basis=143 nonzero_ties=14 independent_six_row_deletions=7 events=128 ordered_pairs=16384 disjoint_context_triples=',ctx)
