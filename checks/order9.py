"""Independent check on all 512 events, reconstructing the strict binary relation."""
from itertools import product
from pathlib import Path
import csv
with open('derived.txt') as f:
    assert list(map(int,next(f).split()))==[9,1]
    x=[tuple(map(int,next(f).split())) for i in range(9)]
    m=[tuple(map(int,next(f).split())) for i in range(9)]
neg=lambda v:tuple(-j for j in v)
pos=set()
basis=set(x)
reverse={neg(u) for u in x}
for v in product(range(-1,2),repeat=9):
    q=[sum(a*b for a,b in zip(v,c)) for c in zip(*m)]
    if not any(v):
        assert not any(q)
    elif v in basis:
        assert q==[int(j==x.index(v)) for j in range(9)]
    elif v in reverse:
        assert q==[-int(j==x.index(neg(v))) for j in range(9)]
        pos.add(v)
    elif min(q)>0:
        pos.add(v)
    else:
        assert max(q)<0
assert len(pos)==9841 and not any(neg(v) in pos for v in pos)
def mask(v,a):return sum(1<<i for i,c in enumerate(v) if c==a)
win=[0]*512
for v in pos:
    a,b=mask(v,1),mask(v,-1)
    z=511^(a|b)
    c=z
    while True:
        win[a|c]|=1<<(b|c)
        if not c:break
        c=(c-1)&z
def beats(a,b):return (win[a]>>b)&1
rank=list(map(lambda w:bin(w).count('1'),win))
assert sorted(rank)==list(range(512)) and rank[0]==0
count=0
for a,b in product(range(512),repeat=2):
    assert beats(a,b)==int(rank[a]>rank[b])
    assert beats(a,b)+beats(b,a)==int(a!=b)
    if beats(a,b):assert win[b]&~win[a]==0
    z=511^(a|b)
    c=z
    while True:
        assert beats(a|c,b|c)==beats(a,b)
        count+=1
        if not c:break
        c=(c-1)&z
assert count==5**9
fmt=lambda a:'{'+','.join(str(i+1) for i in range(9) if a>>i&1)+'}'
with open('ranking9.csv','w',newline='') as f:
    w=csv.writer(f); w.writerow(['rank_0_weakest','event','mask'])
    for i,a in enumerate(sorted(range(512),key=rank.__getitem__)):w.writerow([i,fmt(a),a])
print('All',3**9,'ternary vectors. Positive orientations',len(pos))
print('All 512 ranks, all 262144 ordered event pairs, asymmetry, totality, transitivity, positivity PASS')
print('All',count,'admissible triples A,B,C for de Finetti PASS')
weights=[1]+list(m[0])
deltas=[(1,0,0,0,0,0,0,0,0)]+list(map(neg,x))
assert len(set(deltas))==10
assert all(sum(u*k for u,k in zip(col,weights))==0 for col in zip(*deltas))
for v,k in zip(deltas,weights):
    a,b=mask(v,1),mask(v,-1)
    assert beats(a,b) and k>0
    print(k,fmt(a),'>',fmt(b),'ranks',rank[a],rank[b])
print('width 10 total multiplicity',sum(weights),'zero balance in all 9 coordinates')
