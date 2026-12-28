"""Exact calculations for the application to partial observations. Standard Python 3.9+."""
from itertools import product, combinations
from collections import Counter
from math import comb, prod
from fractions import Fraction
from decimal import Decimal, getcontext

b = (27,25,24,22,19,15,11)
pairs = [('23','14'), ('15','34'), ('13','267'), ('457','12'),
         ('246','137'), ('136','245'), ('247','356')]
omissions = [(164,149,143,134,114,91,66), (186,173,168,154,130,104,76),
             (176,164,156,143,124,100,74), (142,132,125,114,98,78,56),
             (138,127,123,111,97,75,58), (156,146,139,128,112,85,63),
             (145,134,130,118,104,82,58)]

def vec(l,r):
    return tuple(int(i in l)-int(i in r) for i in '1234567')
def dot(p,x):
    return sum(a*t for a,t in zip(p,x))
def minus(v):
    return tuple(-a for a in v)
rows = [vec(*t) for t in pairs]
assert all(sum(c)==0 for c in zip(*rows)) and all(dot(b,v)==0 for v in rows)
assert sum(b)==143
assert {v for v in product((-1,0,1),repeat=7) if dot(b,v)==0 and any(v)}==set(rows)|set(map(minus,rows))
events = list(product((0,1),repeat=7))
N = comb(len(events),2)
oriented = Counter()
wins = Counter()
for a,c in combinations(events,2):
    v = tuple(s-t for s,t in zip(a,c))
    left = dot(b,v)>0 or v in rows
    wins[a if left else c] += 1
    oriented[v if left else minus(v)] += 1
assert sorted(wins[x] for x in events)==list(range(128))  # transitive tournament
assert len(oriented)==1093 and sum(oriented.values())==8128
counts = [oriented[v] for v in rows]
assert counts==[2**v.count(0) for v in rows]==[8,8,4,4,2,2,2]
print('Events, pairs, direction classes:',len(events),N,len(oriented))
print('Class sizes:',counts)
for r,p in enumerate(omissions):
    signs=[dot(p,v) for v in rows]
    assert min(p)>0 and all((dot(p,v)<0 if v==rows[r] else dot(p,v)>0) for v in oriented)
    print('Omit class',r+1,'dot products',signs,'strict minimum off class',
          min(dot(p,v) for v in oriented if v!=rows[r]))
print('Minimal inconsistent subsets:', prod(counts))
print('Minimum pair reversals:',min(counts))
# Inclusion-exclusion over missed classes. The coefficient of t^s in
# product_i(1-t^count_i) combines terms with the same number of excluded pairs.
coef={0:1}
for x in counts:
    prev=coef.copy()
    for n,c in prev.items():coef[n+x]=coef.get(n+x,0)-c
def probability(k):
    # C(N-s,k)/C(N,k) = C(N-k,s)/C(N,s)
    return sum(c*Fraction(comb(N-k,s),comb(N,s)) for s,c in coef.items())
# Independently count subsets by number selected among 30 exceptional comparisons.
def second(k):
    poly=[1]
    for x in counts:
        seq=[0]*(len(poly)+x)
        for i,c in enumerate(poly):
            for j in range(1,x+1):seq[i+j]+=c*comb(x,j)
        poly=seq
    return Fraction(sum(c*comb(N-sum(counts),k-i) for i,c in enumerate(poly) if i<=k),comb(N,k))
assert probability(7)==Fraction(prod(counts),comb(N,7))
def qtile(q):
    lo,hi=0,N
    while hi-lo>1:
        m=(lo+hi)//2
        if probability(m)>=q:hi=m
        else:lo=m
    assert probability(hi)>=q>probability(hi-1)
    return hi
sizes=[qtile(t) for t in [Fraction(1,2),Fraction(9,10),Fraction(19,20)]]
getcontext().prec=14
print('Thresholds for 50, 90 and 95 percent:',sizes)
for k in sorted(set([0,6,7,100,1000,2000,4064,6000,8000,8126,8127,N]+sizes+[i-1 for i in sizes])):
    u=probability(k)
    assert u==second(k)
    print(k,Decimal(u.numerator)/Decimal(u.denominator))
print('Checks passed')
D=len(oriented)
def floor_prob(k):
    return Fraction(comb(k,7),comb(D,7))
print('Uniform directions, exact worst case')
for q in [Fraction(1,2),Fraction(9,10),Fraction(19,20)]:
    t=next(k for k in range(D+1) if floor_prob(k)>=q)
    print('target',q,'first k',t)
    for k in (t-1,t):
        u=floor_prob(k)
        assert u==Fraction(comb(D-7,k-7),comb(D,k))
        print(k,Decimal(u.numerator)/Decimal(u.denominator))
print('All checks passed')
mixed=sum(int(min(x)<0<max(x)) for x in oriented)
assert mixed==966
print('Uniform mixed directions, exact worst case')
for q in [Fraction(1,2),Fraction(9,10),Fraction(19,20)]:
    t=next(k for k in range(mixed+1) if comb(k,7)>=q*comb(mixed,7))
    assert comb(t-1,7)<q*comb(mixed,7)<=comb(t,7)
    print('target',q,'first k',t)
print('Mixed-direction checks passed')
