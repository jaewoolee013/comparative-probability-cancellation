"""Independent finite checks for the induction proving g(n)=n.
The inputs are only the small weight vectors and denominators.
No supplied row list, dependence coefficients or rank witnesses are used.
"""
import math
from fractions import Fraction as F
from itertools import product
from functools import reduce
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def elim(rows):
    a=[[F(x) for x in row] for row in zip(*rows)]
    pos=[]
    for j in range(len(rows)):
        k=len(pos)
        r=next((r for r in range(k,len(a)) if a[r][j]),None)
        if r is None:continue
        a[k],a[r]=a[r],a[k]
        d=a[k][j]
        a[k]=[x/d for x in a[k]]
        for i in range(len(a)):
            if i!=k:
                d=a[i][j]
                a[i]=[x-y*d for x,y in zip(a[i],a[k])]
        pos.append(j)
    return a,pos
def circuit(rows):
    a,piv=elim(rows)
    assert len(piv)==len(rows)-1
    j,=set(range(len(rows)))-set(piv)
    den=math.lcm(*(r[j].denominator for r in a))
    c=[den]*len(rows)
    for i,k in enumerate(piv):
        c[k]=int(-a[i][j]*den)
    assert all(c) and math.gcd(*c)==1 and all(dot(c,v)==0 for v in zip(*rows))
    return c
def tern(k):return product((-1,0,1),repeat=k)
def half(v):return v>tuple(-x for x in v)
def base(p):
    n=len(p)
    assert min(p)>0
    z=[v for v in tern(n) if half(v) and not dot(p,v)]
    assert len(z)==n
    c=circuit(z)
    print('direct',n,'pairs',n,'rank',n-1,'abs relation',list(map(abs,c)))
def token(u,k):return int(u==k)-int(u==-k)
def top(q,d):
    n=len(q)
    assert min(q)>0 and d>0 and math.gcd(d,114)==1
    w=[];u=[]
    for v in tern(n):
        if not half(v):continue
        a=dot(q,v)
        if a%d==0 and abs(a)<=5*d:
            assert abs(a//d) in (4,5)
            w.append(v);u.append(a//d)
    assert len(w)==n+1
    c=circuit(w)
    totals=tuple(sum(y*token(t,k) for t,y in zip(u,c)) for k in (4,5))
    assert totals in [(5,-4),(-5,4)]
    print('top',n,'d',d,'pairs',len(w),'rank',n,'carry sums up to sign',totals)
def block(q,scale,den,local,coeff,sign):
    # u' is the incoming carry, u the outgoing one.
    ext=lambda t:tuple(-token(t,5)-a*token(t,4) for a in sign)
    for ip in (0,4,-4,5,-5):
        possible={(x,op) for x in tern(len(q)) for op in (range(-5,6) if den else [0])
                  if den*op==scale*ip+dot(x,q)}
        if ip:
            assert possible=={(ext(ip),ip if den else 0)}
        else:
            expect={(tuple(0 for _ in q),0)}
            for v,r in local:
                expect.update([(v,r),(tuple(-x for x in v),-r)])
            assert possible==expect and len(possible)==9
    L=[v for v,_ in local];r=[u for _,u in local]
    assert len(elim(L)[1])==4
    assert all(dot(x,coeff)+5*a-4*b==0 for x,a,b in zip(zip(*L),ext(4),ext(5)))
    assert all(sum(token(u,k)*y for u,y in zip(r,coeff))==0 for k in (4,5))
    assert sum(q)+(5*den)<=5*scale
    print('block',len(q),'all local solutions checked, rank 4, positive extension',coeff)
for p in ([30,26,25,24,13,7,3],[77,76,66,63,57,27,17,15],
 [307,266,251,224,176,154,121,114,109],[941,769,675,608,561,408,276,155,154,119],
 [3102,2625,2334,2213,1909,1745,1340,791,534,449,419]):base(p)
for q,d in [([420,347,323,189,141,120,5],175),([1058,1014,724,527,364,305,303,162],413),
 ([4122,3664,3520,2740,2668,2629,1936,318,55],1769),
 ([8821,8522,8495,7607,7590,7167,6121,1962,1333,78],3299)]:top(q,d)
assert math.gcd(7,114)==1
block((4,8,16,32),19,7,[((-1,0,0,1),4),((-1,-1,-1,0),-4),
    ((1,-1,0,1),4),((-1,-1,1,-1),-4)],(2,1,1,2),(0,0,1,1))
block((2,5,6,8,9),6,0,[((0,1,-1,-1,1),0),((1,-1,-1,0,1),0),
    ((-1,0,-1,1,0),0),((1,1,-1,1,-1),0)],(1,1,1,1),(1,1,0,1,1))
print('All base cases, carry rules, finite induction ingredients passed.')
