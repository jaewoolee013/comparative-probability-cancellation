"""Recompute all scaled inverses from the ternary matrices using rational arithmetic."""
import json,pathlib
from fractions import Fraction
data=json.loads(pathlib.Path("f_certificates.json").read_text())
assert set(data)==set(map(str,range(9,28)))
def inverse(X):
    n=len(X)
    aug=[[Fraction(v) for v in r]+[Fraction(i==j) for j in range(n)] for i,r in enumerate(X)]
    det=Fraction(1)
    for i in range(n):
        p=next(j for j in range(i,n) if aug[j][i])
        if i!=p:aug[p],aug[i]=aug[i],aug[p];det=-det
        a=aug[i][i]
        det*=a
        aug[i]=[x/a for x in aug[i]]
        for j in range(n):
            if j!=i and aug[j][i]:
                a=aug[j][i];aug[j]=[x-a*y for x,y in zip(aug[j],aug[i])]
    assert det.denominator==1 and det!=0
    d=abs(int(det))
    T=[[t*d for t in r[n:]] for r in aug]
    assert all(t.denominator==1 and t>0 for r in T for t in r)
    return d,[[int(t) for t in r] for r in T]
with open('derived.txt','w') as f:
    for n in range(9,28):
        row=data[str(n)]
        x=row['X']
        assert len(x)==n and all(len(r)==n and all(type(i)==int and abs(i)<=1 for i in r) for r in x)
        d,m=inverse(x)
        assert d==row['det'] and m==row['M']
        for a,b in [(x,m),(m,x)]:
            for i,r in enumerate(a):
                for j,c in enumerate(zip(*b)):
                    assert sum(s*t for s,t in zip(r,c))==d*(i==j)
        assert sum(map(sum,m))<2**62
        print(n,d,file=f)
        for r in x+m:print(*r,file=f)
        print(n,'abs(det)',d,'max entry',max(map(max,m)),'all entries positive, inverse verified')
