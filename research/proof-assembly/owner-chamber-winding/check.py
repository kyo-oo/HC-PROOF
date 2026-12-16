"""Exact finite checks of weights and rotated tensor dimension formulas."""
from itertools import product, combinations_with_replacement
from collections import Counter

def interval(s, length):
    return Counter({i:1 for i in range(s,s+length)})

def profile(weights):
    c=len(weights)
    a=Counter(weights)
    n=sum(v for w,v in a.items() if w<0)
    z=a[0]
    v=Counter()
    for w,m in a.items():
        if not w:
            continue
        start=(w<0)+sum(k for u,k in a.items() if u<w)
        v.update(interval(start,m))
    if z:
        v.update(interval(n+1,z-1))
    else:
        v[n]-=1
    return v, interval(1,c-1)

checks=0
for c in range(1,11):
    for ws in combinations_with_replacement(range(-4,5),c):
        lhs,rhs=profile(ws)
        assert lhs==rhs, (ws,lhs,rhs)
        assert profile(tuple(-w for w in ws))[0]==rhs
        checks+=1
print("arbitrary repeated weight profiles checked:",checks)
count=0
for c,s in product(range(1,30),range(1,30)):
    for k0 in range(s+1):
        charges=Counter(range(k0+1,k0+c))
        charges.update(k+1 for k in range(k0))
        charges.update(c+k-1 for k in range(k0+1,s+1))
        assert charges==interval(1,c+s-1)
        count+=1
print("all distinct coordinate chamber placements checked:",count)
for c,r,d in product(range(2,15),range(1,25),range(4)):
    a,b=c+r,r+2+d
    assert a+b-2-c==2*r+d
    assert b+c-2-a==d
    assert (a+b+c-4)-(a+b-2-c)==2*c-2
print("all tensor dimension checks passed")
M=((3,-1),(-2,3))
assert tuple(sum(row[j] for row in M) for j in range(2))==(1,2)
print("signed positive chamber certificate: (1,2)")
