"""Exact tensor, thimble-word and integral shear checks. No geometric simulation."""
from itertools import product
from math import gcd

triples = list(product(range(2),repeat=3))+[(a,b,2) for a,b in product(range(2),repeat=2)]
def L(x,y):
    a=1
    for i,j in zip(x,y):
        a*=int(i==j)-int(i+1==j)
    return a
Q=[[-L(x,y)-L(y,x) for y in triples] for x in triples]
basis=[tuple(int(i==j) for j in range(12)) for i in range(12)]
def add(*xs):
    return tuple(map(sum,zip(*xs)))
def mul(k,x):
    return tuple(k*t for t in x)
def pair(x,y):
    return sum(t*u*q for t,row in zip(x,Q) if t for q,u in zip(row,y) if q and u)
def refl(d,x):
    return add(x,mul(pair(x,d),d))
def E(p,u,x):
    assert pair(p,p)==pair(p,u)==0 and pair(u,u)%2==0
    return add(x,mul(pair(x,p),u),mul(-pair(x,u)-pair(u,u)//2*pair(x,p),p))
def word(indices):
    v=basis[0]
    for i in indices:
        v=refl(basis[i],v)
    return v

d,e=word([1,2,4]),word([3,5,6])
z,y=(add(r,mul(-1,basis[7])) for r in (d,e))
r1,r2=basis[8],basis[11]
assert z[:8]==(1,1,1,0,1,0,0,-1)
assert y[:8]==(1,0,0,-1,0,-1,-1,-1)
assert [[pair(r,t) for t in (z,y)] for r in (r1,r2)]==[[1,0],[0,1]]
for p,root in [(z,d),(y,e)]:
    assert all(pair(v,p)==0 for v in basis[:8])
    for x in basis:
        assert refl(root,refl(basis[7],x))==E(p,basis[7],x)
for u in basis[:8]:
    for x in basis:
        assert E(z,u,E(y,u,x))==E(add(z,y),u,E(z,mul(pair(u,u)//2,y),x))
for p,q,r in [(z,y,r2),(y,z,r1)]:
    for x in basis:
        assert refl(r,E(p,q,refl(r,E(p,mul(-1,q),x))))==E(p,r,x)
    assert E(p,r,q)==add(q,mul(-1,p))

# Track actual words representing all coprime directions in a bounded box.
seen={(1,0):(z,r2)}
todo=[(1,0)]
bound=16
for a,b in todo:
    p,t=seen[a,b]
    assert p==add(mul(a,z),mul(b,y))
    diff=add(t,mul(b,r1),mul(-a,r2))
    assert diff==add(mul(pair(diff,r1),z),mul(pair(diff,r2),y))
    for k in (-1,1):
        for vec,u,s in [((a-k*b,b),z,r2),((a,b-k*a),y,r1)]:
            if vec in seen or max(map(abs,vec))>bound:
                continue
            seen[vec]=E(u,mul(k,s),p),E(u,mul(k,s),t)
            todo.append(vec)
assert set(seen)=={(a,b) for a,b in product(range(-bound,bound+1),repeat=2) if gcd(a,b)==1}
print("OK: 12 roots, both radical directions, unit dual pair, exact word identities,",len(seen),"integral slopes")
