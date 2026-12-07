"""Exact auxiliary-conductor test for the two-prime GST torsion atom.
Uses integral saturation theorem from gst-fermat-universal-distribution-lattice.md.
No probabilistic tests: packed residues encode exactly, hash collisions checked.
"""
from math import gcd, isqrt
from collections import Counter
from functools import lru_cache
import argparse


def primes(n):
    return [i for i in range(2,n+1) if all(i%j for j in range(2,isqrt(i)+1))]


def pfactors(n):
    P=[]
    for p in primes(isqrt(n)):
        if n%p==0:
            P.append(p)
            while n%p==0:n//=p
    if n>1:P.append(n)
    return P


def add_e(v,d,a,c=1):
    a%=d
    if a and 2*a!=d:
        v[min(a,d-a)]+=c if 2*a<d else -c


def atom(p,q):
    m=4 if p==2 else p
    n=q
    d=m*n
    x=[n*i for i in range(1,(m+1)//2) if gcd(i,m)==1]
    y=[m*j for j in range(1,(n+1)//2) if gcd(j,n)==1]
    allx=[n*i for i in range(1,m) if gcd(i,m)==1]
    ally=[m*j for j in range(1,n) if gcd(j,n)==1]
    v=Counter()
    for a in x:
        add_e(v,d,n*a); add_e(v,d,a,-1)
        for b in ally: add_e(v,d,a+b,-1)
    for b in y:
        add_e(v,d,m*b); add_e(v,d,(m//p)*b,-1)
        for a in allx: add_e(v,d,a+b,-1)
    assert all(c%2==0 for c in v.values()),(p,q,v)
    t=[]
    for a,c in sorted(v.items()):
        c//=2
        t += [a if c>0 else d-a]*abs(c)
    if len(t)%2:
        assert d%2==0
        t.append(d//2)
    assert hodge(d,t)
    return d,tuple(t)


def hodge(d,t):
    return len(t)%2==0 and all(0<a<d for a in t) and all(sum(2*(u*a%d)-d for a in t)==0 for u in range(1,d) if gcd(u,d)==1)


def mask(d,t):
    s=0
    for a in t:
        assert 0<a<d
        if 2*a!=d: s ^= 1<<(min(a,d-a)-1)
    return s


class Basis:
    def __init__(self):self.B={};self.terms=[]
    def reduce(self,v):
        w=0
        while v:
            j=v.bit_length()-1
            if j not in self.B:break
            a,b=self.B[j];v^=a;w^=b
        return v,w
    def add(self,v,t):
        r,w=self.reduce(v)
        if r:
            self.B[r.bit_length()-1]=(r,w^(1<<len(self.terms)))
            self.terms.append(t)
    def witness(self,v):
        r,w=self.reduce(v)
        if r:return None
        return [t for i,t in enumerate(self.terms) if (w>>i)&1]


def dist_basis(d):
    B=Basis()
    for p in pfactors(d):
        for b in range(p,d,p):
            t=tuple(b//p+j*(d//p) for j in range(p))+(d-b,)+((d//2,) if p==2 else ())
            B.add(mask(d,t),('D',t))
    return B


@lru_cache(maxsize=8)
def packed(d):
    units=[u for u in range(1,(d+1)//2) if gcd(u,d)==1]
    width=(2*d).bit_length()
    return [0]+[sum((u*a%d)<<(width*i) for i,u in enumerate(units)) for a in range(1,d)]


def lift(d0,t,k):
    d=d0*k
    target=tuple(k*a for a in t)
    assert hodge(d,target)
    q=mask(d,target)
    B=dist_basis(d)
    w=B.witness(q)
    if w is not None:return w
    # Exact packed signature. Dictionary stores compact hash and pair
    # coordinates; in every colliding bucket compare the full packed value.
    f=packed(d);seen={}
    for a in range(1,d):
        for b in range(a,d):
            v=f[a]+f[b]; h=hash(v)
            old=seen.get(h)
            if old is None:seen[h]=a*d+b;continue
            codes=old if isinstance(old,list) else [old]
            for code in codes:
                c,e=divmod(code,d)
                if f[c]+f[e]==v:break
            else:
                seen[h]=codes+[a*d+b];continue
            s=(a,b,d-c,d-e)
            B.add(mask(d,s),('S',s))
            w=B.witness(q)
            if w is not None:
                assert all(hodge(d,tt) for _,tt in w)
                z=0
                for _,tt in w:z^=mask(d,tt)
                assert z==q
                return w
    return None


if __name__=='__main__':
    parser=argparse.ArgumentParser(); parser.add_argument('--limit',type=int,default=800);args=parser.parse_args()
    ps=primes(35)
    for i,p in enumerate(ps):
        for q in ps[i+1:]:
            d,t=atom(p,q)
            if d>300:continue
            assert dist_basis(d).witness(mask(d,t)) is None
            for k in (1,2,3,4,5,6,8,9,10,12,15,18,24):
                if d*k>args.limit:continue
                w=lift(d,t,k)
                if w is not None:
                    print(p,q,'d0=',d,'k=',k,'distributions=',sum(ty=='D' for ty,_ in w),'surfaces=',sum(ty=='S' for ty,_ in w),'atom=',t,'certificate=',w,flush=True);break
            else: print(p,q,'d0=',d,'no tested lift',flush=True)
