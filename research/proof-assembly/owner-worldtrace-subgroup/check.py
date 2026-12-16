#!/usr/bin/env python3
"""Exact overlapping cardinal counts and noncommuting three-norm recurrences."""
from itertools import product, permutations
from collections import Counter
from math import gcd
from random import Random

def hyperplanes(p,r):
    G=list(product(range(p),repeat=r))
    normals=[u for u in G if any(u) and next(x for x in u if x)==1]
    counts=Counter()
    for u in normals:
        counts.update(v for v in G if sum(x*y for x,y in zip(u,v))%p==0)
    c=(p**(r-1)-1)//(p-1); k=p**(r-1)
    assert len(normals)==c+k
    assert all(counts[v]==(c+k if not any(v) else c) for v in G)
    print('overlap',p,r,'hyperplanes',len(normals),'shared weight',c,'root charge',k)
    return k

def dihedral(n):
    G=list(product(range(n),range(2)))
    return G,(0,0),lambda a,b:((a[0]+(-1 if a[1] else 1)*b[0])%n,(a[1]+b[1])%2)

def symmetric(n):
    G=list(permutations(range(n)))
    return G,tuple(range(n)),lambda a,b:tuple(a[b[i]] for i in range(n))

def three_norms(G,identity,mul):
    invol=[g for g in G if g!=identity and mul(g,g)==identity]
    checked=0
    for a in invol:
        for b in invol:
            if a==b:continue
            g=mul(a,b); powers=[identity]; t=g
            while t!=identity:
                powers.append(t); t=mul(t,g)
            m=len(powers); assert m>1
            C=Counter(powers)
            # m I = N_(ab) + sum_j (m-1-j) (ab)^j (N_a-a N_b)
            # N_a-aN_b = I-ab (including cancellation at a).
            for j,h in enumerate(powers[:-1]):
                for x,s in ((identity,1),(a,1),(a,-1),(g,-1)):
                    C[mul(h,x)]+=(m-1-j)*s
            assert all(C[h]==(m if h==identity else 0) for h in G)
            checked+=1
    return checked

def modular(k,q,dim=9):
    if gcd(k,q)!=1:return 0
    u=pow(k,-1,q); b=(1-u*k)//q
    rng=Random(k+q)
    for _ in range(100):
        x=[rng.randrange(-10**20,10**20) for _ in range(dim)]
        e=[rng.randrange(-10**30,10**30) for _ in range(dim)]
        w=[k*a+q*t for a,t in zip(x,e)]
        assert [u*a for a in w]==[a+q*(u*t-b*a) for a,t in zip(x,e)]
    return 100

if __name__=='__main__':
    ks=[hyperplanes(p,r) for p,r in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(7,3),(11,2)]]
    checks=sum(three_norms(*dihedral(n)) for n in range(3,31))
    checks+=sum(three_norms(*symmetric(n)) for n in range(3,6))
    print('noncommuting involution ordered pairs verified',checks)
    print('large signed modular address packets',sum(modular(k,3**j) for k in ks for j in range(1,17)))
    print('PASS')
