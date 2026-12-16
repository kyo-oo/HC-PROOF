"""Exact arithmetic normal-form verification for the unsigned distribution lattice.
No geometric cycle claims depend on the finite degree enumeration.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from sympy import Matrix, ZZ, factorint, totient
from sympy.matrices.normalforms import smith_normal_form


def setup(d):
    primes=list(factorint(d))
    m=[p**factorint(d)[p] for p in primes]
    U=[tuple(u for u in range(1,q) if gcd(u,q)==1) for q in m]
    basis=list(product(*[(0,)+tuple(u for u in us if u!=1) for us in U]))
    zero=(0,)*len(m)
    index={b:i for i,b in enumerate(basis)}

    def coordinates(a):
        return tuple(a*pow(d//q,-1,q)%q for q in m)

    @lru_cache(None)
    def nf(b):
        # First expand every lower nonzero order to full order.
        for i,(x,q,p) in enumerate(zip(b,m,primes)):
            if x and gcd(x,q)>1:
                c=Counter()
                for lift in range(x//p,q,q//p):
                    z=tuple(lift if j==i else
                            b[j]*pow(p,-1,m[j])%m[j]
                            for j in range(len(m)))
                    c.update(nf(z))
                return {k:v for k,v in c.items() if v}
        # Replace the distinguished unit with its norm minus other units.
        for i,x in enumerate(b):
            if x==1:
                p=primes[i]
                k=factorint(d)[p]
                c=Counter()
                for power,sign in [(k,1),(k-1,-1)]:
                    z=tuple(0 if j==i else b[j]*p**power%m[j]
                            for j in range(len(m)))
                    for a,v in nf(z).items():c[a]+=sign*v
                for u in U[i]:
                    if u==1:continue
                    z=tuple(u if j==i else b[j] for j in range(len(m)))
                    for a,v in nf(z).items():c[a]-=v
                return {k:v for k,v in c.items() if v}
        return {index[b]:1}

    def vec(b):
        v=nf(b)
        return Matrix([v.get(i,0) for i in range(len(basis))])

    return primes,m,basis,coordinates,nf,vec


def check(d):
    primes,m,B,coords,nf,vec=setup(d)
    assert len(B)==totient(d)
    # All unsigned distribution relations map to zero, including b=0.
    for p in primes:
        for b in range(0,d,p):
            s=Counter(nf(coords(b)))
            for a in range(b//p,d,d//p):
                for k,v in nf(coords(a)).items():s[k]-=v
            assert not any(s.values()),(d,p,b,s)
    N=len(B)
    J=Matrix.hstack(*(vec(tuple(-v%q for v,q in zip(b,m))) for b in B))
    assert J*J==Matrix.eye(N) and J.trace()==0
    A=J+Matrix.eye(N)
    A=A.row_join(vec(coords(0)))
    if d%2==0:A=A.row_join(vec(coords(d//2)))
    S=smith_normal_form(A,domain=ZZ)
    inv=[abs(S[i,i]) for i in range(min(S.shape)) if S[i,i]]
    assert len(inv)==N//2
    assert all(x in (1,2) for x in inv)
    # Compare with a completely independent direct signed lattice.
    K=(d-1)//2
    def e(a,i):
        return int(a%d==i)-int(a%d==d-i)
    columns=[]
    for p in primes:
        for b in range(p,d,p):
            columns.append([e(b,i)-sum(e(a,i) for a in
               range(b//p,d,d//p)) for i in range(1,K+1)])
    R=Matrix(columns).T if columns else Matrix.zeros(K,0)
    T=smith_normal_form(R,domain=ZZ)
    inv2=[abs(T[i,i]) for i in range(min(T.shape)) if T[i,i]]
    assert len(inv2)==K-N//2
    assert all(x in (1,2) for x in inv2)
    assert inv.count(2)==inv2.count(2)
    print(f'd={d}: unsigned rank={N}, odd free rank={N//2}, '
          f'2-torsion generators={inv.count(2)}',flush=True)


if __name__=='__main__':
    for d in [3,4,5,6,8,9,12,15,18,20,24,25,30,36,42,60,72,
              84,90,105,120,144,150,180,210,231,330]:
        check(d)
