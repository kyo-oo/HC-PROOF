"""Finite exact source catalog and integer compilation for any Fermat degree.
Each catalog entry is a genuine surface Hodge tuple; see the geometric
source assembly theorem in gst-fermat-distribution-source.md.
"""
from math import gcd
from itertools import combinations
from sympy import Matrix, ZZ, totient
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def imbalance(d,t):
    return [sum(int(a==i)-int(a==d-i) for a in t)
            for i in range(1,(d+1)//2)]


def hodge(d,t):
    return (len(t)%2==0 and all(0<a<d for a in t)
            and all(2*sum(u*a%d for a in t)==d*len(t)
                    for u in range(1,d) if gcd(u,d)==1))


def surface_catalog(d):
    """One generator per difference of a pair and its signature's representative.
       Generates the imbalance of EVERY Hodge surface tuple."""
    U=[u for u in range(1,(d+1)//2) if gcd(u,d)==1]
    f=[None]+[tuple(u*a%d for u in U) for a in range(1,d)]
    first={}
    result={}
    for a in range(1,d):
        for b in range(a,d):
            k=tuple(x+y for x,y in zip(f[a],f[b]))
            if k not in first:
                first[k]=(a,b)
                continue
            c,e=first[k]
            t=(a,b,d-c,d-e)
            v=tuple(imbalance(d,t))
            if any(v):
                assert hodge(d,t)
                result.setdefault(v,t)
    return list(result.values())


def matrix(d,T):
    return Matrix([imbalance(d,t) for t in T]).T if T else Matrix.zeros((d-1)//2,0)


def certificate(d):
    T=surface_catalog(d)
    A=matrix(d,T)
    S=smith_normal_form(A,domain=ZZ)
    inv=[abs(S[i,i]) for i in range(min(S.shape)) if S[i,i]]
    k=(d-1)//2-int(totient(d))//2
    return len(T),len(inv),k,all(x==1 for x in inv) and len(inv)==k


def compile_tuple(d,b):
    assert hodge(d,b) and len(b)>=4
    v=Matrix(imbalance(d,b))
    if not any(v):return []
    T=surface_catalog(d)
    A=matrix(d,T)
    D,P,Q=smith_normal_decomp(DomainMatrix.from_Matrix(A).convert_to(ZZ))
    D,P,Q=(m.to_Matrix() for m in (D,P,Q))
    assert P*A*Q==D
    w=P*v
    y=Matrix.zeros(A.cols,1)
    for i in range(A.rows):
        diag=D[i,i] if i<A.cols else 0
        if diag:
            if w[i]%diag:return None
            y[i]=w[i]//diag
        elif w[i]:return None
    x=Q*y
    assert A*x==v
    return [(int(c),t) for c,t in zip(x,T) if c]


if __name__=='__main__':
    for d in [28,30,36,42,48,60,66,72,84,96,108,144,216,432]:
        n,r,k,ok=certificate(d)
        assert ok
        print(f'd={d}: {n} source generators, rank {r}/{k}, saturated',flush=True)
    b=(3,19,22,30,33,37)
    print('Explicit independent SNF compilation of degree-48 target:')
    print(compile_tuple(48,b))
    assert compile_tuple(25,(1,6,11,16,21,20)) is None
