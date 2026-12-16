"""Exact finite checks for the integral Fermat source assembly theorem.
Analytic proof: gst-fermat-distribution-source.md. No floating point.
Requires SymPy. Returns Smith invariants of the relation lattice and
an exact independent rank certificate for the centered-residue map.
"""
from math import gcd
from itertools import combinations
from collections import Counter
from sympy import Matrix, ZZ, factorint
from sympy.matrices.normalforms import smith_normal_form


def e(d, a):
    a %= d
    v = [0] * ((d - 1) // 2)
    if a and 2*a != d:
        v[min(a,d-a)-1] = 1 if 2*a < d else -1
    return v


def imbalance(d, t):
    return [sum(v) for v in zip(*(e(d, a) for a in t))]


def hodge(d, t):
    return (len(t) % 2 == 0 and all(0 < a < d for a in t)
            and all(2*sum(u*a % d for a in t) == d*len(t)
                    for u in range(1,d) if gcd(u,d)==1))


def relations(d):
    for p in factorint(d):
        for b in range(p,d,p):
            pre = tuple(b//p + j*(d//p) for j in range(p))
            t = pre + (d-b,) + ((d//2,) if p==2 else ())
            assert hodge(d,t), (d,p,b,t)
            yield t, imbalance(d,t)


def modrank(rows,p):
    A = [[int(x)%p for x in row] for row in rows]
    rank = 0
    if not A: return 0
    for j in range(len(A[0])):
        k = next((k for k in range(rank,len(A)) if A[k][j]),None)
        if k is None: continue
        A[k],A[rank] = A[rank],A[k]
        inv = pow(A[rank][j],-1,p)
        A[rank] = [x*inv%p for x in A[rank]]
        for i in range(rank+1,len(A)):
            c=A[i][j]
            if c: A[i]=[(x-c*y)%p for x,y in zip(A[i],A[rank])]
        rank += 1
        if rank==len(A): break
    return rank


def invariants(mat):
    S=smith_normal_form(mat,domain=ZZ)
    return [abs(S[i,i]) for i in range(min(S.shape)) if S[i,i]]


def check(d):
    N=(d-1)//2
    U=[u for u in range(1,d) if gcd(u,d)==1 and 2*u<d]
    rows=[[2*(u*a%d)-d for a in range(1,N+1)] for u in U]
    F=Matrix(rows)
    rels=list(relations(d))
    R=Matrix([v for _,v in rels]).T if rels else Matrix.zeros(N,0)
    assert F*R == Matrix.zeros(len(U),len(rels))
    assert any(modrank(rows,p)==len(U) for p in (1009,10007,100003))
    inv=invariants(R)
    assert len(inv)==N-len(U)
    extra=[x for x in inv if x!=1]
    fact=factorint(d)
    if len(fact)==1 or set(fact)=={2,3} and fact[2]==1:
        assert extra==[], (d,extra)
    if set(fact)=={2,3} and fact[2]>=2:
        assert extra==[2], (d,extra)
        t=tuple(d//12*a for a in (1,4,9,10))
        assert hodge(d,t)
        R=R.row_join(Matrix(imbalance(d,t)))
        assert invariants(R)==[1]*(N-len(U))
    print(f'd={d}: ambient={N}, rank F={len(U)}, '
          f'distribution rank={len(inv)}, torsion={extra}, final saturation verified',
          flush=True)


def explicit_source():
    d=48
    b=(3,19,22,30,33,37)
    sources=[(37,13,22,24),(33,9,30,24),(35,19,3,39)]
    assert hodge(d,b) and all(hodge(d,t) for t in sources)
    U=[u for u in range(1,d) if gcd(u,d)==1]
    assert not any(all(d<sum(u*a%d for a in t)<2*d for u in U)
                   for t in combinations(b,3))
    c=Counter(a for t in sources for a in t)
    for a,z in [(13,35),(9,39),(24,24)]:
        assert a+z==d
        c[a]-=1
        c[z]-=1
    assert all(v>=0 for v in c.values())
    assert tuple(sorted(c.elements()))==b
    print('degree-48 fourfold: three surface sources; '
          'no balanced triple; exact cancellation verified')


def check_two_prime_transfer():
    cases=[
        (12,(2,3,11,8),[24,36,72]),
        (20,(2,3,19,16),[40,80,100,200]),
        (28,(3,7,27,19),[56,112,196]),
        (15,(2,5,14,9),[45,75,225]),
        (21,(2,3,20,17),[63,147,189]),
    ]
    for d0,t,upper in cases:
        for d in [d0]+upper:
            s=tuple(d//d0*a for a in t)
            assert hodge(d,s)
            R=Matrix([v for _,v in relations(d)]).T
            inv=invariants(R)
            assert inv[-1]==2 and inv.count(2)==1
            assert invariants(R.row_join(Matrix(imbalance(d,s))))==[1]*len(inv)
        print(f'degree-{d0} torsion surface {t}: all {upper} lifts verified')


if __name__=='__main__':
    explicit_source()
    check_two_prime_transfer()
    for d in [3,4,5,7,8,9,16,25,27,32,49,64,81,125,128,243,343,
              6,12,18,24,36,48,54,72,96,108,144,162,192,216,288,324,432]:
        check(d)
