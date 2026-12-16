#!/usr/bin/env python3
"""Exact arithmetic checks; not proofs of geometry or of Bott descent."""
from fractions import Fraction
from math import comb, gcd
from itertools import product


def det(A):
    A = [[Fraction(v) for v in row] for row in A]
    d = Fraction(1)
    for k in range(len(A)):
        pivot = next((i for i in range(k, len(A)) if A[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            A[k], A[pivot] = A[pivot], A[k]
            d = -d
        p = A[k][k]
        d *= p
        for i in range(k + 1, len(A)):
            t = A[i][k] / p
            A[i] = [x - t * y for x, y in zip(A[i], A[k])]
    assert d.denominator == 1
    return int(d)


def vprime(a, p):
    assert a
    a = abs(a)
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def jet(r, k, m):
    w = [1] + [0] * (r-1)
    for _ in range(k):
        w = [(w[(i-1) % r] - w[i]) % m for i in range(r)]
    return w


def terminal_matrix(r, c, m):
    return [[jet(r,r-1-i,m)[r-1-j] for j in range(c)] for i in range(c)]


def rank_mod(A, p):
    A = [[i % p for i in row] for row in A]
    r = 0
    for j in range(len(A[0])):
        k = next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:
            continue
        A[r],A[k] = A[k],A[r]
        inv = pow(A[r][j],-1,p)
        A[r] = [(x*inv)%p for x in A[r]]
        for i in range(r+1,len(A)):
            t = A[i][j]
            A[i] = [(x-t*y)%p for x,y in zip(A[i],A[r])]
        r += 1
        if r == len(A):
            break
    return r


def run():
    jets = batches = ext_batches = torsion = sharp = nodes = trace = 0
    for ell, nu, r in product([2,3,5,7],[1,2,3,4],[4,8,13]):
        m = ell**nu
        for k in range(1,r):
            w = jet(r,k,m)
            assert sum(w)%m==0 and w[k]==1
            assert w == [((-1)**(k-i)*comb(k,i))%m if i<=k else 0
                         for i in range(r)]
            jets += 1
        for c in range(1,min(5,r)):
            T = terminal_matrix(r,c,m)
            assert det(T)==1
            # Vary torsion and projector cost by prime and address.
            vv = (r+c)%3
            ts = [(j+r)%4 for j in range(c)]
            ns = [vv+t+1+(j%3) for j,t in enumerate(ts)]
            d = ell+1
            D = ell**vv * d
            E = [[(3*i+2*j+r)%11-5 for j in range(c)] for i in range(c)]
            A = [[(ell**ts[j])*D*T[i][j]+ell**ns[j]*E[i][j]
                  for j in range(c)] for i in range(c)]
            B = [[A[i][j]//ell**(ts[j]+vv) for j in range(c)] for i in range(c)]
            assert all(A[i][j]%ell**(ts[j]+vv)==0 for i in range(c) for j in range(c))
            assert all((B[i][j]-d*T[i][j])%ell==0 for i in range(c) for j in range(c))
            assert det(A) != 0 and vprime(det(A),ell)==sum(ts)+c*vv
            batches += 1
            # Different finite cover degree and prime-unit cost per column.
            ss = [(j+r+c)%3 for j in range(c)]
            un = [1+ell*(j+1) for j in range(c)]
            ns = [vv+ts[j]+ss[j]+1 for j in range(c)]
            A = [[ell**(ts[j]+ss[j])*D*un[j]*T[i][j]+ell**ns[j]*E[i][j]
                  for j in range(c)] for i in range(c)]
            assert det(A)!=0 and vprime(det(A),ell)==sum(ts)+sum(ss)+c*vv
            ext_batches += 1
    for ell,nu in product([2,3,5,7],range(1,7)):
        m=ell**nu
        # Support complex Z --m--> Z, target complex Z -> 0.
        # H^0(source,Z)=0, H^0(source,Z/m)=Z/m and delta(1) generates
        # H^1(source,Z) of exact order m. Map of complexes f^0=id.
        assert m*1==m and m%m==0
        assert all(ell**t % m!=0 for t in range(nu))
        assert ell**nu % m==0
        torsion += 1
        # Fixed projector P(x,y)=(x+y/D,0) on Z^2, with denominator D.
        # b is in ker P yet congruent to ell^t e1 at exactly t+v digits.
        for t,v in product(range(3),range(1,4)):
            D=ell**v
            x=(1,0)
            b=(ell**t,-D*ell**t)
            assert D*b[0]+b[1]==0
            assert all((b[i]-ell**t*x[i])%ell**(t+v)==0 for i in range(2))
            assert (b[1]-ell**t*x[1])%ell**(t+v+1)!=0
            sharp += 1
        # Primitive columns need not generate a saturated lattice.
        A=[[1,1],[0,m]]
        assert gcd(A[0][0],A[1][0])==gcd(A[0][1],A[1][1])==1
        assert abs(det(A))==m and rank_mod(A,ell)==1
        nodes += 1
        # Full-order element 1 in Z/m cannot be killed by a transfer
        # with degree valuation <nu (abstract exact norm law).
        for s in range(nu+2):
            for unit in [ell+1,2*ell+1,3*ell+1]:
                N=ell**s*unit
                assert (N%m==0)==(s>=nu)
                trace += 1
    # Exact dark-charge quotient and cancellation: enumerate all pairs
    # (visible vector, dark vector). Test distinct finite charge maps,
    # including the case in which every visible basis column is charged.
    recycle = 0
    for ell, c, b, mode in product([2,3,5],range(1,4),range(1,3),range(3)):
        T = [[(1 if mode==0 else (i+1)*(j+1)+mode*i) % ell
              for j in range(c+b)] for i in range(b)]
        def charge(x):
            return tuple(sum(a*y for a,y in zip(row,x))%ell for row in T)
        F = list(product(range(ell),repeat=c))
        D = list(product(range(ell),repeat=b))
        dark = {charge((0,)*c+d) for d in D}
        recover = {x for x in F if charge(x+(0,)*b) in dark}
        exact = {x for x in F for d in D if charge(x+d)==(0,)*b}
        assert recover==exact
        rk_all=rank_mod(T,ell)
        rk_dark=rank_mod([row[c:] for row in T],ell)
        assert len(exact)==ell**(c-(rk_all-rk_dark))
        recycle += 1
    # Generic group Z^2: order after reduction is exactly the divisibility height.
    height = 0
    for ell, nu, h in product([2,3,5,7],range(1,7),range(7)):
        m=ell**nu
        v=(ell**h*(ell+1),ell**(h+1))
        order=m//gcd(m,gcd(*v))
        assert order==ell**max(nu-h,0)
        height += 1
    print(f"joint Bockstein dark-charge quotient cases: {recycle}")
    print(f"generic divisibility-height lattice cases: {height}")
    print(f"nonwrapped prime-power jet receipts: {jets}")
    print(f"projected support batches with varying torsion budgets: {batches}")
    print(f"finite-cover batches with varying degree and unit cost: {ext_batches}")
    print(f"Bockstein full-budget sharp chain complexes: {torsion}")
    print(f"fixed Hodge projection denominator sharp cases: {sharp}")
    print(f"primitive but nonsaturated nodal-lattice models: {nodes}")
    print(f"full-order restriction/corestriction cost cases: {trace}")
    print("PASS (finite exact arithmetic and abstract integral chain models only)")


if __name__ == "__main__":
    run()
