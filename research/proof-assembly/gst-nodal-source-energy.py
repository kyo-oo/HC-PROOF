"""Exact rational checks of the sharp source-energy identities.

The geometry is proved separately in gst-nodal-source-energy.md.
The degree m is a numerical fixture, not a bound for geometric Bertini.
"""
from fractions import Fraction
from itertools import product
from math import factorial
from pathlib import Path
import importlib.util
import sympy as sp

spec = importlib.util.spec_from_file_location(
    "matching", Path(__file__).with_name("gst-sharp-multisource-adjoint.py"))
matching = importlib.util.module_from_spec(spec)
spec.loader.exec_module(matching)

def expand(M):
    return {frozenset(pair[c] for pair,c in zip(M,choice)):(-1)**sum(choice)
            for choice in product((0,1),repeat=len(M))}

def test(p,m):
    ms = sorted(matching.matchings(1,2*p), key=matching.right)
    basis = [expand(M) for M in ms]
    full = frozenset(range(1,2*p+1))
    Q = sp.Matrix([[(-1)**p*sum(s*b.get(full-a,0) for a,s in A.items())
                    for b in basis] for A in basis])
    P = sp.Matrix([[A.get(frozenset(matching.right(M)),0)
                    for M in ms] for A in basis])
    assert abs(P.det(method="domain-ge")) == 1
    assert Q == Q.T
    _, Dq = Q.LDLdecomposition(hermitian=False)
    assert all(Dq[i,i]>0 for i in range(Q.rows))
    C = P.T*Q.inv(method="DM")*P
    count = factorial(p)*m**p
    L = sp.Rational(count,2)*sp.eye(len(ms))
    M = (2*L-C)/m
    assert C == C.T and M == M.T
    _, Dm = M.LDLdecomposition(hermitian=False)
    assert all(Dm[i,i]>0 for i in range(M.rows))
    assert C.det(method="domain-ge")*Q.det(method="domain-ge") == 1
    assert 2*L-m*M == C
    print(f"p={p} rank={len(ms)} detQ={Q.det(method='domain-ge')} traceC={sp.trace(C)}", flush=True)

if __name__ == "__main__":
    for p in range(2,9):
        m=10
        L=Fraction(m**p,2)
        C=Fraction(1,p+1)
        T=Fraction(2,m)-C/(m*L)
        assert 0<T<Fraction(2,m) and 2*L-m*L*T==C
        print(f"P^{p} x P^{p}: gap={C/(m*L)}, energy={C}",flush=True)
    for p in range(2,6):
        test(p,10)

    from itertools import combinations
    from math import comb
    for p in range(2,7):
        ss = [frozenset((1,)+t) for t in combinations(range(2,2*p+1),p-1)]
        N = len(ss)
        d = comb(2*p,p)//(p+1)
        # Clear denominators for scalable exact idempotence test.
        from functools import reduce
        from math import lcm
        D = reduce(lcm, ((p+1)*comb(p,k) for k in range(1,p+1)))
        A = sp.Matrix([[(-1)**(p-len(S&T))*D//((p+1)*comb(p,len(S&T)))
                        for T in ss] for S in ss])
        assert 2*A*A == D*A
        assert 2*sp.trace(A) == D*d
        print(f"redundant p={p} N={N} source={d} null={N-d} denom={D}",flush=True)
