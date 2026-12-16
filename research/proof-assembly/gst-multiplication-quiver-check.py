#!/usr/bin/env python3
"""Exact witness checks for the universal multiplication-quiver theorem.

The proof works in arbitrary dimension. This checker independently generates
the actual multiplication matrices of Segre (P^1)^n at D=2, eliminates the
compatibility equations symbolically, and verifies the remaining row
relations and explicit pair syzygies. It also constructs one tree minor
for every degree-(n-1) monomial in the finite checked range.
"""
from itertools import product, combinations
from math import comb
import sympy as s


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def monomial(a, e):
    return s.prod(x ** j for x, j in zip(a, e))


def segre_symbolic(n):
    zero = (0,) * n
    vertices = list(product(range(2), repeat=n))
    degree2 = list(product(range(3), repeat=n))
    singles = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    a = s.symbols(f"a0:{n}")
    b = s.symbols(f"b0:{n}")
    fs = s.symbols(f"f0:{n}")
    ma = {e: monomial(a, e) for e in degree2}
    mb = {e: monomial(b, e) for e in vertices}

    # The unknown f_alpha is the image of
    # x_alpha - a^alpha x_0 in the degree-one evaluation kernel.
    # For disjoint alpha,beta, the degree-two compatibility says
    # f_(alpha+beta)=a^alpha f_beta+b^beta f_alpha.
    f = {zero: s.Integer(0)}
    f.update(zip(singles, fs))
    for e in sorted(vertices, key=sum):
        if sum(e) <= 1:
            continue
        beta = next(q for q in singles if all(q[i] <= e[i] for i in range(n)))
        alpha = tuple(e[i] - beta[i] for i in range(n))
        f[e] = s.expand(ma[alpha] * f[beta] + mb[beta] * f[alpha])

    # Actual degree-two kernel symbol g_gamma. For every nonzero
    # binary alpha and binary beta,
    # x_beta*(x_alpha-a^alpha*x_0) =
    # w_(alpha+beta)-a^alpha*w_beta in A_2.
    g = dict(f)
    for e in degree2:
        if e in g:
            continue
        alpha = tuple(int(i > 0) for i in e)
        beta = tuple(i - j for i, j in zip(e, alpha))
        g[e] = s.expand(ma[alpha] * g[beta] + mb[beta] * f[alpha])

    rows = []
    for alpha in vertices[1:]:
        for beta in vertices:
            row = s.expand(g[add(alpha, beta)] - ma[alpha]*g[beta] - mb[beta]*f[alpha])
            rows.append(row)
            # On the canonical evaluation-difference column every
            # actual arrow equation must be zero, over Z[a,b].
            assert s.expand(row.subs(dict(zip(fs, [y-x for x,y in zip(a,b)])))) == 0

    # Explicit pair syzygies MUST occur as row differences;
    # no use of numerical rank or row tolerances.
    for i, j in combinations(range(n), 2):
        alpha, beta = singles[i], singles[j]
        ri = s.expand(g[add(alpha,beta)] - ma[alpha]*g[beta] - mb[beta]*f[alpha])
        rj = s.expand(g[add(alpha,beta)] - ma[beta]*g[alpha] - mb[alpha]*f[beta])
        assert s.expand(rj-ri - ((b[j]-a[j])*fs[i] - (b[i]-a[i])*fs[j])) == 0

    # Check the full degree-one-and-two map, before any elimination,
    # at three pairs over the rationals.
    idx1 = {e:i for i,e in enumerate(vertices[1:])}
    idx2 = {e:i+len(idx1) for i,e in enumerate(degree2[1:])}
    cols = len(idx1)+len(idx2)
    for ax,bx in [([1]*n,[1]*n), ([1]*n,[2]+[1]*(n-1)), (list(range(n)),list(range(1,n+1)))]:
        mat = []
        for alpha in vertices[1:]:
            for beta in vertices:
                row = [0]*cols
                row[idx2[add(alpha,beta)]] += 1
                if beta != zero:
                    row[idx2[beta]] -= int(monomial(ax,alpha))
                row[idx1[alpha]] -= int(monomial(bx,beta))
                mat.append(row)
        rank = s.polys.matrices.DomainMatrix.from_Matrix(s.Matrix(mat)).rank()
        assert cols-rank == (n if ax==bx else 1)
    print(f"Segre n={n}: {len(rows)} symbolic arrow rows, full map {len(rows)}x{cols}, all checks passed")


def compositions(total, n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i,n-1):
                yield (i,)+rest


def tree_from_counts(e):
    n=len(e)
    root=next(i for i,q in enumerate(e) if q)
    deg=[q+int(i!=root) for i,q in enumerate(e)]
    prufer=[i for i,q in enumerate(deg) for _ in range(q-1)]
    edges=[]
    for v in prufer:
        leaf=next(i for i,q in enumerate(deg) if q==1)
        edges.append((leaf,v))
        deg[leaf]-=1
        deg[v]-=1
    edges.append(tuple(i for i,q in enumerate(deg) if q==1))
    return root,edges


def tree_minors(n):
    # Exact independent determinant checks modulo no prime.
    # Use t_i distinct small primes: determinant matches the monomial
    # up to sign numerically; the independent tree leaf count verifies
    # the formal monomial exponent, not just that evaluation.
    t=list(s.primerange(2, 10*n+20))[:n]
    count=0
    for e in compositions(n-1,n):
        root,edges=tree_from_counts(e)
        parents={root:None}
        pending=[root]
        while pending:
            v=pending.pop()
            for i,j in edges:
                w=j if i==v else i if j==v else None
                if w is not None and w not in parents:
                    parents[w]=v
                    pending.append(w)
        assert len(parents)==n
        powers=[0]*n
        for v in parents.values():
            if v is not None:
                powers[v]+=1
        assert tuple(powers)==e
        mat=[]
        for i,j in edges:
            row=[0]*n
            row[i]=-t[j]; row[j]=t[i]
            mat.append([v for k,v in enumerate(row) if k!=root])
        assert abs(s.Matrix(mat).det(method="domain-ge"))==monomial(t,e)
        count+=1
    assert count==comb(2*n-2,n-1)
    print(f"Tree minors n={n}: {count} / {count} formal monomials and exact determinants")


if __name__=="__main__":
    for n in range(2,5):
        segre_symbolic(n)
    for n in range(2,8):
        tree_minors(n)
