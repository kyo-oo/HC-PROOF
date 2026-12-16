"""Exact check of the owner GST connected root navigation determinant law."""
from collections import deque
from functools import lru_cache
from math import prod
from random import Random
from itertools import combinations
import sympy as sp


def check(n, edges, *, monotone=True, seed=0):
    adjacency = [[] for _ in range(n)]
    A = sp.zeros(n)
    for i, j, w in edges:
        A[i, j] = A[j, i] = sp.Rational(w)
        adjacency[i].append(j)
        adjacency[j].append(i)
    depth = [None] * n
    depth[0] = 0
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j in adjacency[i]:
            if depth[j] is None:
                depth[j] = depth[i] + 1
                queue.append(j)
    assert all(d is not None for d in depth)
    order = sorted(range(n), key=lambda i: (depth[i], i))
    perm = Random(seed).sample(range(n), n) if not monotone else list(range(n))
    A = A.extract(order, order)
    depths = [depth[i] for i in order]
    lam = [2 + 10 * i for i in perm]
    D = sp.diag(*lam)

    @lru_cache(None)
    def paths(i):
        if i == 0:
            return ((0,),)
        return tuple(p + (i,) for j in range(n)
                     if A[i, j] and depths[j] + 1 == depths[i]
                     for p in paths(j))

    c = []
    for i in range(n):
        c.append(sum(prod((A[u, v] for u, v in zip(p, p[1:])), start=sp.S.One) /
                     prod(lam[i] - lam[u] for u in p[:-1])
                     for p in paths(i)))
    assert all(c)
    lead_det = prod(c) * prod(lam[j] - lam[i] for i, j in combinations(range(n), 2))
    # Track the minimum t-order in every row, directly from (D+tA)^k e0.
    # Terms at higher t-order cannot contribute to a minimal-order future row.
    leading = sp.eye(n)[:, 0]
    rows = [leading]
    for k in range(1, n):
        leading = D * leading + sp.Matrix([
            sum(A[i,j] * leading[j] for j in range(n) if depths[j]+1 == depths[i])
            for i in range(n)])
        rows.append(leading)
    assert sp.Matrix.hstack(*rows).det() == lead_det != 0

    q = n*(n-1)//2
    s = sum(depths)
    bound = q-s+1
    for t in range(1, bound+1):
        F = D+t*A
        orbit = [sp.eye(n)[:, 0]]
        for _ in range(n-1):
            orbit.append(F*orbit[-1])
        if sp.Matrix.hstack(*orbit).det() != 0:
            break
    else:
        raise AssertionError('no candidate found')
    # Independently check the exact t^s coefficient on small instances.
    if n <= 6:
        x = sp.Symbol('t')
        F = D+x*A
        orbit = [sp.eye(n)[:, 0]]
        for _ in range(n-1):
            orbit.append((F*orbit[-1]).applyfunc(sp.expand))
        poly = sp.Poly(sp.Matrix.hstack(*orbit).det(method='domain-ge'), x)
        assert poly.nth(s) == lead_det
        assert all(poly.nth(k) == 0 for k in range(s))
        assert poly.degree() <= q
    return s, bound, t


if __name__ == '__main__':
    rng = Random(20261208)
    for n in (1, 2, 3, 4, 5, 6, 8, 12, 20):
        tree = [(rng.randrange(i), i, rng.choice([-3,-2,-1,1,2,3])) for i in range(1,n)]
        s,b,t = check(n, tree, monotone=False, seed=n)
        print(f'signed tree n={n}, depth sum={s}, search bound={b}, t={t}')
        edges = [(i,j,abs(w)) for i,j,w in tree]
        used = {tuple(sorted((i,j))) for i,j,_ in edges}
        for i,j in combinations(range(n),2):
            if (i,j) not in used and rng.random() < min(0.45, 3/n):
                edges.append((i,j,rng.randrange(1,5)))
        s,b,t = check(n, edges)
        print(f'positive graph n={n}, depth sum={s}, search bound={b}, t={t}')
    t = sp.Symbol('t')
    D = sp.diag(32,2,22,12)
    A = sp.Matrix([[0,1,1,0],[1,0,0,1],[1,0,0,1],[0,1,1,0]])
    x = sp.Matrix([0,t,-t,10])
    assert ((D+t*A)*x-12*x).applyfunc(sp.expand) == sp.zeros(4,1)
    e0 = sp.eye(4)[:,0]
    assert all(sp.expand((x.T*(D+t*A)**k*e0)[0]) == 0 for k in range(4))
    print('PASS: exact rooted connected GST fold checks and diamond resonance guard')
