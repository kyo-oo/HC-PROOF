#!/usr/bin/env python3
"""Independent exact rational arithmetic; NOT a proof of source geometry."""
from fractions import Fraction as Q
from random import Random


def rank(a):
    a = [list(map(Q, row)) for row in a]
    if not a:
        return 0
    r = 0
    for j in range(len(a[0])):
        piv = next((k for k in range(r, len(a)) if a[k][j]), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        x = a[r][j]
        a[r] = [t / x for t in a[r]]
        for k in range(len(a)):
            if k != r:
                x = a[k][j]
                a[k] = [u - x*v for u, v in zip(a[k], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def mv(a, x):
    return [sum(Q(u)*v for u, v in zip(row, x)) for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(a, b):
    return [[sum(Q(u)*v for u,v in zip(row,col)) for col in zip(*b)] for row in a]


def path(m):
    return [[int(i == j) - int(i == j+1) for j in range(m-1)] for i in range(m)]


def prefix(m):
    return [[int(j <= i) for j in range(m)] for i in range(m-1)]


# Exact rank/return of the whole contracted line chain. The empty
# chain is included: its only vertex receipt has zero charge iff 0.
assert path(1) == [[]]
rng = Random(20261214)
for m in range(2, 33):
    d = path(m)
    p = prefix(m)
    assert rank(d) == m-1
    assert mm(p,d) == eye(m-1)
    x = [Q(rng.randint(-20,20),rng.randint(1,11)) for _ in range(m-1)]
    y = mv(d,x)
    assert sum(y) == 0 and mv(p,y) == x
    y = [Q(rng.randint(-20,20),rng.randint(1,11)) for _ in range(m-1)]
    y += [-sum(y)]
    assert mv(d,mv(p,y)) == y
print("path rank, every edge read, zero-charge return: m=1..32")

# The old rank comparison fails, but the joint-rank comparison succeeds.
D = [[1,0,0],[0,1,0]]
M = [[0,0,1]]
c = [Q(0),Q(0),Q(1)]
assert rank(D) > rank(M)
assert rank(D+M) == rank(D)+1
assert mv(D,c) == [0,0] and mv(M,c) == [1]

# The raw seam is injective and could have enormous dimension.
# Removing the read-specific already repairable boundary W permits
# the source coefficient 1 even though the original seam has no kernel.
D_raw = eye(3)
D_visible = [[0,0,1]]
M = [[1,0,0]]
c = [Q(1),Q(0),Q(0)]
assert rank(D_raw) == 3 and rank(D_visible) == rank(M) == 1
assert rank(D_visible+M) == 2
assert mv(D_raw,c) != [0,0,0]
assert mv(D_visible,c) == [0] and mv(M,c) == [1]
print("observable joint rank: raw width and strict visible-rank tests can both fail")

# Residual exactly visible to the boundary modulo the native image.
# The joint rank cannot increase for this missing source model.
D = [[2,-3,5]]
M = [[2,-3,5]]
assert rank(D+M) == rank(D)
print("missing target discriminator: joint rank equals boundary rank")

# The genuine geometric polynomial count has a precise (m-1)-fold
# difference in the shifted weight, including the outer degree shell.
def at(a,i):
    return a[i] if 0 <= i < len(a) else 0
checks = 0
for n in range(2,15):
    d = [0] + [rng.randint(0,8) for _ in range(n-1)] + [0]
    for m in [1,2,3,4,8,16,32]:
        r = [at(d,q)+(2+m)*at(d,q-1)+at(d,q-2) for q in range(n+3)]
        y = [at(d,q)+3*at(d,q-1)+at(d,q-2) for q in range(n+3)]
        assert [a-b for a,b in zip(r,y)] == [(m-1)*at(d,q-1) for q in range(n+3)]
        checks += 1
print("colliding conic count identities:", checks, "graded examples")

# Abstract degree-zero double-graph source: adding degree line returns
# the full original rank iff the odd seam source returns kernel(degree).
for n in range(1,10):
    for s in range(n):
        # target Hodge dim n, available sources degree line plus s edge directions
        degree_line = [int(i == 0) for i in range(n)]
        edges = [[int(i == j) for i in range(n)] for j in range(1,s+1)]
        assert rank([degree_line]+edges) == 1+rank(edges)
        assert (rank([degree_line]+edges) == n) == (rank(edges) == n-1)
print("double graph anti-edge return: degree line + actual zero-degree directions")

# Fresh-prime intersection receipt on the actual path Gram form.
def det(a):
    a = [list(map(Q,row)) for row in a]
    out = Q(1)
    for j in range(len(a)):
        k = next((k for k in range(j,len(a)) if a[k][j]),None)
        if k is None:
            return Q(0)
        if k != j:
            a[j],a[k] = a[k],a[j]
            out = -out
        u = a[j][j]
        out *= u
        a[j] = [x/u for x in a[j]]
        for k in range(j+1,len(a)):
            u = a[k][j]
            a[k] = [x-u*y for x,y in zip(a[k],a[j])]
    return out

def cartan(n):
    return [[2*int(i==j)-int(abs(i-j)==1) for j in range(n)] for i in range(n)]

def tensor(a,b):
    return [[u*v for u in ra for v in rb] for ra in a for rb in b]

def val(a, prime):
    a=Q(a)
    def vi(k):
        r=0
        assert k!=0
        while k%prime==0:
            k//=prime; r+=1
        return r
    return vi(a.numerator)-vi(a.denominator)

G = [[2,1,0],[1,3,1],[0,1,4]]
A = [[2,1],[1,3]]
DP, DA = det(G), det(A)
def ratio(m):
    return det(tensor(cartan(m-1),G))/det(tensor(cartan(m-1),A))
for n in range(1,33):
    assert det(cartan(n)) == n+1
for m in [2,3,5,7,11]:
    assert ratio(m) == m*(DP/DA)**(m-1)
for ell in [2,3,5,7,11]:
    if DP.numerator % ell and DA.numerator % ell:
        assert val(ratio(ell),ell) == 1
assert 2*val(ratio(2),2)-val(ratio(3),2) == 2
print("Cartan determinant, tensor seam and two-chart prime valuation passed")
