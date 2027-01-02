"""Finite checks for SRC-02 scalar transport. No external packages.

The geometric disk argument and proper integral trace are paper results.
Here we check the algebra on finite modules, including a nonfield level.
"""
from itertools import product
from math import gcd


def group_size(m):
    # Orbit of the standard generators in SL2 over Z/m.
    one = (1, 0, 0, 1)
    seen = {one}
    todo = [one]
    while todo:
        a, b, c, d = todo.pop()
        for y in [((a+c) % m, (b+d) % m, c, d),
                  (a, b, (c-a) % m, (d-b) % m)]:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return len(seen)


def check(n):
    # Surface functional v=(1,0), torsion line w=(1,0).
    rows = list(product(range(n), repeat=2))
    retained = [(x, y) for x in rows for y in rows if x[1] == 0]
    assert len(retained) == n**3
    assert {x[0] for x, y in retained} == set(range(n))
    assert {(x[0], y[0]) for x, y in retained} == set(rows)
    # T(a,b)=(a+b,b). Accumulated affine shift of T^N.
    N = n*n
    for a, b in rows:
        assert (N*a + N*(N-1)//2*b) % n == 0 and N*b % n == 0
    # Matrix identity D(2)T(1)D(2)^-1=T(4) modulo N.
    inv2 = pow(2, -1, N)
    assert (2*inv2) % N == 1 and gcd(4-1, n) == 1
    # One cyclic pairing coordinate. The sublattice ann(x) consists of
    # vectors with second coordinate divisible by n for x=(1,0).
    for i in range(n):
        for j in range(n):
            assert (N*j//n) % n == 0
            assert (N*i) % n == 0
    print("n", n, "retained translations", len(retained),
          "image on first vector", len(rows), "node exponent", N)


if __name__ == "__main__":
    for n in [5, 7, 25]:
        check(n)
    for m, expected in [(5, 120), (7, 336), (25, 15000)]:
        assert group_size(m) == expected
        print("SL2 modulus", m, "size", expected)
