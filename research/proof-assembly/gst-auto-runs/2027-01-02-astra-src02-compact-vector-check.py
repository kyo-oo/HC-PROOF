"""Finite checks of the compact vector pencil identities. Python 3, no packages.

Each run enumerates a whole transvection orbit in a standard symplectic module.
It checks the central sign, pairing moment, ramified trace and integral defect.
It does not simulate the Hodge class or prove that an algebraic support exists.
"""
from itertools import product
from math import gcd


def pairing(x, y):
    return sum(x[j]*y[j+1]-x[j+1]*y[j] for j in range(0, len(x), 2))


def add(x, a, y, n):
    return tuple((i+a*j) % n for i, j in zip(x, y))


def move(x, d, n):
    return add(x, pairing(x, d), d, n)


def orbit(v, deltas, n):
    seen, todo = {v}, [v]
    while todo:
        x = todo.pop()
        for d in deltas:
            y = move(x, d, n)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def check(r, p, k):
    n = p**k
    e = [tuple(int(i == j) for j in range(r)) for i in range(r)]
    # A spanning chain with consecutive unit symplectic pairings.
    ds = list(e)
    for i in range(2, r, 2):
        ds[i] = add(e[i], -1, e[i-2], n)
    v = next(x for x in product(range(n), repeat=r)
             if all(gcd(pairing(x, d), n) == 1 for d in ds))
    O = orbit(v, ds, n)
    assert len(O) == n**r - (n//p)**r
    assert all(tuple(-t % n for t in x) in O for x in O)
    assert all(sum(x[i]*x[j] for x in O) % n == 0
               for i in range(r) for j in range(i, r))

    # Produce -I on each successive orthogonal pair. The transvection
    # in the projection of a later chain element is obtained by cancellation.
    for i in range(2, r, 2):
        a, b = e[i], tuple(-t for t in e[i-2])
        for x in e:
            z = move(move(x, add(a, 1, b, n), n), add(a, -1, b, n), n)
            z = add(z, -2*pairing(z, b), b, n)
            assert z == move(move(x, a, n), a, n)
    for x in e:
        z = x
        for i in range(0, r, 2):
            for _ in range(2):
                for d in (e[i], e[i+1], e[i]):
                    z = move(z, d, n)
        assert z == tuple(-t % n for t in x)

    for d in ds:
        a = pairing(v, d)
        cycle = {add(v, j*a, d, n) for j in range(n)}
        assert len(cycle) == n
        assert all(sum(x[i] for x in cycle) % n == 0 for i in range(r))
        # Integer divided displacement. Do not reduce before the division.
        lifted = tuple(q+n*a*t for q, t in zip(v, d))
        defect = tuple((q-u)//n for q, u in zip(lifted, v))
        assert gcd(pairing(v, defect), n) == 1
        assert pairing(v, defect) == a*a
    print("rank", r, "n", n, "orbit", len(O), "degree mod p", len(O) % p)


if __name__ == "__main__":
    for case in [(2,3,1), (2,3,2), (2,3,3), (2,5,2), (4,3,1), (4,3,2), (4,5,1)]:
        check(*case)
