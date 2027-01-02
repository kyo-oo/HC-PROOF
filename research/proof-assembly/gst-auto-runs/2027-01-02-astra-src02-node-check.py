"""Finite checks for the ordinary-node pair and the Abel sum.

These computations use integer component indices. They do not test the
geometric hypotheses on a compactification or prove existence of a source.
"""
from itertools import product, permutations
from collections import Counter


def check_arcs():
    cases = 0
    for n in [3, 5, 9, 25]:
        for e, length, d in [(1, 1, 1), (n*n, n, n*n), (n*n, 1, n*n)]:
            assert (length * d) % e == 0
            for left, right, rho in product(range(-5, 6), range(-5, 6), [1, n, n*n]):
                M = 3 + abs(d * (left - right))
                N = e * M
                image = d * (left + (length*M-1)*right)
                assert (rho*image) % (rho*N) == (rho*d*(left-right)) % (rho*N)
                assert ((rho*image) % (rho*N) == 0) == (left == right)
                cases += 1
    print("arc and further ramification tests", cases)


def check_blocks():
    for d in range(2, 8):
        edges = {tuple(sorted(p[:2])) for p in permutations(range(d))}
        assert len(edges) == d*(d-1)//2
        accepted = [h for h in product([-1, 0, 1], repeat=d)
                    if all(h[i] == h[j] for i, j in edges)]
        assert accepted == [(j,) * d for j in [-1, 0, 1]]
    edges = [(0, 1), (1, 2), (3, 4), (4, 5)]
    accepted = [h for h in product([-1, 0, 1], repeat=6)
                if all(h[i] == h[j] for i, j in edges)]
    assert len(accepted) == 9
    assert all(sum(h) % 3 == 0 for h in accepted)
    print("symmetric groups through 7 and two blocks of size 3 verified")


def check_norms():
    for g, m in product(range(1, 6), range(2, 8)):
        counts = Counter()
        for config in product(range(m), repeat=g):
            counts.update(enumerate(config))
        assert len(counts) == g*m
        assert set(counts.values()) == {m**(g-1)}
        assert sum(counts.values()) == g*m**g
    print("30 Abel sums verified")


if __name__ == "__main__":
    check_arcs()
    check_blocks()
    check_norms()
