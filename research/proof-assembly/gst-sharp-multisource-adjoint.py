"""Exact finite checks of the matching period matrix and node capacities.

The proofs for all p are in gst-sharp-multisource-adjoint.md.
These tests check the claimed combinatorial formulas, not Bertini or
the geometric adjoint comparison.
"""
from functools import lru_cache
from math import comb, factorial
from itertools import product
import argparse

@lru_cache(None)
def matchings(lo, hi):
    if lo > hi:
        return ((),)
    ans = []
    for j in range(lo + 1, hi + 1, 2):
        for left, right in product(matchings(lo + 1, j - 1),
                                   matchings(j + 1, hi)):
            ans.append(((lo, j),) + left + right)
    return tuple(ans)

def right(M):
    return tuple(sorted(b for a, b in M))

def test(p):
    ms = sorted(matchings(1, 2*p), key=right)
    n = comb(2*p, p)//(p+1)
    assert len(ms) == n == len({right(M) for M in ms})
    ids = {right(M):i for i,M in enumerate(ms)}
    nonzeros = 0
    for i,M in enumerate(ms):
        diagonal = None
        for choice in product((0, 1), repeat=p):
            R = tuple(sorted(pair[c] for pair,c in zip(M,choice)))
            if R not in ids:
                continue
            j = ids[R]
            value = (-1)**sum(choice)
            assert j <= i, (p,i,j)
            if i == j:
                diagonal = value
            nonzeros += 1
        assert diagonal == (-1)**p
    m = 10 # arithmetic illustration only; not a proved Bertini threshold
    nodes = n * factorial(p) * m**p
    print(p, n, nonzeros, (-1)**(p*n), nodes, nodes-n, flush=True)

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('max_p',type=int,nargs='?',default=9)
    args=ap.parse_args()
    for p in range(2,args.max_p+1):
        test(p)
