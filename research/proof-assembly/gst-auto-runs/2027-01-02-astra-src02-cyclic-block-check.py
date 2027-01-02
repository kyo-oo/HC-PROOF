"""Finite arithmetic checks for the cyclic block return. No geometry is simulated."""
from math import gcd


def shift(v, a=1):
    n = len(v)
    return [v[(i-a) % n] for i in range(n)]


def difference(x, y):
    return [a-b for a,b in zip(x, y, strict=True)]


def check(n):
    # Z[G] with basis 1,s,...,s^(n-1).  N is the all-ones vector.
    S = list(range(n))
    N = [1]*n
    assert difference(shift(S), S) == [n-1]+[-1]*(n-1)
    # Quotient by Z N, then the coefficient of s minus that of 1
    # is the integral dual testing primitivity on the first handle copy.
    dual = lambda v: v[1]-v[0]
    assert dual(S) == 1 and dual(N) == 0
    assert all(dual(shift(S,j)) % n == 1 for j in range(n))
    reads = [dual(shift([1]+[0]*(n-1), j)) for j in range(n)]
    assert sum(reads) == 0
    cases = 0
    for d in range(1, n+1):
        if n % d:
            continue
        m = n//d
        b = [j//d for j in range(n)]
        F = [j%d for j in range(n)]
        assert difference(S, [d*v for v in b]) == F
        assert shift(F,d) == F
        assert difference(shift(b,d), b) == [m-1]*d+[-1]*(n-d)
        assert difference(shift(F), F) == [d-1 if j%d==0 else -1 for j in range(n)]
        # Torsor sum over sigma^(h*d): actual first differences telescope.
        assert [sum(j < h*d for h in range(m)) for j in range(n)] == [m-1-x for x in b]
        block_reads = [sum(reads[i::d]) for i in range(d)]
        q = sum(i*v for i,v in enumerate(block_reads))
        assert q == dual(F) == int(d>1)
        assert (dual(S)-q) % d == 0
        if gcd(d,m)>1:
            assert q==1 and (m % gcd(d,m)) == 0
            cases += 1
    return cases


if __name__ == "__main__":
    levels = list(range(2,101)) + [121,125,169,243,289,343,625,729]
    print("levels:",len(levels),"largest:",max(levels))
    print("noncoprime block tests:",sum(map(check,levels)))
    print("OK")
