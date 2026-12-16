"""Exact independent check of the owner all-N pure-curvature determinant."""
from math import prod
from random import Random

import sympy as sp


def check(addresses):
    n = len(addresses)
    lambdas = [2 + 10 * a for a in addresses]
    gaps = [b - a for a, b in zip(lambdas, lambdas[1:])]
    curvature = sp.zeros(n)
    for i, gap in enumerate(gaps):
        curvature[i + 1, i] = gap
        curvature[i, i + 1] = -gap
    seed = sp.eye(n)[:, 0]
    orbit = [seed]
    for k in range(1, n):
        orbit.append(curvature * orbit[-1])
        assert all(orbit[k][j] == 0 for j in range(k + 1, n))
        assert orbit[k][k] == prod(gaps[:k])
    expected = prod(gap ** (n - 1 - i) for i, gap in enumerate(gaps))
    assert sp.Matrix.hstack(*orbit).det() == expected != 0
    previous, current = sp.zeros(n, 1), seed
    for i, gap in enumerate(gaps):
        new = (curvature * current + (gaps[i - 1] if i else 0) * previous) / gap
        assert new == sp.eye(n)[:, i + 1]
        previous, current = current, new
    return expected


if __name__ == '__main__':
    rng = Random(20261208)
    for n in (1, 2, 3, 4, 8, 12, 14, 24, 32):
        result = check(list(range(n)))
        assert result == 10 ** (n * (n - 1) // 2)
        print(f'N={n}, consecutive addresses, determinant=10^{n*(n-1)//2}')
        check(rng.sample(range(1000), n))
    print('PASS: all ordered and irregular address cases')
