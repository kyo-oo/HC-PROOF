"""Exact arithmetic accompanying the connected-ample signed-copy derivation.

This tests coefficients and finite ranks, not geometric source existence.
"""
from sympy import Matrix, symbols, expand, cancel, Rational

h, d, a, b, K, r = symbols("h d a b K r", nonzero=True)
s1, s2 = -d + a*h, 2*d + b*h
assert expand(d-s1-s2) == expand(-(a+b)*h)
assert expand(K*h-2*s1-s2) == expand((K-2*a-b)*h)
assert Matrix([[2, 1]]) * Matrix([[1, 0], [-1, 1]]) == Matrix([[1, 1]])
assert cancel(-1/(2*r)*(-2*r)) == 1

# Product padding: h^(m+1) a = v^(m+1) = 0.
x, y = symbols("x y")
from sympy import Poly
for m in range(25):
    z = sum((-1)**j*x**j*y**(m-j) for j in range(m+1))
    assert all(i > m or j > m for (i,j), c in Poly(expand((x+y)*z), x,y).terms() if c)
    assert Poly(z,y).coeff_monomial(y**m) == 1

# A cyclic graph on k copies: seed e0-e1, all adjacent differences.
for k in range(2, 31):
    C = Matrix(k,k,lambda i,j: int(i==(j+1)%k))
    v = Matrix([1,-1]+[0]*(k-2))
    orbit = Matrix.hstack(*(C**i*v for i in range(k)))
    assert orbit.rank() == k-1
    assert orbit * Matrix([1]*k) == Matrix.zeros(k,1)
    assert Matrix([[1]*k])*orbit == Matrix.zeros(1,k)
    # All copy weights are exact and their ambient pushforward cancels.
    assert orbit[:, :k-1].rank() == k-1
print("normal/ample coefficients, exceptional degrees, return identity, product padding 0..24, augmentation ranks 2..30: all exact checks passed")
