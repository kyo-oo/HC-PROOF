"""Exact check of the Mumford invariant projection in the companion proof."""
from itertools import product
import sympy as sp

x = sp.symbols("x1:4")
y = sp.symbols("y1:4")
s13 = dict(zip(x + y, tuple(a - b for a, b in zip(x, y)) + tuple(-b for b in y)))
monomials = [sp.prod(t) for t in product(*zip(x, y))]

def project(tensor):
    return sp.expand((tensor - tensor.xreplace(s13)) / 2)

def coordinates(tensor):
    polynomial = sp.Poly(tensor, *(x + y))
    return sp.Matrix([polynomial.coeff_monomial(monomial) for monomial in monomials])

adjoint = [(2*y[i] - x[i]) * sp.prod(x[j] for j in range(3) if j != i)
           for i in range(3)]
pairings = [sp.prod(x), sp.prod(y), sp.prod(b - a for a, b in zip(x, y))]
for left in range(3):
    for right in range(left + 1, 3):
        other = 3 - left - right
        expected = (y[left]*x[right] - x[left]*y[right]) * (2*x[other] - y[other])
        assert project(adjoint[left] - adjoint[right]) == sp.expand(expected)
assert project(sum(adjoint)) == project(pairings[1] + pairings[2])
divisor_matrix = sp.Matrix.hstack(*(coordinates(project(t)) for t in pairings))
extra_matrix = sp.Matrix.hstack(*(coordinates(project(adjoint[0] - t))
                                  for t in adjoint[1:]))
assert divisor_matrix.rank() == 2
assert extra_matrix.rank() == 2
assert divisor_matrix.row_join(extra_matrix).rank() == 4
print("PASS: projected divisor rank 2, independent trace-zero adjoint rank 2")
