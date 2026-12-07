"""Exact algebra checks for the conic return and primitive padding identities.

These calculations check coefficient identities, not existence of Chow
representatives for arbitrary Hodge vectors.
"""
from fractions import Fraction

import sympy as sp


def check_ruling_intersection():
    xi, ell = sp.symbols("xi ell")

    def integrate_fiber(polynomial):
        reduced = sp.rem(sp.expand(polynomial), xi**2 + ell * xi, xi)
        return sp.expand(reduced).coeff(xi)

    self_normal = ell - xi
    node_section = xi + ell
    gram = sp.Matrix([
        [integrate_fiber(self_normal), integrate_fiber(node_section)],
        [integrate_fiber(node_section), integrate_fiber(self_normal)],
    ])
    anti = sp.Matrix([sp.Rational(1, 2), -sp.Rational(1, 2)])
    assert gram == sp.Matrix([[-1, 1], [1, -1]])
    assert (-gram * anti) == sp.Matrix([1, -1])
    assert (anti.T * gram * anti)[0] == -1
    assert integrate_fiber(xi * (-self_normal + node_section) / 2) == -ell
    # The two ruling divisors sum to the pullback of the branch divisor.
    assert sp.expand(self_normal + node_section - 2*ell) == 0

    # The ambient-generated ring returns only polynomials in the base
    # line class: after integration, no relative coordinate remains.
    for a in range(6):
        for b in range(6):
            value = integrate_fiber(self_normal**a * node_section**b)
            assert value.free_symbols <= {ell}


def check_primitive_padding():
    h, v = sp.symbols("h v")
    for r in range(25):
        polynomial = sum((-1)**i * h**i * v**(r-i) for i in range(r+1))
        product = sp.Poly(sp.expand((h+v) * polynomial), h, v)
        assert all(i > r or j > r for (i, j), coefficient in product.terms()
                   if coefficient)
        assert sp.Poly(polynomial, v).coeff_monomial(v**r) == 1


def check_even_branch():
    # Coordinates: ambient hyperplane H, old exceptional E, new exceptional W.
    for m in range(2, 30, 2):
        e_strict = sp.Matrix([0, 1, -1])
        f_strict = sp.Matrix([m, -1, -1])
        half_branch = sp.Matrix([Fraction(m, 2), 0, -1])
        assert e_strict + f_strict == 2 * half_branch


if __name__ == "__main__":
    check_ruling_intersection()
    check_primitive_padding()
    check_even_branch()
    print("Exact conic checks passed: ruling Gram, signed extraction, "
          "primitive multiplication, padding r=0..24, even branch m=2..28.")
