"""Exact finite checks for the two-quadric orbit, nodal cuts and incidence maps."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod

import sympy as sp


def top_coefficient(power, degree, numerator, denominator):
    """[t^degree] (1+numerator*t)^power / (1+denominator*t)^2."""
    return sum(
        comb(power, i) * numerator**i * (-denominator)**(degree-i) * (degree-i+1)
        for i in range(degree + 1)
    )


def pencil_checks(p):
    length = 2 * p + 3
    assert 4 * top_coefficient(length, 2*p, 1, 2) == 4*(p+1)
    for k in range(p+2):
        r = p-k
        intersection = top_coefficient(r+2, r, 1, 2) if r >= 0 else 0
        assert 4*intersection-1 == (-1)**(p+k)*(length-2*k)
    for m in range(1, 9):
        conormal = top_coefficient(p+2, p, m-1, m-2)
        assert conormal == sum((j+1)*(m-1)**(p-j) for j in range(p+1))
    weights = range(1, length+1)
    total = sum(weights)
    eigenvalues = [total] + [2*i-total for i in weights]
    assert len(set(eigenvalues)) == length+1
    # Recover each individual eigendirection from the seed by interpolation.
    for i, eigenvalue in enumerate(eigenvalues):
        others = eigenvalues[:i] + eigenvalues[i+1:]
        normalization = prod(eigenvalue-other for other in others)
        assert normalization
        assert [Fraction(prod(x-other for other in others), normalization)
                for x in eigenvalues] == [int(i == j) for j in range(length+1)]


def constructed_hyperplanes(p):
    # Calculations only use squared coefficients, so rational arithmetic
    # suffices even when the coordinate hyperplane is defined over a radical.
    t = sp.symbols("t")
    length = 2*p+3
    roots = list(range(1, length+1))
    f = sp.Poly.from_list([1], t)
    for a in roots:
        f *= sp.Poly(t-a, t)
    cofactors = [f.exquo(sp.Poly(t-a, t)) for a in roots]
    derivative = f.diff()
    assert all(sum(sp.Rational(a**j, derivative.eval(a)) for a in roots) == 0
               for j in range(2*p+2))

    def check_form(b_form):
        squared = [sp.Rational(b_form.eval(a), derivative.eval(a)) for a in roots]
        interpolated = sum((b2*q for b2, q in zip(squared, cofactors)), sp.Poly(0,t))
        assert (interpolated - b_form).is_zero
        return squared

    g = sp.Poly(prod(t+a for a in range(1, p+2)), t)
    check_form(g*g)
    assert (g*g).gcd((g*g).diff()).monic() == g.monic()
    for root in range(-p-1, 0):
        quotient = g.exquo(sp.Poly(t-root, t))
        u2 = [sp.Rational(quotient.eval(a)**2, derivative.eval(a)) for a in roots]
        assert sum(u2) == sum(a*u for a,u in zip(roots,u2)) == 0

    c = sp.Poly(prod(t+a for a in range(1, length-2)), t)
    for i, ai in enumerate(roots):
        b_form = sp.Poly((t-ai)**2,t)*c
        squared = check_form(b_form)
        assert (b_form.gcd(b_form.diff()).monic() - sp.Poly(t-ai,t)).is_zero
        assert squared[i] == 0 and all(x for j,x in enumerate(squared) if j != i)
        assert sum(b2/(aj-ai) for aj,b2 in zip(roots,squared) if aj != ai) == 0
        assert sum(b2/(aj-ai)**2 for aj,b2 in zip(roots,squared) if aj != ai) != 0

    # Two square determinants with complementary sets of corank-two fibers.
    first = tuple(roots[:p+1])
    second = tuple(roots[p+1:2*p+2])
    for packet in (first, second):
        g = sp.Poly(prod(t-a for a in packet), t)
        squared = check_form(g*g)
        for i, ai in enumerate(roots):
            if ai in packet:
                assert squared[i] == 0
                assert sum(b2/(aj-ai) for aj,b2 in zip(roots,squared) if aj != ai) == 0
                assert sum(b2/(aj-ai)**2 for aj,b2 in zip(roots,squared) if aj != ai) != 0
            else:
                assert squared[i] != 0
    # Each cut detects the indexed delta_i and the unflipped plane direction.
    eye = sp.eye(length)
    plane = sp.ones(1,length)
    rows = [eye.row(roots.index(a)) for a in first+second]
    assert sp.Matrix.vstack(*rows[:p+1],plane).rank() == p+2
    assert sp.Matrix.vstack(*rows,plane).rank() == length


def incidence_checks():
    v = sp.symbols("v")
    for width in range(2, 12):
        shift = sp.zeros(width)
        for i in range(width-1):
            shift[i+1,i] = v/2
        inverse = sum(((-shift)**j for j in range(width)), sp.zeros(width))
        assert (sp.eye(width)+shift)*inverse == sp.eye(width)
    t, a = sp.symbols("t a")
    for r in range(2, 13):
        top = sum(comb(r,i)*a**i*(-a-t)**(r-1-i) for i in range(r))
        assert sp.Poly(top, t).LC() == (-1)**(r-1)
        for p in range(1, 21):
            n = 2*p+r
            for c in range(r):
                rho = n+1-c
                if rho%2 == 0:
                    j = n-rho//2
                    assert p+r-1-j == (r-1-c)//2


def curve_product_checks():
    for p in range(1, 16):
        n = 2*p
        for r in range(1, 13):
            length = n+r+1
            euler = 2**r * sum(comb(length,n-j)*(-2)**j*comb(r+j-1,j)
                                for j in range(n+1))
            sizes = range(n+2, length+1, 2)
            rank = 1 + sum(comb(length,m)*comb(m-2,n) for m in sizes)
            assert rank == euler-n
            hodge_rank = 1 + sum(comb(length,m) for m in sizes)
            assert 1 <= hodge_rank <= rank
            if r == 2:
                assert rank == hodge_rank == n+4
            for m in (4*p*max(1,r-1), 4*p*max(1,r-1)+1):
                nodes = sum(comb(r+j-1,j)*(m-1)**(p-j) for j in range(p+1))
                normal_top = sum(comb(p+r,p-j)*(m-1)**(p-j)
                                 *comb(r+j-1,j)*(2-m)**j for j in range(p+1))
                assert normal_top == nodes and 2*nodes > m*(m+r-1)**(p-1)
    for length in range(4, 14):
        values = set()
        for size in range(0,length+1,2):
            for subset in combinations(range(length),size):
                values.add(sum(2**i*(-1 if i in subset else 1)
                               for i in range(length-1)))
        assert len(values) == 2**(length-1)


if __name__ == "__main__":
    for p in range(1, 26):
        pencil_checks(p)
    for p in range(1, 8):
        constructed_hyperplanes(p)
    incidence_checks()
    curve_product_checks()
    print("Exact checks passed: orbit/Gram p=1..25, hyperplanes p=1..7, "
          "ambient projector widths 2..11, complete-intersection returns r=2..12; curve-product Betti ranks and node bounds p=1..15, r=1..12.")
