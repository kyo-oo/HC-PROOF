"""Verify the binary section Gram matrix for the variable sextic receipt.

Run with Python and SymPy. The gcd is homogeneous so it counts infinity too.
"""
import sympy as S

s, t = S.symbols("s t")
w = S.exp(2 * S.pi * S.I / 3)
c = S.root(2, 3)
sections = (
    [(-w**i * s**2, t**3) for i in range(2)]
    + [(-w**i * t**2, s**3) for i in range(2)]
    + [(e * c * w**i * s * t, s**3 + e * t**3)
       for e in [1, -1] for i in range(2)]
)
field = S.QQ.algebraic_field(w, c)


def binary(form):
    return S.Poly(form, s, t, domain=field)


def entry(i, j):
    if i == j:
        return -2
    a, b = sections[i]
    x, y = sections[j]
    return binary(a - x).gcd(binary(b - y)).total_degree() - 1


if __name__ == "__main__":
    assert all(binary(b**2 - a**3 - s**6 - t**6).is_zero for a, b in sections)
    gram = S.Matrix(8, 8, entry)
    assert gram == S.diag(*[S.Matrix([[-2, 1], [1, -2]])] * 4)
    assert gram.det() == 81 and gram.rank() == 8
    assert 3 * gram.inv() == S.diag(*[S.Matrix([[-2, -1], [-1, -2]])] * 4)
    print(gram, gram.det(), gram.rank(), 3 * gram.inv())
