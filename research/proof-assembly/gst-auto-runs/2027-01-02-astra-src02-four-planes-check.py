"""Exact identities in the four-plane construction, using Python and SymPy."""
from itertools import combinations
import sympy as S


def verify_planes():
    # Normalize b=sum X_j^2 and a=sum c_j X_j^2.
    variables = S.symbols("X0:4")
    c = [2, 3, 5, 7]
    a = sum(d * u**2 for d, u in zip(c, variables))
    b = sum(u**2 for u in variables)
    normals = []
    for i, d in enumerate(c):
        j, k, m = [(i + offset) % 4 for offset in (1, 2, 3)]
        v = S.sqrt(d - c[j]) * variables[j]
        w = S.I * S.sqrt(d - c[k]) * variables[k]
        p, q = v + w, v - w
        r = S.sqrt(d - c[m]) * variables[m]
        assert S.expand(d * b - a - p * q - r**2) == 0
        x = d * b
        y = S.sqrt(d * (d - 1)) * b * r
        assert S.expand(x * (x - a) * (x - b) - y**2 - d * (d - 1) * b**2 * p * q) == 0
        normals.append([p.coeff(u) for u in variables])
    for i, j in combinations(range(4), 2):
        # Nonconstant t is equivalent to rank two for the restricted forms.
        kernel = S.Matrix([normals[i], normals[j]]).nullspace()
        assert len(kernel) == 2
        L = S.Matrix.hstack(*kernel)
        ar, br = L.T * S.diag(*c) * L, L.T * L
        assert S.Matrix([list(ar), list(br)]).rank() == 2


def verify_lattices():
    # Orthogonal conic differences, two intersections in a split section.
    M = -4 * S.eye(4)
    assert M.det() == 256 and 4 * M.inv() == -S.eye(4)
    Q = S.Matrix([[-2, 1, 0], [1, -2, 1], [0, 1, -2]])
    v = S.Matrix([0, 1, 0])
    correction = -Q.inv() * v
    assert Q * correction + v == S.zeros(3, 1)
    square = -2 + (v.T * correction)[0]
    assert square == -1
    # Local monodromies at zero, one, extra sign point and infinity.
    A = S.Matrix([[1, 2], [0, 1]])
    B = S.Matrix([[1, 0], [-2, 1]])
    I = S.eye(2)
    ops = [A, B, -I, -(A * B).inv()]
    assert A * B * ops[2] * ops[3] == I
    assert [(T - I).rank() for T in ops] == [1, 1, 2, 1]
    assert sum((T - I).rank() for T in ops) - 4 == 1
    print("conic determinant", M.det(), "correction", list(correction), "square", square)


if __name__ == "__main__":
    verify_planes()
    verify_lattices()
    print("four sections, six nonconstant pair lines and local ranks verified")
