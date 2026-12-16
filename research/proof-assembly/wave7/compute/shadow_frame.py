#!/usr/bin/env python3
"""Wave-7 lane 7-g compute B: the F1' fixture — a genuinely NON-CYCLIC
middle certificate that still delivers the full center payload.

Setup (the campaign's actual fixture spectrum):
  center fold  M = [[25,0,0],[0,0,-625],[0,1,-14]]  (the exceptional
                block; char poly (x-25)(x^2+14x+625), det = 15625 = 5^6)
  middle world T_mid = diag(M, K) for kernel blocks K:
                K1 = [[0]] (rank 1), K2 = I_2 (rank 2) — the
                blowup/projective-stabilization kernel directions.
  recovery L = the coordinate projection onto the center block (the
                shadow map of the two-step recovery).

Witness construction: middle seeds (a,b,c | 0) — the orbit stays inside
the center block; the middle orbit rank equals the center orbit rank,
strictly less than the middle rank ⇒ the middle certificate is
GENUINELY NON-CYCLIC by construction. The shadow frame (L of the first
center-rank orbit vectors, in the center basis) is the center orbit
frame itself — invertible for every regular center seed — so every
center basis vector has an EXACT preimage in L(span of the middle
orbit): the l1 tolerance closes with gap ZERO and the F1' payload
delivers with NO middle cyclicity.

Method: sympy (exact rational ranks, determinants, modular residues).
Twin: shadow_frame_pari.py (PARI/GP) must agree on every number.
"""
import sympy as sp

M = sp.Matrix([[25, 0, 0], [0, 0, -625], [0, 1, -14]])

def middle_world(kdim):
    if kdim == 1:
        K = sp.Matrix([[0]])
    elif kdim == 2:
        K = sp.eye(2)
    else:
        raise ValueError(kdim)
    return sp.diag(*[M, K]) if kdim == 1 else sp.diag(M[0, 0], M[0, 1], M[0, 2], M[1, 0], M[1, 1], M[1, 2]) if False else sp.zeros(0, 0)

def block_diag2(A, B):
    n, m = A.rows, B.rows
    T = sp.zeros(n + m, n + m)
    for i in range(n):
        for j in range(n):
            T[i, j] = A[i, j]
    for i in range(m):
        for j in range(m):
            T[n + i, n + j] = B[i, j]
    return T

def orbit_frame(T, seed, count):
    cols = []
    x = sp.Matrix(len(seed), 1, seed)
    for _ in range(count):
        cols.append(x)
        x = T * x
    return sp.Matrix.hstack(*cols)

print("=" * 78)
print("F1' WITNESS RUN (sympy): non-cyclic middle certificate, full center payload")
print("=" * 78)
print(f"center fold M = {M.tolist()}")
print(f"det M = {M.det()} = {sp.factorint(M.det())} as prime factorization")
print(f"char poly M = {sp.factor(M.charpoly(sp.Symbol('x')).as_expr())}")

CENTER_SEEDS = {
    "(1,0,0)  (rank-1 seed)": (1, 0, 0),
    "(0,1,0)  (rank-2 seed)": (0, 1, 0),
    "(1,1,0)  (rank-3 seed, det=1600)": (1, 1, 0),
    "(2,3,0)  (mixed)": (2, 3, 0),
}

for kname, K in [("K1 = [0] (rank 1)", sp.Matrix([[0]])),
                 ("K2 = I_2 (rank 2)", sp.eye(2))]:
    T_mid = block_diag2(M, K)
    mid = T_mid.rows
    print(f"\n## middle world: T_mid = diag(M, K) with {kname}, middle rank {mid}")
    for sname, seed in CENTER_SEEDS.items():
        full = list(seed) + [0] * K.rows
        F_mid = orbit_frame(T_mid, full, mid)          # first `mid` orbit vectors
        rank_mid = F_mid.rank()
        # shadow frame: the center-block rows of the middle orbit frame
        shadow = F_mid[0:3, 0:3]
        dshadow = shadow.det()
        mod3 = dshadow % 3
        # the middle certificate is non-cyclic iff rank_mid < mid
        noncyclic = rank_mid < mid
        # F1' closes iff the shadow frame is invertible (gap-0 packets)
        closes = dshadow != 0
        print(f"  seed {sname}: middle orbit rank = {rank_mid}/{mid} "
              f"({'NON-CYCLIC' if noncyclic else 'cyclic'}), "
              f"shadow det = {dshadow}, det mod 3 = {mod3}, "
              f"F1' gap-0 payload: {'DELIVERS' if closes and noncyclic else 'no'}")

print("\n--- the shadow-invariant observation ---")
print("For the two-step recovery with L = coordinate projection, the shadow")
print("frame IS the center-block minor of the middle orbit frame (exact matrix")
print("identity, not merely mod q): det(shadow) = det(center block).")
F_mid = orbit_frame(block_diag2(M, sp.Matrix([[0]])), [1, 1, 0, 0], 4)
print(f"  witness: middle frame (seed (1,1,0|0)) =\n{F_mid.tolist()}")
print(f"  center-block minor = {F_mid[0:3, 0:3].tolist()}")
print(f"  det(center-block minor) = {F_mid[0:3, 0:3].det()}, mod 3 = {F_mid[0:3, 0:3].det() % 3}")

print("\nsympy version:", sp.__version__)
print("DONE sympy shadow-frame run.")
