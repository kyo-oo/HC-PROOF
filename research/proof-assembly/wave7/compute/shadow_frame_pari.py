#!/usr/bin/env python3
"""Wave-7 lane 7-g compute B (PARI twin): the F1' witness run.

Must agree with shadow_frame.py (sympy) on every load-bearing number.
"""
from cypari2 import Pari

pari = Pari()

def pmat(L):
    rows = "; ".join(", ".join(str(int(e)) for e in row) for row in L)
    return pari(f"[{rows}]")

M = pmat([[25, 0, 0], [0, 0, -625], [0, 1, -14]])

def block_diag2(A, B, na, nb):
    T = [[0] * (na + nb) for _ in range(na + nb)]
    Al = [[int(A[i][j]) if not isinstance(A[0][0], list) else 0 for j in range(na)] for i in range(na)]
    return T  # placeholder (unused)

def block_diag_lists(A, B):
    na, nb = len(A), len(B)
    T = [[0] * (na + nb) for _ in range(na + nb)]
    for i in range(na):
        for j in range(na):
            T[i][j] = A[i][j]
    for i in range(nb):
        for j in range(nb):
            T[na + i][na + j] = B[i][j]
    return T

def orbit_cols(T_lists, seed, count):
    n = len(T_lists)
    x = list(seed)
    cols = []
    for _ in range(count):
        cols.append(list(x))
        x = [sum(T_lists[i][j] * x[j] for j in range(n)) for i in range(n)]
    return cols

def det_of(cols):
    return int(pari.matdet(pmat(cols))) if len(cols) == len(cols[0]) else None

print("=" * 78)
print("F1' WITNESS RUN (PARI/GP): non-cyclic middle certificate, full payload")
print("=" * 78)
print(f"center fold M = {pari(M)}")
print(f"det M = {int(pari.matdet(M))}; factor = {pari.factor(pari.matdet(M))}")
print(f"charpoly M = {pari.charpoly(M)}")

Ml = [[25, 0, 0], [0, 0, -625], [0, 1, -14]]
CENTER_SEEDS = {
    "(1,0,0)": (1, 0, 0),
    "(0,1,0)": (0, 1, 0),
    "(1,1,0)": (1, 1, 0),
    "(2,3,0)": (2, 3, 0),
}

for kname, Kl in [("K1 = [0] (rank 1)", [[0]]), ("K2 = I_2 (rank 2)", [[1, 0], [0, 1]])]:
    Tl = block_diag_lists(Ml, Kl)
    mid = len(Tl)
    print(f"\n## middle world: T_mid = diag(M, K) with {kname}, middle rank {mid}")
    for sname, seed in CENTER_SEEDS.items():
        full = list(seed) + [0] * len(Kl)
        cols = orbit_cols(Tl, full, mid)
        Fmid = pmat([cols[i] for i in range(mid)])  # columns as rows for pmat (transpose!)
        # rank of the middle frame (columns = orbit vectors):
        rank_mid = int(pari.matrank(Fmid))
        # shadow: first 3x3 minor
        minor = pmat([[cols[i][j] for i in range(3)] for j in range(3)])
        dshadow = int(pari.matdet(minor))
        mod3 = dshadow % 3
        noncyclic = rank_mid < mid
        closes = dshadow != 0
        print(f"  seed {sname}: middle orbit rank = {rank_mid}/{mid} "
              f"({'NON-CYCLIC' if noncyclic else 'cyclic'}), "
              f"shadow det = {dshadow}, det mod 3 = {mod3}, "
              f"F1' gap-0 payload: {'DELIVERS' if closes and noncyclic else 'no'}")

print("\nPARI version:", pari.pari_version())
print("DONE PARI shadow-frame run.")
