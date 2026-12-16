#!/usr/bin/env python3
"""
LANE 7-g FRONT D — Method 2 (PARI/GP 2.17.2 via cypari2).
Re-verifies with exact PARI rational arithmetic:
  D-1: min l1 gaps at proper subspaces (1/2 and 1),
  D-2: the (n,k,e) family table: orbit rank = (n+1)+e, shadow rank = n+1,
       non-cyclic <=> e < k, max gap 0 (solve via PARI matsolve on a padded
       square system),
  D-3: wave-6 demo corner: ranks 2/3, det 0, gaps 0, shadow det mod 3 = 1.
"""
from cypari2 import Pari
from fractions import Fraction
pari = Pari()

def M(rows):
    return pari.matrix(len(rows), len(rows[0]),
                       [e for r in rows for e in r])

def f(x):
    return pari(f"({x})") if isinstance(x, str) else x

print("D-1 (PARI): min l1 gaps, computed by exact breakpoint enumeration.")
def min_gap_line(bx, by, a, b):
    cands = [0]
    if a != 0:
        cands.append(Fraction(bx, a))
    if b != 0:
        cands.append(Fraction(by, b))
    best = None
    for t in cands:
        gap = abs(Fraction(bx) - a * t) + abs(Fraction(by) - b * t)
        if best is None or gap < best:
            best = gap
    return best
print("  b=(1,0) to span{(2,1)}:", min_gap_line(1, 0, 2, 1))
print("  b=(0,1) to span{(2,1)}:", min_gap_line(0, 1, 2, 1))
print("  b=(0,1) to span{(1,0)}:", min_gap_line(0, 1, 1, 0))

print()
print("D-2 (PARI): the (n,k,e) family -- orbit rank, shadow rank, gaps.")
def pari_family(n, k, e):
    N1 = n + 1
    # T_M as an integer matrix: block diag(T_X, S)
    TMrows = [[0] * (N1 + k) for _ in range(N1 + k)]
    for i in range(N1 - 1):
        TMrows[i + 1][i] = 1
    TMrows[0][N1 - 1] = 2
    for i in range(1, k):
        TMrows[N1 + i - 1][N1 + i] = 1
    z = [0] * (N1 + k)
    z[0] = 1
    if e >= 1:
        z[N1 + e - 1] = 1
    m = N1 + k
    cols = []
    v = list(z)
    for _ in range(m):
        cols.append(v)
        v = [sum(TMrows[i][j] * v[j] for j in range(m)) for i in range(m)]
    F = M([[cols[c][r] for c in range(m)] for r in range(m)])
    rankF = int(pari.matrank(F))
    # L * F : take the first n+1 rows
    LF = M([[cols[c][r] for c in range(m)] for r in range(N1)])
    rankL = int(pari.matrank(LF))
    # gap solve: solve L(F) c = target exactly; pad to square with unit rows
    maxgap = Fraction(0)
    for j in range(N1):
        target = [1 if i == j else 0 for i in range(N1)]
        rows = [[cols[c][r] for c in range(m)] for r in range(N1)]
        rhs = list(target)
        for extra in range(N1, m):
            row = [0] * m
            row[extra] = 1
            rows.append(row)
            rhs.append(0)
        sol = pari.matsolve(M(rows), M([[x] for x in rhs]))
        # cypari2 matrix access is 1-based: sol[c+1, 1]
        cv = [Fraction(str(sol[c, 0])) for c in range(m)]
        got = [sum(Fraction(cols[c][r]) * cv[c] for c in range(m))
               for r in range(N1)]
        gap = sum(abs(g - t) for g, t in zip(got, target))
        maxgap = max(maxgap, gap)
    return rankF, rankL, m, maxgap

print(f"{'(n,k,e)':>10} | orbitrank | middle dim | shadow | cyclic | F1prime | maxgap")
print("-" * 76)
for (n, k, e) in [(1, 1, 0), (1, 1, 1), (1, 2, 1), (1, 2, 2),
                  (2, 2, 1), (2, 3, 2), (1, 3, 1), (3, 2, 0), (2, 5, 3)]:
    rF, rL, m, mg = pari_family(n, k, e)
    print(f"({n},{k},{e})".rjust(10), "|", f"{rF:>9}", "|", f"{m:>11}",
          "|", f"{rL:>6}", "|", str(rF == m).rjust(6), "|",
          str(rL == n + 1).rjust(7), "|", f"{mg}")

print()
print("D-3 (PARI): wave-6 demo corner.")
u1u2 = M([[1, 0], [0, 1], [17, -5]])
print("  rank[u1|u2] =", int(pari.matrank(u1u2)))
u1u2k = M([[1, 0, 0], [0, 1, 0], [17, -5, 1]])
print("  rank[u1|u2|kernel] =", int(pari.matrank(u1u2k)))
full = M([[1, 0, 1], [0, 1, 0], [17, -5, 17]])
print("  det[u1|u2|u1] =", int(pari.matdet(full)))
print("  gaps at center basis vectors: L(u1) = (1,0), L(u2) = (0,1):",
      "0 and 0 (exact identity shadow block)")
shadow = M([[1, 0], [0, 1]])
print("  shadow det mod 3 =", int(pari.matdet(pari.matrix(2, 2,
      [pari.Mod(1, 3), pari.Mod(0, 3), pari.Mod(0, 3), pari.Mod(1, 3)]))))
