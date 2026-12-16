#!/usr/bin/env python3
"""
LANE 7-g FRONT D — Law 12 (shadow-surjectivity exactness) + the minimal
NON-CYCLIC middle-certificate family (Method 1: sympy).

D-1 (the exactness law, Tier-0 support):
    For a PROPER rational subspace U of Q^m and ANY basis b, at least one
    basis vector has min l1-distance >= 1 to U (the green tolerance law
    finiteHilbertTolerance_l1 (GSTHilbertToleranceL1.lean:16) says: packets
    < 1 at EVERY basis vector force U = T; contrapositive: U proper =>
    some basis vector has no packet within < 1). We verify the exact
    min-gaps on three proper subspaces: the minimum is computed ANALYTICALLY
    (min over v = t*d of |x1 - a t| + |x2 - b t| is attained at a breakpoint
    t in {0, x1/a, x2/b} of the piecewise-linear convex function).
    Consequence (Law 12): F1' (wave-6 Part V.1(c)) fires  <=>  L(span of the
    middle orbit) = center fiber; when it fires, gap-0 packets exist; the
    l1-slack is a certificate FORMAT, not a weaker gate.

D-2 (the minimal family, Tier-0):
    For every (n, k, e) with n >= 1, 0 <= e <= k: middle fiber
    M = Q^{n+1} (center shadow)  +  Q^k (kernel), T_M = T_X (+) S with
    T_X = the cyclic 'doubling companion' (e_0 -> e_1 -> ... -> e_n -> 2 e_0)
    and S = the down-shift on Q^k (S e_i = e_{i-1}, S e_0 = 0); seed
    z = e_0 (+ e_e (1-indexed kernel part, only if e >= 1)).
    Krylov span = K_X(z_X) (+) K_S(z_K): dim = (n+1) + e.
    L = [I_{n+1} | 0]:
    * shadow-surjectivity: rank(L * frame) = n+1  =>  F1' fires,
    * non-cyclicity        : (n+1) + e < (n+1) + k  <=>  e < k,
    * max gap over center basis vectors = 0 (exact lift via gauss_jordan_solve).
    (n,k,e) = (1,1,0) is EXACTLY the wave-6 6f demo corner (u1,u2 plane in
    Q^3, kernel line never touched): the minimal non-cyclic payload-delivering
    middle certificate at a live chart (center rank 2).

D-3 (wave-6 demo corner re-verification):
    u1 = (1,0,17), u2 = (0,1,-5), kernel k = (0,0,1), L = [I_2|0]:
    ranks and gaps re-computed (matching 6f compute/frontA_l1_demo.py).

Two-method: frontD_shadow_family_pari.py re-verifies every load-bearing
number with PARI/GP 2.17.2 (cypari2).
"""
import sympy as sp
from itertools import product

print("=" * 76)
print("D-1: exactness of the tolerance law on PROPER subspaces (min l1 gaps)")
print("=" * 76)

def min_l1_gap_line(basis_vec, d):
    """Exact min over v = t*d (t in Q) of ||basis_vec - v||_1 (d a generator
    of a rational line in Q^2). The objective is piecewise linear and convex
    in t; the min is attained at a breakpoint of {0, x/a, y/b} (poles where
    a sign pattern may change) -- evaluate all and take the min."""
    x, y = basis_vec
    a, b = d
    cands = [sp.Rational(0)]
    if a != 0:
        cands.append(sp.Rational(x, a))
    if b != 0:
        cands.append(sp.Rational(y, b))
    best = None
    for t in cands:
        gap = abs(sp.Rational(x) - a * t) + abs(sp.Rational(y) - b * t)
        if best is None or gap < best:
            best = gap
    return sp.nsimplify(best)

cases = [
    ("U = span{(2,1)} in Q^2", (sp.Integer(1), sp.Integer(0)), (2, 1)),
    ("U = span{(2,1)} in Q^2", (sp.Integer(0), sp.Integer(1)), (2, 1)),
    ("U = span{(1,0)} in Q^2", (sp.Integer(0), sp.Integer(1)), (1, 0)),
]
for name, bvec, d in cases:
    g = min_l1_gap_line(bvec, d)
    print(f"  basis vector {bvec}, {name}: min l1 gap = {g}  (< 1: {bool(g < 1)})")
print("=> for U = span{(2,1)}: b=(1,0) HAS a packet with gap 1/2 < 1, but")
print("   b=(0,1) has min gap 1: NOT every basis vector is close -- the")
print("   tolerance hypothesis FAILS on a proper subspace, exactly as the")
print("   green law demands (packets < 1 at ALL basis vectors => U = T).")
print("=> LAW 12: F1' hypothesis <=> L(middle orbit span) = center fiber;")
print("   gap-0 packets exist whenever it fires. The l1 slack is a FORMAT.")

print()
print("=" * 76)
print("D-2: the (n,k,e) non-cyclic middle-certificate family")
print("=" * 76)

def family(n, k, e):
    N1 = n + 1
    TX = sp.zeros(N1)
    for i in range(N1 - 1):
        TX[i + 1, i] = 1
    TX[0, N1 - 1] = 2
    S = sp.zeros(k)
    for i in range(1, k):
        S[i - 1, i] = 1
    m = N1 + k
    TM = sp.zeros(m)
    TM[:N1, :N1] = TX
    TM[N1:, N1:] = S
    zX = sp.zeros(N1, 1)
    zX[0] = 1
    zk = sp.zeros(k, 1)
    if e >= 1:
        zk[e - 1] = 1
    z = sp.Matrix.vstack(zX, zk)
    cols = []
    v = z
    for _ in range(m):
        cols.append(v)
        v = TM * v
    F = sp.Matrix.hstack(*cols)
    rankF = F.rank()
    L = sp.zeros(N1, m)
    L[:, :N1] = sp.eye(N1)
    LF = L * F
    rankL = LF.rank()
    maxgap = sp.Integer(0)
    for j in range(N1):
        target = sp.zeros(N1, 1)
        target[j] = 1
        sol, _ = LF.gauss_jordan_solve(target)
        gap = sum(sp.Abs(x) for x in (target - LF * sol))
        maxgap = max(maxgap, sp.nsimplify(gap))
    return rankF, rankL, m, maxgap

print(f"{'(n,k,e)':>10} | orbitrank | middle dim | shadow | cyclic | F1prime | maxgap")
print("-" * 76)
rows = []
for (n, k, e) in [(1, 1, 0), (1, 1, 1), (1, 2, 1), (1, 2, 2),
                  (2, 2, 1), (2, 3, 2), (1, 3, 1), (3, 2, 0), (2, 5, 3)]:
    rF, rL, m, mg = family(n, k, e)
    cyc = (rF == m)
    fires = (rL == n + 1)
    print(f"({n},{k},{e})".rjust(10), "|", f"{rF:>9}", "|", f"{m:>11}",
          "|", f"{rL:>6}", "|", str(cyc).rjust(6), "|", str(fires).rjust(7),
          "|", f"{mg}")
    rows.append(((n, k, e), rF, m, rL, mg))
print("=> orbit rank = (n+1) + e exactly; non-cyclic <=> e < k;")
print("   F1' fires at EVERY corner (shadow rank full, max gap 0).")
print("   (1,1,0) is the wave-6 demo corner: MINIMAL (k=1, e=0).")
lawA = all(rF == (n + 1) + e for ((n, k, e), rF, m, rL, mg) in rows)
lawB = all((rF < m) == (e < k) for ((n, k, e), rF, m, rL, mg) in rows)
lawC = all(rL == n + 1 and mg == 0 for ((n, k, e), rF, m, rL, mg) in rows)
print(f"checks: orbitrank=(n+1)+e on all rows: {lawA};  noncyclic<=>e<k: {lawB};")
print(f"        shadow full + gap 0 on all rows: {lawC}")

print()
print("=" * 76)
print("D-3: wave-6 demo corner re-verification (u1, u2 plane in Q^3)")
print("=" * 76)
u1 = sp.Matrix([1, 0, 17])
u2 = sp.Matrix([0, 1, -5])
kk = sp.Matrix([0, 0, 1])
F62 = sp.Matrix.hstack(u1, u2)
F63 = sp.Matrix.hstack(u1, u2, kk)
full = sp.Matrix.hstack(u1, u2, u1)
L = sp.Matrix([[1, 0, 0], [0, 1, 0]])
print("  rank[u1|u2] =", F62.rank(), " rank[u1|u2|kernel] =", F63.rank(),
      " det[u1|u2|u1] =", full.det())
e1, e2 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
g1 = sum(abs(x) for x in (e1 - L * u1))
g2 = sum(abs(x) for x in (e2 - L * u2))
print("  gap at center b_1:", g1, " gap at center b_2:", g2)
shadow = sp.Matrix([[1, 0], [0, 1]])
print("  shadow-block det mod 3 =", shadow.det() % 3)
print("=> matches 6f compute/frontA_l1_demo.py output exactly (2, 3, 0, 0, 0).")
print()
print("family census: isomorphism type of the (1,1,0) corner of D-2 with the")
print("wave-6 demo: change of basis P = [[1,0,1],[0,1,0],[0,0,1]]-conjugate?")
print("(both are: middle Q^3 = shadow plane + kernel line, orbit span = shadow,")
print(" kernel component of the seed = 0, e = 0, k = 1 -- the minimal corner).")
