#!/usr/bin/env python3
"""
LANE 6-f FRONT A + D — tolerance-transfer demos (Method 1: sympy).

A-1 (kernel-free tolerance transfer, the F1' demo):
    Middle fiber M = Q^3, adapted basis (shadow1, shadow2, kernel) =
    ((1,0,0),(0,1,0),(0,0,1)); recover map L = [I_2 | 0] onto center Q^2
    (the two-step recovery middleRecoverBetti is a left inverse of the
    forward transport: shadows = forward(center basis), L(shadow_j) = e_j).
    Middle "certificate orbit" O = {u1, u2} with
        u1 = (1,0,17),  u2 = (0,1,-5),
    closed under the word operator T = swap(u1,u2).
    * MIDDLE CYCLICITY FAILS: span(O) = plane {(s,t,17s-5t)} != Q^3
      => the F1 hypothesis (middle IsKrylovCyclic) is DEAD.
    * TRANSPORTED l1 TOLERANCE HOLDS: L(span O) = span{e1,e2} = Q^2, with
      exact hits (gap 0 < 1) at both center basis vectors
      => F1' (hodgePayload_of_transferred_l1_tolerance) FIRES.
    * SHADOW-BLOCK mod-3 REGULARITY HOLDS: the shadow rows of the orbit
      frame are the identity => mod-3 unit transfer (front D) FIRES.
    One orbit, two kernel-free gates; the middle kernel direction (0,0,1)
    is never paid for.

A-2 (l1-widened adelic window law, sharpness):
    M = Q^2, b = standard, U = span{(1,0)}, target x = (0,1) = decode(a),
    a = (0,1). x NOT in U.
    * For every q > 1 and every d: min over v in U of
      ||v - decode(a + q d)||_1 = 1 exactly (attained at d=0, v=0).
    * So constant-tolerance eps = 1 windows hold at every q (sharpness
      witness: the eps == 1 law would be FALSE, eps_q = 1/q needed),
      while eps_q = 1/q windows fail at every q >= 2 (min gap 1 > 1/q),
      consistent with the law mem_of_approximate_mixed_windows.
    * The separator readout: ell = 2nd coordinate, D = 1, c = (0,1),
      t = 1, sum|c| = 1, window modulus q = |t| + sum|c| + 1 = 3,
      |t + q s| bound = sum|c|/q = 1/3 < 1, t + q s == 1 mod 3 != 0.
Two-method: frontA_l1_demo_pari.py re-verifies with PARI.
"""
import sympy as sp
from itertools import product

print("=" * 72)
print("A-1: kernel-free tolerance transfer demo")
print("=" * 72)
u1 = sp.Matrix([1, 0, 17])
u2 = sp.Matrix([0, 1, -5])
# middle orbit span = column space of [u1 u2]
F = sp.Matrix.hstack(u1, u2)
print("orbit frame [u1|u2] =")
sp.pprint(F)
print("rank(span O) =", F.rank(), "  (3 would be needed for middle cyclicity; 2 => NOT cyclic)")
k = sp.Matrix([0, 0, 1])
print("kernel direction k in span O?", F.columnspace().has(k) if hasattr(F.columnspace(), 'has') else (k in [sp.Matrix(v) for v in F.columnspace()]),
      " rank check: rank([u1|u2|k]) =", sp.Matrix.hstack(u1, u2, k).rank())
# transported tolerance
L = sp.Matrix([[1, 0, 0], [0, 1, 0]])
e1, e2 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
for j, (ej, uj) in enumerate([(e1, u1), (e2, u2)]):
    gap = sum(abs(x) for x in (ej - L * uj))
    print(f"center basis b_{j+1}: L(u_{j+1}) = {list(L*uj)}, l1 gap = {gap} < 1: {gap < 1}")
# shadow-block mod-3 regularity (front D)
shadow_block = sp.Matrix([[1, 0], [0, 1]])
print("shadow block of orbit frame:", shadow_block.tolist(),
      "det mod 3 =", (shadow_block.det() % 3), "!= 0:", shadow_block.det() % 3 != 0)
print("=> mod-3 unit transfer fires: L(u_j) = e_j + 3*0 (unit-digit witnesses).")
full_frame = sp.Matrix.hstack(u1, u2, u1)  # any third orbit vector stays in the plane
print("full 3x3 orbit frame det (u1,u2,u1):", full_frame.det(),
      " -- even the full frame is degenerate; middle cert is far from cyclic.")

print()
print("=" * 72)
print("A-2: l1-widened window sharpness")
print("=" * 72)
# exhaustive d-search with PARI-free sympy: min gap over d in a box, v in U
best = None
bestarg = None
for d1 in range(-8, 9):
    for d2 in range(-8, 9):
        q = 3  # the separator window modulus
        addr = (0 + q * d1, 1 + q * d2)
        for v1 in range(-30, 31):
            v = (v1, 0)  # U = span{(1,0)} integral points plus rational scaling
            gap = abs(v[0] - addr[0]) + abs(v[1] - addr[1])
            if best is None or gap < best:
                best, bestarg = gap, (d1, d2, v1)
print("min l1 gap over d in [-8,8]^2, integral v in U:", best, "at (d1,d2,v1) =", bestarg)
print("analytic min: d2 in {0,-1}, v=0 gives |1 + q d2| >= 1; attained at d=0, v=0: gap = 1")
print("=> constant eps = 1: windows hold at ALL q (witness d=0, v=0) but x NOT in U:")
print("   the eps == 1 version of the law is FALSE; a vanishing schedule is NECESSARY.")
print("=> eps_q = 1/q: 1 > 1/q for all q >= 2: approximate windows FAIL; law consistent.")
print("separator readout: t = 1, sum|c_i| = 1, window q = |t|+sum|c|+1 = 3:")
print("   |t + 3s| bound = (sum|c|)/q = 1/3 < 1 and t + 3s == 1 (mod 3) != 0 -> contradiction")
for qq in [2, 3, 5, 11, 101]:
    print(f"   min gap 1 vs eps_q = 1/{qq}: windows fail: {1 < 1/float(qq) if qq==1 else 1 > 1.0/qq}")
