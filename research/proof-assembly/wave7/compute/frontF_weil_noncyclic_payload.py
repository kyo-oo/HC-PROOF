#!/usr/bin/env python3
"""
LANE 7-g FRONT F — TARGET 1: the FIRST genuinely non-cyclic middle
certificate that still delivers the FULL CENTER PAYLOAD, on the campaign's
actual middle-world fixture: the Weil fixture (frozen fold).

Fixture (target-contract.md:44-48, ordered basis (ambient b, exceptional e,
Te)):  T = [[25,0,0],[0,0,-625],[0,1,-14]],
  char poly (x-25)(x^2+14x+625), orbit-frame det 1600*a*(b^2-14bc+625c^2),
  center = the exceptional block span{e, Te} (two-channel world),
  kernel of L = the ambient b-line, L = projection to (e,Te)-coordinates,
  two-step recovery / mixed-seed inversion (target-contract.md:57-62):
      d = b^2-14bc+625c^2,  d*e = (b-14c)x - c*Tx,  d*Te = b*Tx + 625c*x.

F-1  Block structure + the orbit-frame law (B8 control, Tier-0).
F-2  THE WITNESS: seed e = (0,1,0). Orbit {e, Te, T^2 e} spans the
     exceptional block (rank 2 < 3 = middle rank: NON-CYCLIC) yet the
     center payload closes: shadow block = I_2 (det 1 = 1 mod 3 != 0, the
     campaign-predicted identity shadow), center basis hit EXACTLY
     (l1 gaps 0 < 1 at both e and Te: F1' fires,
     hodgePayload_of_transferred_l1_tolerance, GSTToleranceTransferL1.lean:269),
     two-channel inversion integral with d = 1. Forced-wave prefix ranks
     1,2,2: the strictPermanent gate (GSTPermanentGeometryReserve.lean:1079)
     honestly FAILS on the middle while F1' PASSES: the two gates split.
F-3  Integral classification census (box |a|,|b|,|c| <= 2): rank 3 <=> a != 0
     and (b,c) != 0; rank 2 <=> block seeds; rank 1 <=> ambient seeds
     (payload DEAD); non-cyclic AND payload-delivering <=> block seeds.
F-4  Mod-3 census: shadow-unit classes 18/27, payload classes 24/27,
     cyclic classes 12/27 (frontE E-5 match); witness e in
     payload INTERSECT shadow-unit MINUS cyclic. Minimality: only +-e have
     unit shadow determinant d = +-1 among block certificates.
F-5  General block-seed shadow frames: shadow block [[b,-625c],[c,b-14c]],
     det = d = the inversion denominator; d = (b-7c)^2 + 576c^2 (the
     contract's own identity), so d = 1 only at (+-1, 0): +-e are the
     UNIQUE unit-shadow certificates.

Two-method: frontF_weil_noncyclic_payload_pari.py re-verifies every
load-bearing number with PARI/GP 2.17.2 (cypari2).
"""
import sympy as sp
from itertools import product

x, a, b, c = sp.symbols('x a b c')

print("=" * 76)
print("F-1: the Weil fixture: blocks, orbit-frame law (Tier-0)")
print("=" * 76)
T = sp.Matrix([[25, 0, 0], [0, 0, -625], [0, 1, -14]])
cp = sp.expand(T.charpoly(x).as_expr())
print("T =", T.tolist())
print("charpoly:", cp, " == (x-25)(x^2+14x+625):",
      sp.expand(cp - (x - 25) * (x**2 + 14 * x + 625)) == 0)
# the two invariant blocks: ambient line [25], exceptional block [[0,-625],[1,-14]]
bamb = sp.Matrix([1, 0, 0])
print("ambient block: T*b =", (T * bamb).T.tolist(), "= 25*b:", T * bamb == 25 * bamb)
C = sp.Matrix([[0, -625], [1, -14]])
print("exceptional block C =", C.tolist(),
      " charpoly:", sp.expand(C.charpoly(x).as_expr()),
      " irreducible over Q (no rational root):",
      sp.factor(sp.expand(C.charpoly(x).as_expr())) == sp.expand(C.charpoly(x).as_expr()))
s = sp.Matrix([a, b, c])
Dlaw = sp.Matrix.hstack(s, T * s, T * T * s).det()
print("det[s,Ts,T^2s] =", sp.factor(sp.expand(Dlaw)))
print("== 1600*a*(b^2-14bc+625c^2):",
      sp.simplify(sp.expand(Dlaw - 1600 * a * (b**2 - 14 * b * c + 625 * c**2))) == 0)
print("  (matches target-contract.md:48 exactly)")
d_expr = b**2 - 14 * b * c + 625 * c**2
print("d = b^2-14bc+625c^2 = (b-7c)^2 + 576c^2 :",
      sp.expand(d_expr - ((b - 7 * c)**2 + 576 * c**2)) == 0)
print("middle rank (fiber dim) = 3; center rank = 2 (block); ker L = ambient line")

print()
print("=" * 76)
print("F-2: THE WITNESS — seed e = (0,1,0), the first non-cyclic")
print("     middle certificate delivering the full center payload")
print("=" * 76)
e3 = sp.Matrix([0, 1, 0])   # seed = the exceptional basis vector e
cols = [e3, T * e3, T * T * e3]
print("orbit columns [s | Ts | T^2s] =")
for j in range(3):
    print("   col_%d = %s" % (j, [int(v) for v in cols[j]]))
F = sp.Matrix.hstack(*cols)
print("orbit frame det (full 3x3) =", F.det(), " rank =", F.rank(),
      " (middle rank 3 => NON-CYCLIC:", F.rank() < 3, ")")
print("orbit closed under T: T*e = col_1:", T * e3 == cols[1],
      " T*Te = col_2:", T * cols[1] == cols[2])
print("orbit span = exceptional block: rank[e | Te] =",
      sp.Matrix.hstack(cols[0], cols[1]).rank(), "(= 2: full block)")
# shadow map L: Q^3 -> center Q^2, projection to (e,Te)-coordinates
L = sp.Matrix([[0, 1, 0], [0, 0, 1]])   # (Lx)_1 = x_e, (Lx)_2 = x_Te
shadow_frame = L * F   # 2x3: columns = L of each orbit column
print("shadow frame L(orbit) (2 x 3, rows e-coord / Te-coord):")
sp.pprint(shadow_frame)
SB = sp.Matrix([[shadow_frame[0, 0], shadow_frame[0, 1]],
               [shadow_frame[1, 0], shadow_frame[1, 1]]])
print("shadow block (first two orbit columns) = I_2:",
      SB == sp.eye(2), " det =", SB.det(),
      " det mod 3 =", SB.det() % 3, "(!= 0:", SB.det() % 3 != 0, ")")
print("=> the campaign-predicted IDENTITY shadow block: det = 1 = 1 (mod 3),")
print("   while the middle certificate is non-cyclic:",
      SB == sp.eye(2) and SB.det() % 3 == 1 and F.rank() < 3)
# center payload: l1 tolerance law at the center basis (e, Te)
ce = sp.Matrix([1, 0])   # center coordinate of e
cte = sp.Matrix([0, 1])  # center coordinate of Te
gap_e = sum(abs(v) for v in (ce - L * cols[0]))
gap_te = sum(abs(v) for v in (cte - L * cols[1]))
print("center basis e: packet u_1 = orbit vector e, l1 gap =", gap_e, "< 1:",
      gap_e < 1)
print("center basis Te: packet u_2 = orbit vector Te, l1 gap =", gap_te,
      "< 1:", gap_te < 1)
print("=> F1' (hodgePayload_of_transferred_l1_tolerance) FIRES with gap-0")
print("   packets: the FULL CENTER PAYLOAD closes. (Law-12 format: the")
print("   l1 slack is a certificate FORMAT, gaps are exactly 0 here.)")
# two-channel inversion at the witness (contract's formulas, (b,c) = (1,0))
bb, cc = 1, 0
xx = sp.Matrix([0, bb, cc])          # block seed x = b*e + c*Te as a 3-vector
dd = sp.simplify(bb**2 - 14 * bb * cc + 625 * cc**2)
lhs_e = sp.expand((bb - 14 * cc) * xx - cc * (T * xx))
lhs_te = sp.expand(bb * (T * xx) + 625 * cc * xx)
print("two-step recovery at the witness: (b,c)=(1,0), d =", dd)
print("   d*e = (b-14c)x - c*Tx:", lhs_e == dd * sp.Matrix([0, 1, 0]),
      " d*Te = b*Tx + 625c*x:", lhs_te == dd * sp.Matrix([0, 0, 1]))
print("   integral (d=1): e = x, Te = Tx: the recovery has NO denominators.")
# forced-wave prefixes (gst-persistent-d-fold.md:481-482, :609; Lean :770/:1079)
def forced_wave_cols(Tm, z, N):
    w = [sp.zeros(3, 1), z]
    for _ in range(N):
        w.append(Tm * w[-1] + w[-2] + z)
    return w
w = forced_wave_cols(T, e3, 2)
ranks = [sp.Matrix.hstack(*[w[i] for i in range(1, k + 1)]).rank()
         for k in (1, 2, 3)]
print("forced-wave prefix ranks w_1, (w_1,w_2), (w_1,w_2,w_3):", ranks)
print("w_1 =", [int(v) for v in w[1]], " w_2 =", [int(v) for v in w[2]],
      " w_3 =", [int(v) for v in w[3]])
print("=> prefix ranks stall at 2: wavePrefixSpan(forcedWave, 4) != top:")
print("   IsKrylovCyclic = FALSE (strictPermanent_finrank_iff),")
print("   while F1' PASSES. The middle-cyclicity and payload gates SPLIT.")

print()
print("=" * 76)
print("F-3: integral classification census (|a|,|b|,|c| <= 2, 125 seeds)")
print("=" * 76)
def classify(av, bv, cv):
    sv = sp.Matrix([av, bv, cv])
    if sv == sp.zeros(3, 1):
        return "zero", 0, 0
    Fr = sp.Matrix.hstack(sv, T * sv, T * T * sv)
    rk = Fr.rank()
    shadow = sp.Matrix.hstack(Fr[1:3, 0], Fr[1:3, 1])  # rows e,Te of cols s,Ts
    srk = shadow.rank()
    return rk, srk, sp.expand((bv**2 - 14 * bv * cv + 625 * cv**2))
cnt = {}
bad = 0
for (av, bv, cv) in product(range(-2, 3), repeat=3):
    rk, srk, dd = classify(av, bv, cv)
    exp_payload = (bv, cv) != (0, 0)
    if isinstance(rk, str):
        cnt[("zero",)] = cnt.get(("zero",), 0) + 1
        continue
    exp_rank = 3 if (av != 0 and (bv, cv) != (0, 0)) else (2 if (av == 0 and (bv, cv) != (0, 0)) else 1)
    exp_shadow = 2 if exp_payload else 0
    if rk != exp_rank or srk != exp_shadow or (dd == 0) != ((bv, cv) == (0, 0)):
        bad += 1
        print("  MISMATCH", (av, bv, cv), rk, srk, dd)
    key = (rk, srk)
    cnt[key] = cnt.get(key, 0) + 1
print("census classes (orbit rank, shadow rank) -> count:", cnt)
print("predicted: (3,2) [a!=0,(b,c)!=0] =", 4 * 24,
      " (2,2) [block seeds a=0,(b,c)!=0] =", 24,
      " (1,0) [ambient seeds (b,c)=0,a!=0] =", 4,
      " zero =", 1)
print("classification law holds on all 125 seeds:", bad == 0)
print("=> payload-delivering (shadow rank 2) <=> (b,c) != (0,0):",
      "ranks (3,2)+(2,2) =", cnt.get((3, 2), 0) + cnt.get((2, 2), 0))
print("=> NON-CYCLIC payload-delivering <=> rank (2,2) <=> block seeds:",
      cnt.get((2, 2), 0) == 24)
print("=> rank-1 ambient certificates have shadow rank 0: payload DEAD =>")
print("   the minimal payload-delivering non-cyclic rank is 2 (block seeds).")

print()
print("=" * 76)
print("F-4: mod-3 census — three nested certificate populations")
print("=" * 76)
cyc3 = payload3 = unit3 = 0
for (a3_, b3_, c3_) in product(range(3), repeat=3):
    if (1600 * a3_ * (b3_**2 - 14 * b3_ * c3_ + 625 * c3_**2)) % 3 != 0:
        cyc3 += 1
    if (b3_, c3_) != (0, 0):
        payload3 += 1
    if (b3_**2 - 14 * b3_ * c3_ + 625 * c3_**2) % 3 != 0:
        unit3 += 1
print("mod-3 cyclic classes (det[orbit] != 0 mod 3):", cyc3, "/27  (B8: 12)")
print("mod-3 shadow-unit classes (d != 0 mod 3):    ", unit3, "/27")
print("mod-3 payload classes ((b,c) != (0,0)):      ", payload3, "/27")
print("witness e = (0,1,0): cyclic?", (1600 * 0 * 1) % 3 != 0,
      " shadow-unit?", 1 % 3 != 0, " payload?", True)
print("=> the F1' payload population DOUBLES the mod-3 cyclic population")
print("   (24 vs 12); the shadow-unit transfer sits between (18).")
print("=> the witness is in payload & shadow-unit but NOT cyclic: the FIRST")
print("   genuinely non-cyclic certificate with full payload on this fixture.")

print()
print("=" * 76)
print("F-5: block-seed shadow frames; the unit-d certificates are +-e")
print("=" * 76)
u = sp.Matrix([b, c])  # block seed coordinates
Cu = sp.Matrix([-625 * c, b - 14 * c])
SBg = sp.Matrix([[b, -625 * c], [c, b - 14 * c]])
print("general block seed x = b*e + c*Te; orbit shadow block [x_s | (Tx)_s]:")
print("   ", SBg.tolist(), " det =", sp.factor(SBg.det()),
      " = d (the inversion denominator):", sp.simplify(SBg.det() - d_expr) == 0)
units = []
for (bv, cv) in product(range(-3, 4), repeat=2):
    if (bv, cv) == (0, 0):
        continue
    dv = bv**2 - 14 * bv * cv + 625 * cv**2
    if abs(dv) == 1:
        units.append((bv, cv, dv))
print("block certificates with |d| = 1 in |b|,|c| <= 3:", units)
print("=> d = (b-7c)^2 + 576c^2 = 1 forces c = 0, b = +-1: the UNIQUE")
print("   unit-shadow certificates are e = (1,0) and -e. e is THE minimal")
print("   witness (entries {0,1}, orbit {e, Te}, shadow I_2, d = 1).")
