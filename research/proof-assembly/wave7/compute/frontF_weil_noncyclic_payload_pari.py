#!/usr/bin/env python3
"""
LANE 7-g FRONT F — Method 2 (PARI/GP 2.17.2 via cypari2).
Target 1 witness, re-verified entirely in PARI arithmetic:
  F-1  charpoly / blocks / orbit-frame law at sample seeds,
  F-2  the witness seed e = (0,1,0): orbit det 0, rank 2, shadow I_2,
       det 1 = 1 mod 3, l1 gaps 0, two-channel inversion d = 1,
       forced-wave prefix ranks 1,2,2,
  F-3  classification census (|a|,|b|,|c| <= 2), class counts,
  F-4  mod-3 census 12/18/24,
  F-5  unit-shadow certificates (+-1, 0); d = (b-7c)^2+576c^2 identity.
Every load-bearing number of frontF_weil_noncyclic_payload.py must match.
"""
from cypari2 import Pari
from itertools import product
pari = Pari()

def M3(rows):
    return pari.matrix(3, 3, [e for r in rows for e in r])

def col(v):
    return pari.matrix(3, 1, v)

T = M3([[25, 0, 0], [0, 0, -625], [0, 1, -14]])

print("F-1 (PARI):")
cp = pari.charpoly(T, 'x')
print("  charpoly:", cp, " == (x-25)(x^2+14x+625):",
      int(pari("(x-25)*(x^2+14*x+625) == %s" % cp)) == 1)
print("  det:", int(pari.matdet(T)), " disc:", pari("poldisc(%s)" % cp))
print("  block C = [[0,-625],[1,-14]] charpoly:",
      pari.charpoly(pari.matrix(2, 2, [0, -625, 1, -14]), 'x'),
      " poldisc:", pari("poldisc(x^2+14*x+625)"))
ok = True
for (aa, bb, cc) in [(1, 1, 0), (1, 0, 1), (2, -1, 3), (-3, 1, -2), (0, 1, 0)]:
    s = col([aa, bb, cc])
    dfr = int(pari.matdet(pari.matconcat([s, T * s, T * (T * s)])))
    rhs = 1600 * aa * (bb * bb - 14 * bb * cc + 625 * cc * cc)
    if dfr != rhs:
        ok = False
        print("  MISMATCH", (aa, bb, cc), dfr, rhs)
print("  orbit-frame law det==1600*a*(b^2-14bc+625c^2) at 5 seeds:", ok)

print()
print("F-2 (PARI): the witness seed e = (0,1,0).")
e3 = col([0, 1, 0])
c0, c1, c2 = e3, T * e3, T * (T * e3)
print("  orbit cols:", [int(c0[i, 0]) for i in range(3)], [int(c1[i, 0]) for i in range(3)],
      [int(c2[i, 0]) for i in range(3)])
Fr = pari.matconcat([c0, c1, c2])
print("  frame det:", int(pari.matdet(Fr)), " rank:", int(pari.matrank(Fr)),
      " (non-cyclic:", int(pari.matrank(Fr)) < 3, ")")
print("  T*e == col1:", [int((T * e3)[i, 0]) for i in range(3)] == [int(c1[i, 0]) for i in range(3)],
      " T*Te == col2:", [int((T * c1)[i, 0]) for i in range(3)] == [int(c2[i, 0]) for i in range(3)])
# shadow block = rows 2,3 of [col0 col1]
SB = pari.matrix(2, 2, [int(c0[1, 0]), int(c1[1, 0]), int(c0[2, 0]), int(c1[2, 0])])
sb_l = [[int(SB[i, j]) for j in range(2)] for i in range(2)]
print("  shadow block:", sb_l, " == I_2:", sb_l == [[1, 0], [0, 1]])
dSB = int(pari.matdet(SB))
print("  shadow det:", dSB, " mod 3:", dSB % 3, " (!= 0:", dSB % 3 != 0, ")")
print("  l1 gaps at center basis: e:", abs(1 - int(c0[1, 0])) + abs(0 - int(c0[2, 0])),
      " Te:", abs(0 - int(c1[1, 0])) + abs(1 - int(c1[2, 0])))
xx = col([0, 1, 0])
lhs_e = (1 - 14 * 0) * xx - 0 * (T * xx)
lhs_te = 1 * (T * xx) + 625 * 0 * xx
print("  inversion: (b-14c)x - c*Tx == d*e:", [int(lhs_e[i, 0]) for i in range(3)] == [0, 1, 0],
      " b*Tx + 625c*x == d*Te:", [int(lhs_te[i, 0]) for i in range(3)] == [0, 0, 1])
# forced-wave prefixes
w = [pari.matrix(3, 1, [0, 0, 0]), e3]
for _ in range(2):
    w.append(T * w[-1] + w[-2] + e3)
rk = [int(pari.matrank(pari.matconcat(w[1:k + 1]))) for k in (1, 2, 3)]
print("  forced-wave prefix ranks:", rk, " w_3 =", [int(w[3][i, 0]) for i in range(3)])

print()
print("F-3 (PARI): classification census |a|,|b|,|c| <= 2.")
cnt = {}
bad = 0
for (aa, bb, cc) in product(range(-2, 3), repeat=3):
    if (aa, bb, cc) == (0, 0, 0):
        cnt[("zero",)] = cnt.get(("zero",), 0) + 1
        continue
    s = col([aa, bb, cc])
    Frs = pari.matconcat([s, T * s, T * (T * s)])
    rkf = int(pari.matrank(Frs))
    dd = bb * bb - 14 * bb * cc + 625 * cc * cc
    srk = 2 if dd != 0 else 0
    key = (rkf, srk)
    cnt[key] = cnt.get(key, 0) + 1
    exp_rank = 3 if (aa != 0 and (bb, cc) != (0, 0)) else \
              (2 if (aa == 0 and (bb, cc) != (0, 0)) else 1)
    exp_srk = 2 if (bb, cc) != (0, 0) else 0
    if (rkf, srk) != (exp_rank, exp_srk):
        bad += 1
        print("  MISMATCH", (aa, bb, cc), rkf, srk)
print("  census classes:", cnt, " classification law:", bad == 0)

print()
print("F-4 (PARI): mod-3 census.")
cyc3 = unit3 = payload3 = 0
for (aa, bb, cc) in product(range(3), repeat=3):
    if int(pari.Mod(1600 * aa * (bb * bb - 14 * bb * cc + 625 * cc * cc), 3)) != 0:
        cyc3 += 1
    if int(pari.Mod(bb * bb - 14 * bb * cc + 625 * cc * cc, 3)) != 0:
        unit3 += 1
    if (bb, cc) != (0, 0):
        payload3 += 1
print("  cyclic:", cyc3, "/27  shadow-unit:", unit3, "/27  payload:", payload3, "/27")

print()
print("F-5 (PARI): unit-shadow certificates; square identity.")
units = []
for (bb, cc) in product(range(-3, 4), repeat=2):
    if (bb, cc) == (0, 0):
        continue
    dd = bb * bb - 14 * bb * cc + 625 * cc * cc
    if abs(dd) == 1:
        units.append((bb, cc, dd))
print("  |d| = 1 certificates in |b|,|c| <= 3:", units)
ok5 = all(
    bb * bb - 14 * bb * cc + 625 * cc * cc ==
    (bb - 7 * cc) ** 2 + 576 * cc * cc
    for (bb, cc) in product(range(-4, 5), repeat=2))
print("  d == (b-7c)^2 + 576c^2 on |b|,|c| <= 4 (81 pairs):", ok5)
