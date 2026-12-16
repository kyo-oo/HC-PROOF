#!/usr/bin/env python3
"""
LANE 6-f FRONT B — Method 2: PARI/GP 2.17.2 via cypari2.
Re-verifies every load-bearing number of frontB_cm_mod3.py with PARI's
own arithmetic (matdet over ZMod via Mod-wrapped matrices, poldisc,
factor, polisirreducible, polroots). Row-major flat-entry matrices.
"""
from cypari2 import Pari
import random

pari = Pari()

def matvec(T, v):
    return [sum((T[i][j] * v[j] for j in range(3)), type(v[0]) is int and 0 or v[0] * 0)
            for i in range(3)]

def kdet_flat(cols, q=None):
    flat = []
    for i in range(3):
        for j in range(3):
            e = cols[j][i]
            flat.append(pari.Mod(e, q) if q is not None else e)
    M = pari.matrix(3, 3, flat)
    return pari.matdet(M)

def framedet_mod(T, s, q):
    def mul(A, v):
        return [sum((pari.Mod(A[i][j], q) * pari.Mod(v[j], q) for j in range(3)),
                    pari.Mod(0, q)) for i in range(3)]
    sm = [pari.Mod(x, q) for x in s]
    c1, c2, c3 = sm, mul(T, sm), mul(T, mul(T, sm))
    return kdet_flat([c1, c2, c3])

def framedet_int(T, s):
    def mul(A, v):
        return [sum(A[i][j] * v[j] for j in range(3)) for i in range(3)]
    c1, c2, c3 = s, mul(T, s), mul(T, mul(T, s))
    return kdet_flat([c1, c2, c3])

Tf = [[25, 0, 0], [0, 0, -625], [0, 1, -14]]
def Tm(mm): return [[1, 0, 3 * mm], [3, 1, 0], [0, 3, 1]]

print("R1a frozen frame det (3,-5,7):", framedet_int(Tf, [3, -5, 7]),
      " check:", 1600 * 3 * (25 - 14 * (-5) * 7 + 625 * 49))

for q in [2, 3, 5, 7, 11, 13]:
    good = 0
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if framedet_mod(Tf, [a, b, c], q) != 0:
                    good += 1
    print(f"R1b frozen regular seeds mod {q}: {good}/{q**3}")

for mm in [2, 3, 4, 5, 6, 7, 9, 10, 12]:
    cp = pari(f"x^3 - 3*x^2 + 3*x - {1 + 27*mm}")
    d = pari.poldisc(cp)
    print(f"R2a m={mm} irreducible={pari.polisirreducible(cp)} "
          f"disc={d} discfact={pari.factor(d)}")

for mm in [2, 5]:
    cnt = 0
    for a in range(3):
        for b in range(3):
            for c in range(3):
                if framedet_mod(Tm(mm), [a, b, c], 3) != 0:
                    cnt += 1
    print(f"R2b T_{mm} regular seeds mod 3: {cnt}/27 (expect 0)")

for mm in [2, 5, 12]:
    ok = True
    for i in range(50):
        random.seed(1000 + i + 7 * mm)
        s = [random.randint(-1000, 1000) for _ in range(3)]
        a, b, c = s
        lhs = int(framedet_int(Tm(mm), s))
        rhs = 27 * (a**3 + mm * b**3 + mm**2 * c**3 - 3 * mm * a * b * c)
        if lhs != rhs:
            ok = False
    print(f"R2c T_{mm}: det == 27*Moore at 50 seeded random seeds: {ok}")

for name, Tp in [("frozen", Tf), ("T_2", Tm(2)), ("T_5", Tm(5)), ("T_12", Tm(12))]:
    row = []
    for q in [2, 3, 5, 7, 11, 13]:
        cyc = any(framedet_mod(Tp, [a, b, c], q) != 0
                  for a in range(q) for b in range(q) for c in range(q))
        row.append(f"{q}:{'T' if cyc else 'F'}")
    print("R3", name, "reduction cyclic? ", " ".join(row))

cpg = pari("x^3 - 3*x^2 + 3*x - 28")
print("R4 gap charpoly factored:", pari.factor(cpg))
print("R4 gap roots:", pari.polroots(cpg))
print("R4 gap irreducible (expect 0):", pari.polisirreducible(cpg))
print("R4 gap disc:", pari.factor(pari.poldisc(cpg)))
good2 = sum(1 for a in range(2) for b in range(2) for c in range(2)
            if framedet_mod(Tm(1), [a, b, c], 2) != 0)
print(f"R4 gap regular seeds mod 2: {good2}/8")
cnt3 = sum(1 for a in range(3) for b in range(3) for c in range(3)
           if framedet_mod(Tm(1), [a, b, c], 3) != 0)
print(f"R4 gap regular seeds mod 3: {cnt3}/27 (expect 0)")
