#!/usr/bin/env python3
"""
LANE 6-f FRONT C — Method 2 (PARI/GP 2.17.2 via cypari2).
Re-verifies the Front C model-instance label counts with PARI arithmetic:
mod-q line enumeration via PARI Mod arithmetic, thresholds, product bounds.
"""
from cypari2 import Pari
pari = Pari()

def realized_labels_pari(q, directions):
    labels = set()
    for d in directions:
        for k in range(q):
            lab = tuple(int(pari.Mod(k * d[i], q)) for i in range(2))
            labels.add(lab)
    return labels

def report(name, directions):
    r2 = realized_labels_pari(2, directions)
    r3 = realized_labels_pari(3, directions)
    r6 = realized_labels_pari(6, directions)
    print(f"--- {name} (PARI) ---")
    print(f"  |rec_2|={len(r2)}  |rec_3|={len(r3)}  |rec_6|={len(r6)}")
    print(f"  binary fires:  {len(r2) > 2}   ternary fires: {len(r3) > 3}   "
          f"mixed fires: {len(r6) > 6}")
    print(f"  law (ii): |rec_6| <= |rec_2|*|rec_3|: {len(r6)} <= {len(r2)*len(r3)}: "
          f"{len(r6) <= len(r2)*len(r3)}")
    print(f"  law (iii): mixed => (binary or ternary): "
          f"{(not len(r6) > 6) or (len(r2) > 2) or (len(r3) > 3)}")

report("A", [(1, 2), (4, 5), (1, 5)])
report("B", [(1, 2), (1, 4)])
report("C", [(1, 2)])

# CRT carrier check via PARI: 4 = 2*(2^-1 mod 3), 3 = 3*(3^-1 mod 2)
print("carrier L(m,k) = m*(m^-1 mod k): L(2,3) =", int(pari.Mod(2, 3).lift()
      if False else 2 * int(pari.lift(pari.Mod(2, 3) ** -1))),
      " L'(k,m) = k*(k^-1 mod m): L'(2,3) =",
      3 * int(pari.lift(pari.Mod(3, 2) ** -1)))
print("z = 4*(1,2) mod 6 =", [int(pari.Mod(4 * 1, 6)), int(pari.Mod(4 * 2, 6))],
      " (expect (4,8) residues mod 6 = (4,2))")
