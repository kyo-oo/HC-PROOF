#!/usr/bin/env python3
"""
LANE 6-f FRONT C — Adelic/mixed-radix x recurrent-label capacity (Method 1: python/sympy).

THE QUESTION: does the mixed-modulus return law (Law 2, GSTAdelicWindowReturn)
ENLARGE the recurrent label population, i.e., is there a mixed-radix label
family bigger than the ternary one that discharges MORE live charts
(threshold 3^n < |recurrentLabels| at radix 3 vs 6^n < |rec_6| at radix 6)?

THE LAW DISCOVERED (proved classically in DISCOVERY.md, verified here):
  (i)  CARRIER EMBEDDINGS: |rec_6| >= |rec_3| and |rec_6| >= |rec_2|
       (carriers z = 4c and z = 3a — the corpus's w = 3a+4c carrier halves).
  (ii) CRT BOUND: |rec_6| <= |rec_2| * |rec_3| (mixed label -> pair of
       component labels; mixed recurrence -> componentwise recurrence).
  (iii) DOMINATION DICHOTOMY: 6^n < |rec_6|  =>  2^n < |rec_2|  or  3^n < |rec_3|.
       => THE MIXED RADIX NEVER ENLARGES THE DISCHARGE FRONTIER: whenever the
       corpus's mixed capacity law fires, a prime capacity law already fired.

Model worlds (honest instantiations, M = Q^2, b = standard, S = N partitioned
into finitely many infinite classes; small = finite sets; a class c carries
the rank-1 native span U_s = span{direction d_c}):
  A: classes with directions (1,2), (4,5), (1,5)  -> central = Q^2
     (returnLaw forces central >= span{(1,2),(4,5)} = Q^2, det = -3).
  B: classes with directions (1,2), (1,4)          -> central = Q^2
     (det = 2).
  C: one class with direction (1,2)                -> central = span{(1,2)}
     (proper; returnLaw forces central = span{(1,2)}).
Dichotomy corners: A fires mixed AND binary (not ternary); B fires mixed AND
ternary (not binary); C fires nothing (and mixed correctly does not fire).
Two-method: frontC_capacity_pari.py re-verifies with PARI arithmetic.
"""
from itertools import product

def packet(a):
    return tuple(a)

def realized_labels(q, directions):
    """All labels v in (Z/q)^2 realized on >= one class: exists k with k*d = v mod q."""
    labels = set()
    for d in directions:
        seen = set()
        for k in range(q):
            seen.add(tuple((k * d[i]) % q for i in range(2)))
        labels |= seen
    return labels

def cap_report(name, directions, n=1):
    rec2 = realized_labels(2, directions)
    rec3 = realized_labels(3, directions)
    rec6 = realized_labels(6, directions)
    print(f"--- instance {name}: world directions {directions} ---")
    print(f"  |rec_2| = {len(rec2)}   (binary  threshold: > 2^n = {2**n}; "
          f"{'FIRES' if len(rec2) > 2**n else 'silent'})")
    print(f"  |rec_3| = {len(rec3)}   (ternary threshold: > 3^n = {3**n}; "
          f"{'FIRES' if len(rec3) > 3**n else 'silent'})")
    print(f"  |rec_6| = {len(rec6)}   (mixed   threshold: > 6^n = {6**n}; "
          f"{'FIRES' if len(rec6) > 6**n else 'silent'})")
    print(f"  law (i)  |rec_6| >= |rec_3|: {len(rec6)} >= {len(rec3)}: "
          f"{len(rec6) >= len(rec3)}")
    print(f"  law (i)  |rec_6| >= |rec_2|: {len(rec6)} >= {len(rec2)}: "
          f"{len(rec6) >= len(rec2)}")
    print(f"  law (ii) |rec_6| <= |rec_2|*|rec_3|: {len(rec6)} <= "
          f"{len(rec2)*len(rec3)}: {len(rec6) <= len(rec2)*len(rec3)}")
    dom = (len(rec6) <= 6**n) or (len(rec2) > 2**n) or (len(rec3) > 3**n)
    print(f"  law (iii) mixed fires => binary or ternary fires: {dom}")
    print(f"  rec_6 = {sorted(rec6)}")
    return rec2, rec3, rec6

print("=" * 72)
print("FRONT C: recurrent-label census on honest rank-2 model world families")
print("=" * 72)
rA = cap_report("A (mixed via binary)", [(1, 2), (4, 5), (1, 5)])
rB = cap_report("B (mixed via ternary)", [(1, 2), (1, 4)])
rC = cap_report("C (nothing fires)", [(1, 2)])

print()
print("=" * 72)
print("Dichotomy consistency (the domination law on every corner):")
print("=" * 72)
for name, (rec2, rec3, rec6) in [("A", rA), ("B", rB), ("C", rC)]:
    mixed = len(rec6) > 6
    primes = len(rec2) > 2 or len(rec3) > 3
    print(f"  instance {name}: mixed fires = {mixed}, some prime fires = {primes}, "
          f"consistency (mixed => primes) = {(not mixed) or primes}")

print()
print("=" * 72)
print("Carrier-embedding witness check (instance C):")
print("=" * 72)
d = (1, 2)
print("  ternary label w=(1,2) realized by c=(1,2); mixed partner (0 mod 2, w mod 3)")
print("  realized by z = 4c = (4,8):  4c mod 2 = (0,0)  4c mod 3 = (1,2)  -- carrier 4c")
w = (1, 2)
z = tuple(4 * w[i] for i in range(2))
print(f"  z = {z}: z mod 2 = {tuple(zi % 2 for zi in z)}, z mod 3 = "
      f"{tuple(zi % 3 for zi in z)}")
print("  binary label v=(1,0) realized by a=(1,0); mixed partner (v mod 2, 0 mod 3)")
print("  realized by z = 3a = (3,0):  3a mod 2 = (1,0)  3a mod 3 = (0,0)  -- carrier 3a")
v = (1, 0)
z2 = tuple(3 * v[i] for i in range(2))
print(f"  z = {z2}: z mod 2 = {tuple(zi % 2 for zi in z2)}, z mod 3 = "
      f"{tuple(zi % 3 for zi in z2)}")
print("  => the corpus's carrier w = 3a + 4c is exactly the pair of carrier")
print("     embeddings that give law (i); the general coprime carriers are")
print("     L = m*(m^-1 mod k)  (kills m, is 1 mod k)  and  L' = k*(k^-1 mod m).")

print()
print("=" * 72)
print("SUMMARY (method 1): |rec_6| >= max(|rec_2|, |rec_3|) always;")
print(" |rec_6| <= |rec_2|*|rec_3|; mixed discharge => binary or ternary discharge.")
print(" NO capacity enlargement: the composite radix is dominated by the primes.")
print("=" * 72)
