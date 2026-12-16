#!/usr/bin/env python3
"""Wave-7 lane 7-g compute A (PARI twin): radix-search tool for integral folds.

Must agree with radix_search.py (sympy) on every load-bearing number.
"""
from cypari2 import Pari
from itertools import product

pari = Pari()

def mat_int(L):
    rows = "; ".join(", ".join(str(int(e)) for e in row) for row in L)
    return pari(f"[{rows}]")

def T_of_m(m):
    # I + 3*companion(x^3 - m), companion = [0,0,m; 1,0,0; 0,1,0]
    return mat_int([[1, 0, 3 * m], [3, 1, 0], [0, 3, 1]])

FIXTURES = {
    "frozen_fold": mat_int([[25, 0, 0], [0, 0, -625], [0, 1, -14]]),
    "T2 = I+3*comp(x^3-2)": T_of_m(2),
    "T5 = I+3*comp(x^3-5)": T_of_m(5),
    "T12 = I+3*comp(x^3-12)": T_of_m(12),
    "gap = I+3*comp(x^3-1)": T_of_m(1),
}

def det3(T, s):
    x = pari.vector(3, s).Col()
    M = pari.matconcat([x, T * x, T * (T * x)])
    return int(pari.matdet(M))

def primes_below_50():
    return [q for q in range(2, 50) if int(pari.isprime(q)) == 1]

print("=" * 78)
print("RADIX-SEARCH TOOL (PARI/GP) — fixtures x primes q < 50")
print("=" * 78)
for name, T in FIXTURES.items():
    cp = pari.charpoly(T)
    d = pari.poldisc(cp)
    dfact = str(pari.factor(d))
    print(f"\n## fixture {name}")
    print(f"  charpoly = {cp}")
    print(f"  disc factor = {dfact}")
    fac = pari.factor(d)
    primes_disc = {int(p) for p in fac[0]}
    print(f"  primes | disc = {sorted(primes_disc)}")
    print("  | q | cyclic | density |")
    print("  |---|---|---|")
    bad = []
    good = []
    for q in primes_below_50():
        cnt = 0
        tot = q ** 3
        for s in product(range(q), repeat=3):
            if det3(T, s) % q != 0:
                cnt += 1
        cyc = cnt > 0
        print(f"  | {q} | {'YES' if cyc else 'NO'} | {cnt}/{tot} |")
        (good if cyc else bad).append(q)
    print(f"  bad radices (q<50): {bad}")
    print(f"  good radices (q<50): {good}")
    ok = set(bad) <= primes_disc
    print(f"  LAW-CHECK bad subseteq primes(disc): {'PASS' if ok else 'FAIL'}")

print("\nPARI version:", pari.pari_version())
print("DONE PARI radix search.")
