#!/usr/bin/env python3
"""Wave-7 lane 7-g compute A: the radix-search tool for integral folds.

For each fixture fold T (integral), and each prime q < 50:
  - is T mod q cyclic? (exists a seed s in F_q^3 with det[s, Ts, T^2s] != 0 mod q)
  - the regular-seed density N_q / q^3
  - disc(charpoly T) factorization; verify bad primes subset of primes | disc.

Method: sympy (exact modular brute force over all q^3 residues).
Twin: radix_search_pari.py (PARI/GP) must agree on every number.
"""
import sympy as sp
from itertools import product

def mat_int(L):
    return sp.Matrix(L)

def companion_x3_minus_m(m):
    # companion(x^3 - m) = [[0,0,m],[1,0,0],[0,1,0]]
    return sp.Matrix([[0, 0, m], [1, 0, 0], [0, 1, 0]])

I3 = sp.eye(3)

def T_of_m(m):
    return I3 + 3 * companion_x3_minus_m(m)

FIXTURES = {
    "frozen_fold": mat_int([[25, 0, 0], [0, 0, -625], [0, 1, -14]]),
    "T2 = I+3*comp(x^3-2)": T_of_m(2),
    "T5 = I+3*comp(x^3-5)": T_of_m(5),
    "T12 = I+3*comp(x^3-12)": T_of_m(12),
    "gap = I+3*comp(x^3-1)": T_of_m(1),
}

def det3(a, T, s):
    x = sp.Matrix(3, 1, s)
    cols = [x, T * x, (T * T) * x]
    M = sp.Matrix.hstack(*cols)
    return M.det()

def is_cyclic_and_density(T, q):
    """Brute-force over all q^3 seeds; count det != 0 mod q."""
    Tq = T.applyfunc(lambda e: e % q)
    cnt = 0
    total = q ** 3
    for s in product(range(q), repeat=3):
        if det3(a=None, T=Tq, s=s) % q != 0:
            cnt += 1
    return cnt > 0, cnt, total

def charpoly_disc(T):
    lam = sp.symbols('x')
    cp = T.charpoly(lam).as_expr()
    d = sp.discriminant(cp, lam)
    return sp.factor(cp), sp.factor(d), d

print("=" * 78)
print("RADIX-SEARCH TOOL (sympy) — fixtures x primes q < 50")
print("=" * 78)
for name, T in FIXTURES.items():
    cp, dfact, dval = charpoly_disc(T)
    print(f"\n## fixture {name}")
    print(f"  charpoly = {cp}")
    print(f"  disc = {dfact}")
    primes_disc = set(sp.factorint(abs(int(dval))).keys())
    print(f"  primes | disc = {sorted(primes_disc)}")
    header = "| q | cyclic | density N_q/q^3 | q | disc | bad<=primes(disc)? |"
    print("  | q | cyclic | density |")
    print("  |---|---|---|")
    bad = []
    good = []
    for q in list(sp.primerange(2, 50)):
        cyc, cnt, tot = is_cyclic_and_density(T, q)
        print(f"  | {q} | {'YES' if cyc else 'NO'} | {cnt}/{tot} |")
        (good if cyc else bad).append(q)
    print(f"  bad radices (q<50): {bad}")
    print(f"  good radices (q<50): {good}")
    ok = set(bad) <= primes_disc
    print(f"  LAW-CHECK bad subseteq primes(disc): {'PASS' if ok else 'FAIL'}")

print("\nsympy version:", sp.__version__)
print("DONE sympy radix search.")
