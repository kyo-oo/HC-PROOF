#!/usr/bin/env python3
"""
LANE 7-g FRONT G — TARGET 3: the new laws (Method 1: sympy).

G-1  LAW 13 (shadow-square law at ramified radices):
     (a) exact identity d(b,c) = (b-7c)^2 + 576c^2  (Tier-0);
     (b) congruence d = (b-7c)^2 (mod 576) on a census;
     (c) mod-3 value set {0,1}: d = (b-c)^2 (mod 3), zero iff b = c;
     (d) REFUTATION of the candidate "det(shadow) = +-det(center fold)
         mod q for ANY middle orbit certificate": witness (b,c)=(1,1),
         q=3: shadow det 612 = 0 mod 3, det(center fold) 625 = 1;
         second independent witness: companion block (t,n)=(5,7),
         seed (1,1): d = 3 = 0 mod 3, det block 7 = 1.  NEGATIVE.
     (e) the TRUE refinement: det[u, C_{t,n} u] = (b - t c/2)^2 +
         (4n - t^2)c^2/4; at every ODD prime q | (t^2 - 4n) the shadow
         determinant is a perfect square mod q: d = (b - t c 2^{-1})^2.
     (f) sharpness: at unramified radices the form is nondegenerate and
         NOT square-valued: d(1,1) = 612 = 3 mod 7 is a non-QR mod 7.

G-2  LAW 14 (word-invariant seed quality + the birth-operator census):
     (a) det[s, p(T)s, p(T)^2 s] = N(p(25) - p(alpha)) * Q_p * a * d for
         every polynomial word p at the frozen fold (alpha = -7+24i,
         Q_p = lambda-coefficient of p(lambda)); seed-quality factor
         a*d(b,c) is WORD-INVARIANT across the palette;
     (b) bad radices of a word = exactly the primes dividing scale(W);
     (c) degeneracy census: scale = 0 <=> W scalar (p = const mod charpoly)
         or W block-collapse (p(lambda) in Q): NO cyclic seed exists;
     (d) for every non-degenerate word the cyclic population over Q is
         exactly {a != 0, (b,c) != (0,0)} (verified on a 125-seed box);
     (e) forced-wave prefix census (d, word): non-degenerate word +
         witness seed: prefix ranks 1,2,3 (cyclic, §17 depth 3 = finrank);
         block-collapse word: ranks stall at 2; scalar word: stall at 1;
     (f) bad(W) ⊆ primes | disc(charpoly W) at every battery word.

G-3  LAW 15 support: the Moore/circulant factorization
     a^3 + m b^3 + m^2 c^3 - 3mabc = prod_{k=0,1,2} (a + w^k mu b +
     w^{2k} mu^2 c), mu^3 = m, w = primitive cube root — the engine of
     the radix_search.py closed forms (verified there two-method).

Two-method: frontG_shadow_word_laws_pari.py re-verifies every
load-bearing number with PARI/GP 2.17.2.
"""
import sympy as sp
from itertools import product

x, a, b, c = sp.symbols('x a b c')
T = sp.Matrix([[25, 0, 0], [0, 0, -625], [0, 1, -14]])
s = sp.Matrix([a, b, c])
d = b**2 - 14 * b * c + 625 * c**2

print("=" * 76)
print("G-1: LAW 13 — the shadow-square law (Tier-0 + refutation)")
print("=" * 76)
print("(a) d(b,c) = (b-7c)^2 + 576c^2 :",
      sp.expand(d - ((b - 7 * c)**2 + 576 * c**2)) == 0)
ok = all(((bb**2 - 14 * bb * cc + 625 * cc**2) -
          ((bb - 7 * cc)**2 + 576 * cc**2)) == 0
         for (bb, cc) in product(range(-4, 5), repeat=2))
print("    identity on |b|,|c| <= 4 (81 pairs):", ok)
ok576 = all(((bb**2 - 14 * bb * cc + 625 * cc**2) -
             (bb - 7 * cc)**2) % 576 == 0
            for (bb, cc) in product(range(-5, 6), repeat=2))
print("(b) d = (b-7c)^2 (mod 576) on |b|,|c| <= 5 (121 pairs):", ok576)
vals = set()
zeros = []
for (bb, cc) in product(range(3), repeat=2):
    dv = (bb**2 - 14 * bb * cc + 625 * cc**2) % 3
    vals.add(dv)
    if dv == 0:
        zeros.append((bb, cc))
print("(c) mod-3 value set of d over F_3^2:", sorted(vals),
      " zeros at:", zeros, " (b=c line)")
print("    d = (b-c)^2 (mod 3) on all 9 classes:",
      all((bb**2 - 14 * bb * cc + 625 * cc**2) % 3 == (bb - cc)**2 % 3
          for (bb, cc) in product(range(3), repeat=2)))
d612 = 612
print("(d) REFUTATION witness 1: block seed (b,c)=(1,1):")
print("    d =", d612, "= factor", sp.factorint(d612),
      " d mod 3 =", d612 % 3, " det(center fold) = 625, 625 mod 3 =",
      625 % 3, " => d != +-det(C) (mod 3):",
      d612 % 3 not in (1, 2))
# second witness on an independent companion block (t,n) = (5,7)
t2, n2 = 5, 7
C2 = sp.Matrix([[0, -n2], [1, -t2]])
u2 = sp.Matrix([b, c])
dC2 = sp.expand(sp.Matrix.hstack(u2, C2 * u2).det())
print("    REFUTATION witness 2: companion block (t,n)=(5,7), seed (1,1):")
print("    Krylov form b^2 - 5bc + 7c^2 at (1,1) =",
      dC2.subs({b: 1, c: 1}), " mod 3 =",
      int(dC2.subs({b: 1, c: 1})) % 3,
      " det(C) = 7 mod 3 =", 7 % 3,
      " => != +-det(C):", int(dC2.subs({b: 1, c: 1})) % 3 not in (1, 2))
print("    => the campaign conjecture 'det(shadow) = +- det(center fold)")
print("       mod q for ANY certificate' is FALSE at both blocks. NEGATIVE.")
tt, nn = sp.symbols('tt nn')
Cg = sp.Matrix([[0, -nn], [1, -tt]])
dg = sp.expand(sp.Matrix.hstack(u2, Cg * u2).det())
print("(e) TRUE law: det[u, C_{t,n}u] = b^2 - tbc + nc^2 = (b - tc/2)^2 +",
      " (4n - t^2)c^2/4:")
print("    first identity:",
      sp.simplify(dg - (b**2 - tt * b * c + nn * c**2)) == 0)
print("    second identity:",
      sp.simplify(sp.expand(4 * dg - ((2 * b - tt * c)**2 +
                                       (4 * nn - tt**2) * c**2))) == 0)
battery = [(14, 625, 3), (0, 7, 7), (3, 9, 3), (5, 7, 3), (1, 13, 3), (1, 13, 17)]
print("    square law at odd q | (t^2-4n): d = (b - t*2^-1*c)^2 (mod q):")
for (tv, nv, q) in battery:
    assert (tv * tv - 4 * nv) % q == 0 and q != 2
    inv2 = pow(2, -1, q)
    okq = all(((bb * bb - tv * bb * cc + nv * cc * cc) % q ==
               ((bb - tv * inv2 * cc) % q)**2 % q)
              for (bb, cc) in product(range(q), repeat=2))
    print(f"    (t,n)=({tv},{nv}), q={q}: holds on all {q}^2 classes: {okq}")
print("(f) sharpness at q=7 (q ∤ 2304): d(1,1) = 612 = 612 mod 7 =",
      612 % 7, " QRs mod 7 = {1,2,4}: non-square:",
      612 % 7 not in (1, 2, 4))

print()
print("=" * 76)
print("G-2: LAW 14 — word-invariant seed quality; the birth census")
print("=" * 76)
alpha = -7 + 24 * sp.I

def word_matrix(p):
    W = sp.zeros(3)
    for co in sp.Poly(sp.expand(p), x).all_coeffs():
        W = W * T + co * sp.eye(3)
    return W

def word_scale(p):
    p25 = sp.expand(p).subs(x, 25)
    pa = sp.expand(p).subs(x, alpha)
    N_ = sp.expand((p25 - pa) * (p25 - sp.conjugate(pa)))
    Qp = sp.simplify(sp.im(pa) / 24)
    return sp.simplify(sp.expand(N_ * Qp))

WORDS = [x, x**2, x**3, x**4, x**2 + 1, x**2 + x + 3, x**3 - x,
         x**2 + 14 * x + 625, x**2 + 14 * x + 626,
         x**3 - 11 * x**2 + 275 * x - 15625,
         x**3 - 11 * x**2 + 275 * x - 15623]
PRIMES = [q for q in range(2, 50) if all(q % r for r in range(2, q))]
print("(a) identity det[s, W s, W^2 s] = scale(W) * a * d on the battery:")
for p in WORDS:
    W = word_matrix(p)
    Dk = sp.expand(sp.Matrix.hstack(s, W * s, W * W * s).det())
    sc = word_scale(p)
    eq = sp.simplify(Dk - sc * a * d) == 0
    print(f"    p = {sp.expand(p)}:  scale = {sc}  identity: {eq}")
    assert eq

print("(b)+(c) bad radices = primes | scale; degeneracy census (q < 50 brute):")

def brute_count(Tm, q):
    Tq = [[int(e) % q for e in row] for row in Tm.tolist()]
    r0, r1, r2 = Tq
    cnt = 0
    for aa in range(q):
        for bb in range(q):
            for cc in range(q):
                v10 = (r0[0] * aa + r0[1] * bb + r0[2] * cc) % q
                v11 = (r1[0] * aa + r1[1] * bb + r1[2] * cc) % q
                v12 = (r2[0] * aa + r2[1] * bb + r2[2] * cc) % q
                v20 = (r0[0] * v10 + r0[1] * v11 + r0[2] * v12) % q
                v21 = (r1[0] * v10 + r1[1] * v11 + r1[2] * v12) % q
                v22 = (r2[0] * v10 + r2[1] * v11 + r2[2] * v12) % q
                dfr = (aa * (v11 * v22 - v12 * v21) - bb * (v10 * v22 - v12 * v20)
                       + cc * (v10 * v21 - v11 * v20)) % q
                if dfr:
                    cnt += 1
    return cnt

census = []
for p in WORDS:
    W = word_matrix(p)
    sc = word_scale(p)
    sci = int(sc) if sc.is_integer else sc
    bad = []
    if sci != 0:
        bad = [q for q in PRIMES if sci % q == 0 and brute_count(W, q) == 0]
        # also confirm: at q NOT dividing scale, brute finds a witness
        goodok = all(brute_count(W, q) > 0 for q in PRIMES if sci % q != 0)
    else:
        bad = [q for q in PRIMES if brute_count(W, q) == 0]
        goodok = True
    predicted_bad = (list(PRIMES) if sci == 0
                     else [q for q in PRIMES if sci % q == 0])
    matches = (bad == predicted_bad)
    mode = ("scalar" if sp.simplify(W - sp.simplify(W[0, 0]) * sp.eye(3)) == sp.zeros(3)
            else ("block-collapse" if sp.simplify(W[1:, 1:] - W[1, 1] * sp.eye(2)) == sp.zeros(2)
                  else "non-degenerate"))
    census.append((p, sci, mode, bad, matches, goodok))
    print(f"    p = {sp.expand(p)}: scale = {sci} [{mode}] bad = {bad} "
          f"matches primes|scale: {matches}; good-radices have witnesses: {goodok}")
print("    (all degenerate words are exactly the scale=0 words: check)",
      all((mode == "non-degenerate") == (sc != 0) for (_, sc, mode, _, _, _) in census))
print("(d) seed-population invariance over Q (125-seed box |a|,|b|,|c| <= 2):")
for (p, sc, mode, _, _, _) in census[:4] + [census[6]]:
    W = word_matrix(p)
    okd = True
    for (av, bv, cv) in product(range(-2, 3), repeat=3):
        sv = sp.Matrix([av, bv, cv])
        detv = int(sp.Matrix.hstack(sv, W * sv, W * W * sv).det())
        cyc = detv != 0
        expcyc = (av != 0 and (bv, cv) != (0, 0) and sc != 0)
        if cyc != expcyc:
            okd = False
            print("    MISMATCH", p, (av, bv, cv))
    print(f"    p = {sp.expand(p)}: cyclic population == {{a!=0,(b,c)!=0}}: {okd}")
print("(e) forced-wave prefix census (word, seed) -> prefix ranks:")
def forced_wave_ranks(W, z):
    w = [sp.zeros(3, 1), z]
    for _ in range(2):
        w.append(W * w[-1] + w[-2] + z)
    return [sp.Matrix.hstack(*w[1:k + 1]).rank() for k in (1, 2, 3)]
W2 = word_matrix(x**2)
Wbc = word_matrix(x**2 + 14 * x + 626)   # block-collapse: diag(1601,1,1)
Wsc = word_matrix(x**3 - 11 * x**2 + 275 * x - 15623)  # scalar 2I
for (label, Wm, z) in [("T^2, witness seed (1,1,0)", W2, sp.Matrix([1, 1, 0])),
                       ("T^2, block seed (0,1,0)", W2, sp.Matrix([0, 1, 0])),
                       ("block-collapse, mixed (1,1,0)", Wbc, sp.Matrix([1, 1, 0])),
                       ("scalar 2I, mixed (1,1,0)", Wsc, sp.Matrix([1, 1, 0]))]:
    print(f"    {label}: prefix ranks = {forced_wave_ranks(Wm, z)}")
print("(f) bad(W) ⊆ primes | disc(charpoly W):")
for (p, sc, mode, bad, _, _) in census:
    W = word_matrix(p)
    cpW = sp.expand(W.charpoly(x).as_expr())
    discW = sp.discriminant(cpW, x)
    if discW != 0:
        dpr = sorted(sp.factorint(abs(int(discW))).keys())
        sub = all(q in dpr for q in bad)
        print(f"    p = {sp.expand(p)}: disc(W) primes = {dpr}  bad ⊆: {sub}")
    else:
        print(f"    p = {sp.expand(p)}: disc(W) = 0 (charpoly NOT squarefree:")
        print(f"        every radix is bad = primes|0; theorem's hypothesis")
        print(f"        (squarefree disc) fails, consistently: bad = all q < 50: "
              f"{len(bad) == len(PRIMES)}")

print()
print("=" * 76)
print("G-3: LAW 15 support — the Moore/circulant factorization")
print("=" * 76)
w3 = sp.exp(2 * sp.pi * sp.I / 3)
mu, m = sp.symbols('mu m')
moore = a**3 + m * b**3 + m**2 * c**3 - 3 * m * a * b * c
# (i) circulant determinant identity: det [[a, r, s],[s, a, r],[r, s, a]]
#     with r = mu*b, s = mu^2*c is EXACTLY a^3 + r^3 + s^3 - 3ars.
r_, s_ = mu * b, mu**2 * c
circ = sp.Matrix([[a, r_, s_], [s_, a, r_], [r_, s_, a]])
dcirc = sp.expand(circ.det())
print("det(circulant(a, mu b, mu^2 c)) =", dcirc)
red = dcirc.subs(mu**6, m**2).subs(mu**3, m)
print("    after mu^3 = m:  ==", red, " == moore:", sp.simplify(red - moore) == 0)
# (ii) the eigen-factorization: circulant eigenvalues are
#      a + w^k r + w^{2k} s, k = 0,1,2; so the product form equals the det.
ok_numeric = True
for (av, bv, cv, mv) in [(2, 3, 5, 7), (1, -4, 2, 11), (-3, 1, 6, 5),
                         (4, 4, -2, 13), (7, -2, -5, 3)]:
    mub = sp.root(mv, 3)
    lhs = sp.prod(av + w3**k * mub * bv + w3**(2 * k) * mub**2 * cv
                  for k in range(3))
    rhs = av**3 + mv * bv**3 + mv**2 * cv**3 - 3 * mv * av * bv * cv
    if abs(complex(sp.N(lhs - rhs))) > 1e-9:
        ok_numeric = False
        print("    NUMERIC MISMATCH at", (av, bv, cv, mv))
print("prod_k (a + w^k mu b + w^{2k} mu^2 c) == moore at 5 numeric points:",
      ok_numeric)
print("    (the linear factors are the circulant eigenvalues; over F_q the")
print("     three regimes of radix_search.py.out are the F_q-structures of")
print("     this product: split planes / conjugate line / cubic norm.)")
