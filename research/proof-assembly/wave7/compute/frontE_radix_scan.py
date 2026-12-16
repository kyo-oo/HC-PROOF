#!/usr/bin/env python3
"""
LANE 7-g FRONT E — the fold fixture's radix census: mod-p cyclicity,
regular-seed densities, the Gaussian spectral law, word-power radix
migration, and the strictPermanent depth-(n+1) wave-frame test
(Method 1: sympy).

The fold fixture (wave-6 workhorse):
    T = [[25,0,0],[0,0,-625],[0,1,-14]],  det T = 15625 = 5^6,
    charpoly x^3 - 11x^2 + 275x - 15625,  disc = -2^20*3^2*5^4.

E-1  Gaussian spectral structure [the discovery]:
    eigenvalues 25, -7+-24i  =  5^2, (3+4i)^2, (3-4i)^2:
    the spectrum is the SQUARE of the equinorm Gaussian triple
    gamma in {5, 3+4i, 3-4i} (all of norm 25); det T = (5*25)^2 = 5^6.

E-2  The orbit-frame determinant (re-derived, matches 6f B1):
    det[s, Ts, T^2 s] = 1600 * a * (b^2 - 14bc + 625 c^2),
    1600 = |25 - (3+4i)^2|^2 = Norm(5^2 - (3+4i)^2),
    disc(b^2-14bc+625c^2) = -2304 = -|(3+4i)^2 - (3-4i)^2|^2.

E-3  The forced-wave frame (gst-persistent-d-fold.md 13/17; forcedWave,
    wavePrefixSpan of GSTPermanentGeometryReserve.lean:770/:842):
    w_1 = z, w_2 = Tz+z, w_3 = T^2z+Tz+2z:  det[w1,w2,w3] = det[s,Ts,T^2s]
    (the unit-triangular prefix change of basis), so the depth-3
    strictPermanent test (strictPermanent_finrank_iff, :1079) is ONE
    integer determinant; ONE prime p with det % p != 0 certifies
    rational cyclicity of the word (the first-good-radix certificate).

E-4  Mod-p cyclicity scan (p <= 47): deg minpoly(T mod p) = 3 iff cyclic;
    bad set = {2,5}; p=3 is CYCLIC (Jordan rescue: char = (x+2)(x+1)^2,
    T mod 3 = [1] (+) J_2(-1): one Jordan block per repeated factor).

E-5  Regular-seed census + the closed-form density law:
    delta_p = 1 - (p^2 + (p-1) Z_p)/p^3,  Z_p = #{(b,c): Q=0 mod p},
    Q = b^2-14bc+625c^2 with disc -2304:
      p != 2,3,5, p == 1 (mod 4): Z = 2p-1  => delta = ((p-1)/p)^3,
      p != 2,3,5, p == 3 (mod 4): Z = 1     => delta = (p-1)^2(p+1)/p^3,
      p = 3: Z = 3 (Q = (b-c)^2 double line) => delta = 12/27 = 4/9,
      p in {2,5}: delta = 0 (1600 | det frame identically).

E-6  Word-power radix migration (op = T^k, the (d,word) configurations at
    the fixture's single-letter palette):
    bad(T^k) = primes dividing some Norm(gamma_i^{2k} - gamma_j^{2k}), with
    the CM-collision-alone primes rescued iff the CM block stays a single
    Jordan block (k=1, p=3: rescued; k>=2: no rescue in the scan range).
    det[z,T^k z,T^{2k} z] = scale_k * a * Q  with the SAME quadratic Q and
        scale_k = Norm(25^k - alpha^k) * Im(alpha^k)/24
              (k=1: 1600; k=2: -20160000; k=3: -51909000000).

Two-method: frontE_radix_scan_pari.py re-verifies every load-bearing
number with PARI/GP 2.17.2 (cypari2): same seeds, same census, matfrobenius.
"""
import sympy as sp
from itertools import product
import math

print("=" * 76)
print("E-1: Gaussian spectral structure of the fold fixture")
print("=" * 76)
x = sp.symbols('x')
T = sp.Matrix([[25, 0, 0], [0, 0, -625], [0, 1, -14]])
cp = sp.expand(T.charpoly(x).as_expr())
print("charpoly:", cp, " = (x-25)(x^2+14x+625):",
      sp.expand((x - 25) * (x**2 + 14 * x + 625) - cp) == 0)
print("det:", T.det(), " = 5^6:", T.det() == 5**6)
print("disc:", sp.discriminant(cp, x), "factor:",
      sp.factorint(abs(int(sp.discriminant(cp, x)))))
ev = T.eigenvals()
print("eigenvalues:", ev)
print("5^2 = 25; (3+4i)^2 = (-7+24i); (3-4i)^2 = (-7-24i)")
print("equinorm: |5|^2 = |3+4i|^2 = |3-4i|^2 = 25")
print("Norm(5^2-(3+4i)^2) = |32-24i|^2 =", 32**2 + 24**2, " (the 1600 scale)")
print("Norm((3+4i)^2-(3-4i)^2) = |48i|^2 =", 48**2, " (the 2304 CM disc)")

print()
print("=" * 76)
print("E-2: orbit-frame determinant (symbolic re-derivation)")
print("=" * 76)
a, b, c = sp.symbols('a b c')
s = sp.Matrix([a, b, c])
D = sp.Matrix.hstack(s, T * s, T * T * s).det()
Q = b**2 - 14 * b * c + 625 * c**2
print("det[s,Ts,T^2s] =", sp.factor(sp.expand(D)))
print("identity det = 1600*a*Q:", sp.simplify(sp.expand(D - 1600 * a * Q)) == 0)
print("1600 factorization:", sp.factorint(1600), " Q disc:", 14**2 - 4 * 625)

print()
print("=" * 76)
print("E-3: forced-wave frame det = orbit-frame det (prefix law, Tier-0)")
print("=" * 76)
def forced_wave(T, z, N):
    w = [sp.zeros(T.shape[0], 1), z]
    for _ in range(N):
        w.append(T * w[-1] + w[-2] + z)
    return w
for zvecs in [[1, 1, 0], [1, 0, 1], [1, 1, 1], [2, 3, 5], [3, 1, 4]]:
    z = sp.Matrix(zvecs)
    w = forced_wave(T, z, 3)
    W = sp.Matrix.hstack(w[1], w[2], w[3])
    dw = sp.expand(W.det())
    do = sp.expand(sp.Matrix.hstack(z, T * z, T * T * z).det())
    print(f"  z={zvecs}: det[w1,w2,w3]={dw}  det[s,Ts,T2s]={do}  equal={dw==do}")

print()
print("=" * 76)
print("E-4: mod-p cyclicity scan (deg minpoly mod p)")
print("=" * 76)
def rank_gfp(A, p):
    A = [[int(e) % p for e in row] for row in A.tolist()]
    m, n = len(A), len(A[0])
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, m) if A[i][col] % p != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], -1, p)
        for j in range(n):
            A[r][j] = (A[r][j] * inv) % p
        for i in range(m):
            if i != r and A[i][col] % p != 0:
                fv = A[i][col]
                for j in range(n):
                    A[i][j] = (A[i][j] - fv * A[r][j]) % p
        r += 1
    return r

def minpoly_deg_modp(Mk, p):
    n = Mk.shape[0]
    mats = [sp.eye(n)]
    for _ in range(n):
        mats.append(mats[-1] * Mk)
    for d in range(1, n + 2):
        vecs = [[int(e) % p for e in mt] for mt in mats[:d]]
        if rank_gfp(sp.Matrix(vecs), p) < d:
            return d - 1
    return None

PRIMES = [p for p in range(2, 48) if all(p % q for q in range(2, p))]
badlist = []
for p in PRIMES:
    Mp = sp.Matrix([[int(e) % p for e in row] for row in T.tolist()])
    d = minpoly_deg_modp(Mp, p)
    if d != 3:
        badlist.append((p, d))
print("minpoly degrees < 3 (non-cyclic radices):", badlist)
print("=> bad set {2,5}; p=3 CYCLIC (Jordan rescue, see doc)")
Mp3 = sp.Matrix([[int(e) % 3 for e in row] for row in T.tolist()])
print("T mod 3 =", Mp3.tolist(), " char mod 3 =", [int(co % 3) for co in
      sp.Poly(sp.expand((x - 25) * (x**2 + 14 * x + 625)), x).all_coeffs()])

print()
print("=" * 76)
print("E-5: regular-seed census + closed-form density law")
print("=" * 76)
def census(p):
    """count s in (Z/p)^3 with 1600*a*Q != 0 mod p (brute)."""
    cnt = 0
    for a_, b_, c_ in product(range(p), repeat=3):
        if (1600 * a_ * (b_ * b_ - 14 * b_ * c_ + 625 * c_ * c_)) % p != 0:
            cnt += 1
    return cnt, p**3

def Zcount(p):
    cnt = 0
    for b_, c_ in product(range(p), repeat=2):
        if (b_ * b_ - 14 * b_ * c_ + 625 * c_ * c_) % p == 0:
            cnt += 1
    return cnt

def Zanalytic(p):
    """analytic Z_p = #{(b,c) in F_p^2 : b^2-14bc+625c^2 = 0} for Q with
    disc -2304 (gamma-split iff -1 is a QR mod p, p != 2,3)."""
    if p in (2, 5):
        return None  # density 0 identically (1600 vanishes)
    if p == 3:
        return 3  # Q = (b-c)^2: double line
    if p % 4 == 1:
        return 2 * p - 1  # isotropic: two projective lines
    return 1  # anisotropic: origin only

def predicted_delta(p):
    """closed form delta = 1 - (p^2 + (p-1) Z_p)/p^3 as (num, den)."""
    Z = Zanalytic(p)
    N = p * p + (p - 1) * Z
    return (p**3 - N, p**3)

print(f"{'p':>4} | {'census':>12} | {'closed form':>18} | {'equal':>6} | delta")
print("-" * 70)
for p in PRIMES:
    cnt, tot = census(p)
    if p in (2, 5):
        num, den = 0, p**3
    else:
        num, den = predicted_delta(p)
    eq = (cnt == num)
    print(f"{p:>4} | {cnt:>6}/{tot:<6} | {num:>7}/{den:<8} | {str(eq):>6} |"
          f" {cnt}/{tot}")
    if p in (2, 3, 5, 7, 13):
        if p in (2, 5):
            print(f"     (p={p}: delta = 0, 1600 vanishes identically mod {p})")
        elif p == 3:
            print("     (p=3: Z=3, Q=(b-c)^2 double line, delta = 4/9)")
        elif p % 4 == 1:
            print(f"     (p={p} == 1 mod 4: Z=2p-1, delta=((p-1)/p)^3 ="
                  f" {(p-1)**3}/{p**3})")
        else:
            print(f"     (p={p} == 3 mod 4: Z=1, delta=(p-1)^2(p+1)/p^3 ="
                  f" {(p-1)**2*(p+1)}/{p**3})")
def cf(p):
    return 0 if p in (2, 5) else predicted_delta(p)[0]
allcens = all(census(p)[0] == cf(p) for p in PRIMES)
print("census == closed form at every prime p <= 47:", allcens)

print()
print("=" * 76)
print("E-6: word-power radix migration (op = T^k) + scale law")
print("=" * 76)
Tpow = {1: T}
for k in range(2, 5):
    Tpow[k] = Tpow[k - 1] * T
alpha = -7 + 24j
for k in (1, 2, 3, 4):
    Tk = Tpow[k]
    bads = []
    for p in PRIMES:
        Mp = sp.Matrix([[int(e) % p for e in row] for row in Tk.tolist()])
        if minpoly_deg_modp(Mp, p) != 3:
            bads.append(p)
    Dk = sp.Matrix.hstack(s, Tk * s, Tk * Tk * s).det()
    Dk = sp.factor(sp.expand(Dk))
    scale_pred = round(abs(25.0**k - alpha**k) ** 2) * round((alpha**k).imag) // 24
    Qk_coeff = sp.Poly(sp.expand(Dk / (a * Q)), a, b, c)
    scale_got = sp.expand(Dk / (a * Q))
    print(f"k={k}: bad radices = {bads}")
    print("     det[z,T^%dz,T^%dz] = %s" % (k, 2 * k, Dk))
    print("     scale law: Norm(25^%d-alpha^%d)*Im(alpha^%d)/24 = %d"
          "  identity: %s" % (k, k, k, scale_pred,
          sp.simplify(sp.expand(Dk) - scale_pred * a * Q) == 0))
    print("     T^%d mod 2 =" % k, [[int(e) % 2 for e in row] for row in
          Tk.tolist()], (" T^%d mod 5 == T mod 5:" % k if k > 1 else ""),
          ([[int(e) % 5 for e in row] for row in Tk.tolist()] ==
           [[int(e) % 5 for e in row] for row in T.tolist()]) if k > 1 else "")
print()
print("collision norms Norm(gamma_i^(2k) - gamma_j^(2k)), the word-power")
print("collision primes (gamma = the Gaussian eigenvalue roots):")
gam = [5, 3 + 4j, 3 - 4j]
for k in (1, 2, 3, 4):
    norms = []
    for (i1, i2) in [(0, 1), (0, 2), (1, 2)]:
        nm = round(abs(gam[i1] ** (2 * k) - gam[i2] ** (2 * k)) ** 2)
        norms.append(nm)
    print(f"  k={k}: {norms}  prime union =",
          sorted(set().union(*[set(sp.factorint(n)) for n in norms if n > 1])))

print()
print("=" * 76)
print("E-7: first-good-radix certificates (one prime certifies cyclicity)")
print("=" * 76)
for zvecs in [[1, 1, 0], [1, 0, 1], [1, 1, 1], [2, 3, 5], [3, 1, 4], [5, 12, 13]]:
    z = sp.Matrix(zvecs)
    dz = sp.expand(sp.Matrix.hstack(z, T * z, T * T * z).det())
    fac = sp.factorint(abs(int(dz))) if int(dz) != 0 else {0: 1}
    firstp = next(p for p in PRIMES if int(dz) % p != 0)
    print(f"  z={zvecs}: det={dz} factors={fac} first good radix={firstp}"
          f" (det mod {firstp} = {int(dz) % firstp} != 0)")
