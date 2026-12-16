#!/usr/bin/env python3
"""
LANE 7-g FRONT G — Method 2 (PARI/GP 2.17.2 via cypari2).
PARI twin of frontG_shadow_word_laws.py. Re-verifies with PARI arithmetic:
  G-1  Law 13: d=(b-7c)^2+576c^2 identity, mod-576 congruence, mod-3
       value set {0,1} with zeros on b=c, the two refutation witnesses
       (612 = 2^2*3^2*17; block (5,7) seed (1,1) gives 3), the square-law
       battery at odd q | (t^2-4n), sharpness 612 = 3 (non-QR mod 7).
  G-2  Law 14: det[s,Ws,W^2s] = scale*a*d at integer seeds for the word
       battery (scale via exact PARI Gaussian arithmetic), the bad-radix
       census q < 50 (PARI nested-sum brute over all q^3 residues),
       degeneracy classification (scalar / block-collapse), forced-wave
       prefix ranks, disc(charpoly W) prime sets.
  G-3  Law 15 support: circulant det identity + numeric eigen-product.
"""
from cypari2 import Pari
from itertools import product
pari = Pari()

PRIMES = [q for q in range(2, 50) if int(pari("isprime(%d)" % q)) == 1]

def M(rows):
    n, k = len(rows), len(rows[0])
    return pari.matrix(n, k, [e for r in rows for e in r])

T = M([[25, 0, 0], [0, 0, -625], [0, 1, -14]])

def pari_brute_count(W, q):
    rows = [[int(W[i, j]) % q for j in range(3)] for i in range(3)]
    flat = [e for r in rows for e in r]
    prog = f"""
    tm = [{flat[0]},{flat[1]},{flat[2]};{flat[3]},{flat[4]},{flat[5]};{flat[6]},{flat[7]},{flat[8]}];
    cnt = sum(a1=0,{q}-1, sum(a2=0,{q}-1, sum(a3=0,{q}-1, \
my(s=[a1,a2,a3]~); my(v1=tm*s); my(v2=tm*v1); \
Mod(matdet(matconcat([s,v1,v2])),{q}) != 0)));
    """
    return int(pari(prog + "cnt"))

def word_matrix_pari(coeffs):
    """Horner evaluation of p(x) = sum coeffs[i] x^(deg-i) at T."""
    W = pari.matrix(3, 3, [0] * 9)
    for co in coeffs:
        W = W * T + co * pari.matrix(3, 3, [1 if i == j else 0
                                            for i in range(3) for j in range(3)])
    return W

IMAG = pari('I')
ALPHA = -7 + 24 * IMAG

def scale_pari(coeffs):
    """scale = N(p(25)-p(alpha)) * Im(p(alpha))/24, alpha = -7+24i."""
    p25 = 0
    palpha = 0 * IMAG
    for co in coeffs:
        p25 = p25 * 25 + co
        palpha = palpha * ALPHA + co
    N_ = (p25 - palpha) * pari.conj(p25 - palpha)
    Qp = pari.imag(palpha) / 24
    return N_ * Qp

def forced_wave_ranks_pari(W, zrows):
    z = M([[v] for v in zrows])
    zero = M([[0], [0], [0]])
    w = [zero, z]
    for _ in range(2):
        w.append(W * w[-1] + w[-2] + z)
    return [int(pari.matrank(pari.matconcat(w[1:k + 1]))) for k in (1, 2, 3)]

print("G-1 (PARI): Law 13.")
ok = True
for (bb, cc) in product(range(-4, 5), repeat=2):
    dv = bb * bb - 14 * bb * cc + 625 * cc * cc
    if dv != (bb - 7 * cc)**2 + 576 * cc * cc:
        ok = False
print("  d == (b-7c)^2 + 576c^2 on |b|,|c| <= 4 (81 pairs):", ok)
ok576 = all((bb * bb - 14 * bb * cc + 625 * cc * cc - (bb - 7 * cc)**2) % 576 == 0
            for (bb, cc) in product(range(-5, 6), repeat=2))
print("  d == (b-7c)^2 (mod 576) on |b|,|c| <= 5:", ok576)
vals = set((bb * bb - 14 * bb * cc + 625 * cc * cc) % 3
           for (bb, cc) in product(range(3), repeat=2))
zeros = [(bb, cc) for (bb, cc) in product(range(3), repeat=2)
         if (bb * bb - 14 * bb * cc + 625 * cc * cc) % 3 == 0]
print("  mod-3 value set:", sorted(vals), " zeros at:", zeros)
okc = all((bb * bb - 14 * bb * cc + 625 * cc * cc) % 3 == ((bb - cc)**2) % 3
          for (bb, cc) in product(range(3), repeat=2))
print("  d == (b-c)^2 (mod 3) on all 9 classes:", okc)
d612 = 612
print("  refutation 1: d(1,1) =", d612, " PARI factor:",
      pari("factor(%d)" % d612), " d mod 3 =", d612 % 3,
      " 625 mod 3 =", 625 % 3)
d57 = 1 - 5 + 7
print("  refutation 2: block (t,n)=(5,7), seed (1,1): d =", d57,
      " = 0 mod 3:", d57 % 3 == 0, " det block 7 mod 3 =", 7 % 3)
print("  square-law battery (PARI Mod, all q^2 classes):")
for (tv, nv, q) in [(14, 625, 3), (0, 7, 7), (3, 9, 3), (5, 7, 3),
                    (1, 13, 3), (1, 13, 17)]:
    inv2 = int(pari("Mod(2,%d)^-1" % q).lift())
    okq = all(int(pari("Mod(%d*%d - %d*%d*%d + %d*%d*%d,%d)" %
                       (bb, bb, tv, bb, cc, nv, cc, cc, q))) ==
              ((bb - tv * inv2 * cc) % q)**2 % q
              for (bb, cc) in product(range(q), repeat=2))
    print(f"    (t,n)=({tv},{nv}), q={q}: {okq}")
print("  sharpness: 612 mod 7 =", 612 % 7,
      " (QRs mod 7 = {1,2,4} -> non-square):", 612 % 7 not in (1, 2, 4))

print()
print("G-2 (PARI): Law 14.")
WORDS = [
    ("x", [1, 0]),
    ("x^2", [1, 0, 0]),
    ("x^3", [1, 0, 0, 0]),
    ("x^4", [1, 0, 0, 0, 0]),
    ("x^2+1", [1, 0, 1]),
    ("x^2+x+3", [1, 1, 3]),
    ("x^3-x", [1, 0, -1, 0]),
    ("x^2+14x+625", [1, 14, 625]),
    ("x^2+14x+626", [1, 14, 626]),
    ("x^3-11x^2+275x-15625", [1, -11, 275, -15625]),
    ("x^3-11x^2+275x-15623", [1, -11, 275, -15623]),
]
SEEDS = [(1, 1, 0), (2, 3, 5), (-3, 1, -2), (0, 1, 0), (1, 0, 1), (1, 1, 1)]
print("  identity det[s,Ws,W^2s] == scale*a*d at 6 seeds per word:")
for (label, coeffs) in WORDS:
    W = word_matrix_pari(coeffs)
    sc = scale_pari(coeffs)
    ok = True
    for (aa, bb, cc) in SEEDS:
        sv = M([[aa], [bb], [cc]])
        detv = int(pari.matdet(pari.matconcat([sv, W * sv, W * (W * sv)])))
        rhs = int(sc) * aa * (bb * bb - 14 * bb * cc + 625 * cc * cc)
        if detv != rhs:
            ok = False
            print("    MISMATCH", label, (aa, bb, cc), detv, rhs)
    print(f"    p = {label}: scale = {sc}  6/6 seed identities: {ok}")
print("  bad-radix census (PARI brute q^3 residues, q < 50):")
for (label, coeffs) in WORDS:
    W = word_matrix_pari(coeffs)
    sc = int(scale_pari(coeffs))
    bad = []
    for q in PRIMES:
        if pari_brute_count(W, q) == 0:
            bad.append(q)
    pred = list(PRIMES) if sc == 0 else [q for q in PRIMES if sc % q == 0]
    print(f"    p = {label}: scale = {sc}  bad = {bad}  == primes|scale: "
          f"{bad == pred}")
print("  degeneracy modes (PARI): scalar / block-collapse / non-degenerate:")
for (label, coeffs) in WORDS:
    W = word_matrix_pari(coeffs)
    isscalar = (int(W[0, 1]) == 0 and int(W[0, 2]) == 0 and int(W[1, 0]) == 0
                and int(W[2, 0]) == 0 and int(W[1, 2]) == 0
                and int(W[2, 1]) == 0 and int(W[0, 0]) == int(W[1, 1])
                and int(W[1, 1]) == int(W[2, 2]))
    isbc = (int(W[1, 0]) == 0 and int(W[2, 0]) == 0 and int(W[0, 1]) == 0
            and int(W[0, 2]) == 0 and int(W[1, 2]) == 0
            and int(W[2, 1]) == 0 and int(W[1, 1]) == int(W[2, 2]))
    mode = "scalar" if isscalar else ("block-collapse" if isbc else "non-degenerate")
    print(f"    p = {label}: {mode}")
print("  forced-wave prefix ranks (PARI matrank):")
W2 = word_matrix_pari([1, 0, 0])
Wbc = word_matrix_pari([1, 14, 626])
Wsc = word_matrix_pari([1, -11, 275, -15623])
print("    T^2 + witness (1,1,0):", forced_wave_ranks_pari(W2, [1, 1, 0]))
print("    T^2 + block seed (0,1,0):", forced_wave_ranks_pari(W2, [0, 1, 0]))
print("    block-collapse + mixed (1,1,0):", forced_wave_ranks_pari(Wbc, [1, 1, 0]))
print("    scalar 2I + mixed (1,1,0):", forced_wave_ranks_pari(Wsc, [1, 1, 0]))
print("  disc(charpoly W) prime sets (PARI poldisc + factor):")
for (label, coeffs) in WORDS:
    W = word_matrix_pari(coeffs)
    cpW = pari.charpoly(W, 'x')
    dW = pari("poldisc(%s)" % cpW)
    if int(dW) == 0:
        print(f"    p = {label}: disc = 0 (not squarefree; all radices bad)")
    else:
        fac = pari("factor(abs(%s))" % dW)
        prs = sorted(int(fac[i, 0]) for i in range(int(fac.nrows())))
        print(f"    p = {label}: disc primes = {prs}")

print()
print("G-3 (PARI): circulant/Moore identity.")
# (i) symbolic circulant determinant identity (PARI polynomials):
res = pari("d = matdet([aa_,r_,s_;s_,aa_,r_;r_,s_,aa_]) - (aa_^3 + r_^3 + s_^3 - 3*aa_*r_*s_)")
print("  matdet[[a,r,s],[s,a,r],[r,s,a]] - (a^3+r^3+s^3-3ars) =", res)
# (ii) exact integer check at perfect cubes m = mu^3:
for (av, bv, cv, muv) in [(2, 3, 5, 1), (1, -4, 2, 2), (-3, 1, 6, 3)]:
    mv = muv ** 3
    r_, s_ = muv * bv, muv**2 * cv
    circ = pari.matrix(3, 3, [av, r_, s_, s_, av, r_, r_, s_, av])
    dc = int(pari.matdet(circ))
    moore = av**3 + mv * bv**3 + mv**2 * cv**3 - 3 * mv * av * bv * cv
    print(f"  (a,b,c,mu)=({av},{bv},{cv},{muv}): circ det = {dc},"
          f" Moore(a,b,c,mu^3) = {moore}, equal: {dc == moore}")
