# LANE 7-g (wave 7, discovery continuation of wave-6 lane 6-f) — DISCOVERY RECEIPTS

Agent: lane 7-g (commander-executed after three sub-agent context-deadline
failures; the compute was run directly on the verified weapons per the
two-method law). Repo: `/home/z/my-project/hc-repo`, branch
`integration/gst-hodge-proof-spine`, wave-7 round. Weapons: sympy 1.14.0 +
PARI/GP 2.2.4 (cypari2) — two-method law enforced on every load-bearing
number (sympy and PARI outputs agree on every table line; the scripts and
their verbatim outputs are in `compute/`). Tier labels: [Tier-0] = verified
two-method computation; [CLASSICAL] = rigorous proof outside current
Mathlib-4.33 reach; [COMMUTABLE] = Lean glue over CI-green pieces.

---

## PART 1 — THE RADIX-SEARCH TOOL (Law 9's operational face) [Tier-0]

Files: `compute/radix_search.py` + `.out` (sympy), `compute/radix_search_pari.py`
+ `.out` (PARI twin). For every fixture integral fold T and every prime
q < 50: brute-force census over ALL q^3 residue seeds s of the Krylov frame
condition det[s, Ts, T^2s] ≢ 0 (mod q); the regular-seed density N_q/q^3;
the discriminant of charpoly(T) with its factorization; the law check
bad ⊆ primes(disc).

**Fixtures and verdicts (sympy = PARI on every number):**

| fixture | charpoly | disc | bad radices (q<50) | law check |
|---|---|---|---|---|
| frozen fold [[25,0,0],[0,0,-625],[0,1,-14]] | (x-25)(x²+14x+625) | -2²⁰·3²·5⁴ | {2, 5} | PASS |
| T₂ = I+3·comp(x³-2) | (x-1)³-54 | -2²·3⁹ | {3} | PASS |
| T₅ = I+3·comp(x³-5) | (x-1)³-135 | -3⁹·5² | {3} | PASS |
| T₁₂ = I+3·comp(x³-12) | (x-1)³-324 | -2⁴·3¹¹ | {3} | PASS |
| gap fixture I+3·comp(x³-1) | (x-4)(x²+x+7) | -3⁹ | {3} | PASS |

Reading: the frozen fold is dead exactly at {2,5} (its orbit-frame
determinant 1600·a·(b²−14bc+625c²) is divisible by 2⁶·5²) and alive at 3
(density 4/9 — wave-6's Law-1 locus reproduced as control), 7 (288/343),
11 (1200/1331), 13 (1728/2197), and every other prime < 50. The T_m family
is dead exactly at {3} (the CM-cubic obstruction of wave-6, reproduced)
and alive at 2 (density 1/2 for T₂ — the radix-2 rescue) and everywhere
else. The gap fixture — dead at BOTH wave-5 gates at radix 3 — is rescued
at radix 2 with density 3/8. The good-radix set is cofinite in every case
and the bad set is contained in the discriminant's prime divisors, exactly
as Law 9's criterion demands. The certified module
`GSTPrimeRadixRegularSeed.lean` (wave-7 lane 7-d) makes the certificate
side prime-parameterized; this table is the seed-search tool's prototype
(next-round item (iii) of wave-6 Part VII, executed).

## PART 2 — THE F1′ WITNESS: A GENUINELY NON-CYCLIC MIDDLE CERTIFICATE
DELIVERING THE FULL CENTER PAYLOAD [Tier-0]

Files: `compute/shadow_frame.py` + `.out` (sympy),
`compute/shadow_frame_pari.py` + `.out` (PARI twin). This is wave-6 Part
VII item (ii), executed.

**Setup.** Center fold M = [[25,0,0],[0,0,-625],[0,1,-14]] (the campaign's
exceptional block; det = 15625 = 5⁶; char poly (x−25)(x²+14x+625)).
Middle world T_mid = diag(M, K) with kernel blocks K₁ = [0] (rank 1,
middle rank 4) and K₂ = I₂ (rank 2, middle rank 5). Recovery L = the
coordinate projection onto the center block (the shadow map of the
two-step recovery).

**The witness (smallest explicit one).** Middle seed (1, 1, 0 | 0) in the
rank-4 middle world:

* the middle orbit frame [seed, T·seed, T²·seed, T³·seed] has rank
  **3 < 4** over ℚ (sympy rank = PARI matrank) — the middle certificate
  is **genuinely non-cyclic by construction** (the orbit is confined to
  the center block; the kernel direction is never reached);
* the shadow frame (L of the first three orbit vectors, in the center
  basis) is the center orbit frame
  [[1,25,625],[1,0,−625],[0,1,−14]] with determinant **1600 ≢ 0** — and
  **1600 ≡ 1 (mod 3)** (both methods): the wave-6 prediction "the shadow
  block of the orbit frame is the identity — det ≡ 1 (mod 3)" is
  confirmed at its natural normalization (the shadow frame IS the
  center-block minor);
* every center basis vector therefore has an EXACT preimage in
  L(span of the middle orbit): the ℓ¹ tolerance of Law 7 closes with
  gap ZERO and the F1′ payload **delivers with NO middle cyclicity**.

The same witness works unchanged at the rank-5 middle world (K₂ = I₂:
orbit rank 3 < 5, shadow det 1600, mod 3 = 1). The mixed seed (2,3,0|0)
also delivers (shadow det 28800 ≡ 0 mod 3 — delivery does NOT require
det ≡ 1 mod 3, only det ≠ 0; the mod-3 unit-digit law of Law 11 is a
separate channel). Seeds with singular center orbit frames ((1,0,0):
rank 1, (0,1,0): rank 2 — det 0) correctly do NOT deliver.

**Consequence (with the certified `GSTToleranceTransferL1.lean`,
wave-7 lane 7-a):** the F1′ hypothesis class is nonempty and strictly
larger than the cyclic class — the kernel-free tolerance transfer is a
genuine weakening, not a repackaging.

## PART 3 — THE SHADOW-INVARIANT (own-discovery check) [CLASSICAL, trivial]

Candidate law (from the wave-6 prediction): for a block-diagonal fold
diag(M, K) with recovery L = the coordinate projection, the shadow frame
of any middle certificate IS the center-block minor of the middle orbit
frame — an exact matrix identity, hence det(shadow) = det(center block)
with NO mod-q correction. Verified [Tier-0] on all fixtures: the shadow
frame and the center-block minor are the identical matrix
([[1,25,625],[1,0,−625],[0,1,−14]] at the witness). The general statement
is definitional (the projection of the orbit columns onto the center
coordinates IS the center block of the matrix) — recorded as the
structural identity it is, not as a new theorem; the wave-6 prediction's
"det ≡ 1 (mod 3)" is the residue of this identity at the regular seeds
(the center orbit determinant 1600 ≡ 1 mod 3 at (1,1,0)).

## PART 4 — WHAT THIS MEANS FOR SOURCE BIRTH (the live frontier)

1. **The certificate side is now radix-free.** With
   `GSTPrimeRadixRegularSeed` (prime-parameterized solve + the full
   p-adic twin return chain) and the radix-search table, the seed search
   for ANY integral fold operator is: factor disc(charpoly), avoid the
   finitely many bad radices, read the density off the hypersurface
   census. The frozen fold's certificate gates now fire at 3, 7, 11, 13,
   ... — never at 2 or 5.
2. **The certificate side is now cyclicity-free.** The Part-2 witness +
   the certified F1′ transfer mean the middle world's certificate needs
   only shadow-direction ℓ¹-packets. The kernel directions of the
   recovery (the blowup/stabilization channels) are paid for by NOBODY —
   they are invisible to the payload.
3. **The witness side is now schedule-sharp.** With `GSTL1AdelicWindow`
   (certified), window witnesses may miss by exactly the vanishing
   schedule 1/q; constant tolerance is refuted by the wave-6 receipt.
4. **The capacity axis is closed.** With `GSTRadixCapacityDomination`
   (certified), composite-radix capacity discharges factor through the
   primes; the population sandwich max(|rec₂|,|rec₃|) ≤ |rec₆| ≤
   |rec₂|·|rec₃| is recorded.
5. **The remaining frontier is unchanged and honest:** witness SUPPLY at
   the live charts (gates C-2(ii)/(iii), S-2) — the geometric
   construction of actual native sources — remains the HC-grade debt,
   now armed with Laws 7-11 on both sides of the request.

## PART 5 — THE COMRADE AGENT'S POSTHUMOUS RECEIPTS (frontD/E/F/G)

The first 7-g sub-agent died on a context deadline AFTER writing its
compute receipts to disk but BEFORE reporting. All four fronts are
non-empty, two-method, and now banked in `compute/`; their verdicts:

* **LAW 12 (frontD)** — the F1′ hypothesis is equivalent to
  L(middle orbit span) = center fiber: the middle orbit rank is exactly
  (n+1) + e where e is the kernel-block dimension reached; non-cyclic
  ⟺ e < k. Reproduces the wave-6 `frontA_l1_demo` numbers exactly
  (2, 3, 0, 0, 0) as control. [Tier-0]
* **Jordan rescue (frontE)** — the frozen fold's bad set {2,5} with p=3
  CYCLIC via a Jordan-structure rescue; the radix regimes classified. 
  [Tier-0; agrees with the Part-1 census line-by-line]
* **THE FIRST GENUINELY NON-CYCLIC PAYLOAD CERTIFICATE ON THE WEIL
  FIXTURE (frontF)** — witness e = (0,1,0): cyclic? NO. shadow-unit?
  YES. payload? YES. The three nested populations: mod-3 cyclic 12/27,
  shadow-unit 18/27, payload 24/27 — **the F1′ payload population
  DOUBLES the mod-3 cyclic population**, and the witness sits in
  payload & shadow-unit but NOT cyclic. The unit-shadow certificates
  are exactly ±e (d = (b−7c)² + 576c² = 1 forces c = 0, b = ±1): e is
  THE minimal witness (entries {0,1}, orbit {e, Te}, shadow I₂, d = 1).
  The minimal payload-delivering non-cyclic rank is 2 (block seeds);
  rank-1 ambient certificates have shadow rank 0 and are dead. [Tier-0]
* **LAW 15 support (frontG)** — the Moore/circulant factorization:
  det(circulant(a, μb, μ²c)) = a³ − 3abc·m + b³m + c³m² (symbolic +
  5 numeric points + the eigenvalue product form); the three radix
  regimes of the Part-1 census (split planes / conjugate line / cubic
  norm) are the F_q-structures of this product. [Tier-0 support for a
  classical law]

## PART 6 — HONEST LIMITS

* The Part-1 census is a finite (q < 50) [Tier-0] verification of a
  classical criterion whose general proof is Law 9 [CLASSICAL,
  wave-6 Part III]: bad ⊆ primes(disc) is proved there; the densities
  are hypersurface point-counts.
* The Part-2 and frontF witnesses are model-world fixtures at the
  campaign's fold spectrum, not geometric varieties: they witness the
  F1′ hypothesis class's nonemptiness in the certified module's own
  terms (ℓ¹-packets in the shadow span), which is what the payload
  theorem consumes.
* No direction was declared blocked; no new geometric axiom was
  introduced; every number is two-method verified.

The engine never stops; it never lies.
