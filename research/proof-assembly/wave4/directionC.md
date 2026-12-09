# Wave 4 / Task 3-c-v2 — Direction C: Population Doubling (DOUBTER, retry)

**Claim under test:** "the radix-label population at least doubles each generation
(R_{n+1} ≥ 2 R_n); this would push |D_q(U)| past q^{d-1} in ≤ d·log₂(q) generations
and discharge every capacity criterion."

**Verdict: the claim FAILS.** Unconditional doubling is false in every faithful
reading of the radix-label successor — the first failure is at **generation 1**
(generation 0 for seeds divisible by q), in **every dimension d = 2..6**, for
**every radix q ∈ {2,3,6}**. In the one reading where doubling-through-crossing
can hold (SPAN / CLOSURE), it is **logically equivalent to IsKrylovCyclic**, so
using it to discharge capacity is **circular** (the corpus theorem
`strictPermanent_cyclic_iff_prime_capacity` is an iff: capacity ⟺ cyclicity).

Artifacts: `directionC.py` (v2 script; v1 crashed on a NameError in
`span_elements` before PART 2 completed — fixed, plus two more v1 latent bugs:
non-integral waves in the GEN reading, wrong polynomial degree in PART 4's F6
branch), `directionC_output.txt` (full run: **14,151 checks, 0 failures, 126.8s**).

---

## 1. Model (from wave2_2g stage2/stage3, reproduced green)

Fiber M = ℚ^d, basis b = standard, integer operator T (PreservesCarry),
seed z ∈ ℤ^d, forcedWave w₀=0, w₁=z, w_{n+2} = T w_{n+1} + w_n + z
(GSTPermanentGeometryReserve.lean:770-773). Labels live in (ℤ/q)^d;
capacity threshold is q^{d-1} (Lean: fiber rank n+1 = d, test q^n < |D_q|).
Stage2 reproduction: 35/35 instances, capacity ⟺ cyclicity, |D_q(U)| = q^{dim U}
(saturation, PARI = sympy = brute). Stage3 reproduction: covering ⇒ cyclic
(0 counterexamples); cyclic ⇏ covering (z = 3e₁: 1 visited label vs
|nativeResidueSpace| = 3^d).

Three faithful population readings of "iterate the radix-label successor"
(successor on pair states (a,b) = (w_{n+1}, w_n) ↦ (Ta + b + z, a) mod q):

* **TRAJ** (digit-chain reading, Reserve:1127-1173): P_n = labels *visited*
  by the folded wave; single seed z.
* **MSEED**: union of m simultaneous seed trajectories ("minimal label sets":
  {0, z}, {e_1, e_2}, units).
* **CLOSURE** (steelman set-folding): S₀ = {0, z}, S_{n+1} = S_n ∪ {Ta + b + z}.
* **SPAN** (capacity reading, GeometryReturn:345): R_k = |D_q(U_k)|,
  U_k = wavePrefixSpan (k+1) — counted two ways (PARI matkerint + pure-python
  HNF/Fₚ elimination) every generation, plus definitional q^r enumeration.

## 2. Headline table — first generation with R_{n+1} < 2·R_n (and crossing)

| d | TRAJ ff (all ops/seeds/q) | MSEED ff (all m) | CLOSURE ff (cyclic T, z=e₁, q=2) | CLOSURE ff (cyclic T, z=2e₁, q=2) | SPAN ff (T=I, z=e₁) | SPAN crossing (cyclic T) |
|---|---|---|---|---|---|---|
| 2 | 0/1 | ≤1 | 1 (= crossing gen) | **0** | 1 | 2 |
| 3 | 0/1 | ≤1 | 2 (= crossing gen) | **0** | 1 | 3 |
| 4 | 0/1 | ≤1 | 3 (= crossing gen) | **0** | 1 | 4 |
| 5 | 0/1 | ≤1 | 4 (= crossing gen) | **0** | 1 | 5 |
| 6 | 0/1 | ≤1 | 5 (= crossing gen) | **0** | 1 | 6 |

* **TRAJ: refuted outright.** The successor is a *function* on pair states, so
  R_{n+1} ≤ R_n + 1; with R₁ = 2 one gets R₂ ≤ 3 < 4. Doubling dies at
  generation 1 for every live seed (generation 0 when z ≡ 0 mod q) — verified
  on 6 operators × 7 adversarial seeds × q ∈ {2,3,6} × d = 2..6 (630 walks).
* **MSEED: refuted for every m.** m′ live walks add ≤ m′ labels/generation
  while R₁ = m′+1, so R₂ ≤ 2m′+1 < 2m′+2 = 2R₁ (verified m = 1, 2, d, with
  colliding/dead seeds, q ∈ {2,6}).
* **CLOSURE: seed-fragile.** At q=2 the closed form R_n = 2^min(n+1, r₂) holds
  *exactly* on all 210 checked instances (r₂ = mod-2 Krylov length). Doubling
  through the crossing holds **iff r_q = d**. **Break:** the Q-cyclic
  certificate (companion(x³−x−1), z = 2e₁, q = 2) — dim U = 3, capacity fires
  at gen 3 — has a *dead* label population (R ≡ 1, first fail gen 0). Same at
  q = 3 with z = 3e₁. Non-cyclic operators (I, 2I, 0, diag, shift): first
  fail gen 0, never cross.
* **SPAN: R_k = q^{min(k,r)}** (closed form verified on 48 family rows + 250
  random instances, every generation, two methods). Doubling fails first at
  generation r; adversarial non-cyclic (T=I, z=e₁) fails at gen 1 in every d.
  Doubling-to-crossing ⟺ r = d ⟺ cyclicity ⟺ R_d > q^{d-1} (equivalence
  chain asserted on all 298 rows).

## 3. Does the population EVER cross q^{d-1} within ≤ 2d generations?

* **TRAJ (single seed):** the +1 law caps R at 2d+1 labels, so crossing needs
  q^{d-1} < 2d+1 — arithmetically impossible for q=6 (all d ≥ 2), q=3 (d ≥ 3),
  q=2 (d ≥ 5). **Exhaustive search over all (T, z) mod q** (chunked ≤ 501 per
  block) for the four feasible corners: (d=2,q=2): 24/64 crossers; (2,3):
  432/729; (3,2): 1008/4096; (4,2): 60480/1048576 (crossing needs all 9 labels
  of the 9-step walk distinct — and it happens). **Every single crosser is
  Q-cyclic** (verified; also a theorem: visited labels ⊆ D_q(U), so crossing
  forces |D_q(U)| > q^{d-1} ⇒ dim U = d). Under the claim's *own* budget
  (d·log₂q generations, cap d·log₂q+1 labels) crossing is possible **only at
  d=2**: the population route can never discharge a d ≥ 3 certificate.
* **SPAN:** crosses at generation exactly d (≤ 2d) **iff** (T, z) is cyclic —
  i.e. iff the conclusion already holds.
* **CLOSURE:** crosses (at gen d−1 for q ∈ {2,3}, gen d for q=6, d=3) iff the
  mod-q Krylov length r_q = d; a Q-cyclic certificate with q-divisible seed
  never crosses (§2 break).

**Mixed radix 6 vs coprime 2+3 separately:** the radix-6 TRAJ population is
*not* the product of the radix-2 and radix-3 populations (one coupled walk;
R⁶_n < R²_n·R³_n at every generation n ≥ 1) — no free mixing. Per-generation
CRT pairing is exact (each 6-label is its (2,3)-pair), closure limits are
multiplicative on the tested instances, and there is **zero acceleration**:
first-fail generation identical (0/1) at q = 2, 3, 6; SPAN crossing generation
= d for every q (Part 4: |D₂|·|D₃| = |D₆| re-verified per generation).

## 4. The lemma that would prove doubling — and why it is the conclusion

> **FOLD-INJECTIVITY (true, verified).** For saturated lattices L ⊊ L′ ⊆ ℤ^d
> with rank L′ = rank L + 1, the fold map
> φ: D_q(L) × ℤ/q → D_q(L′), (a, c) ↦ a + c·ν (ν = label of a fresh saturated
> direction) is a bijection; hence |D_q(L′)| = q·|D_q(L)| ≥ 2|D_q(L)|.
> (Wave-2 2-h Exp A/E; here: the q=2 closed form R_n = 2^min(n+1,r₂), all 210
> instances, plus per-generation PARI = python = definitional counts.)

This lemma is *conditional on a fresh direction existing*. The missing
ingredient is the **FRESHNESS LEMMA**: w_{k+1} ∉ span_ℚ(w₀,…,w_k) for all
k < d. By `forcedWave_span_eq_orbit` (Reserve:777) and `wavePrefixSpan`
(Reserve:838-849, 858-924), span(wave prefix) = span{T^k z}, so freshness for
all k < d **is exactly IsKrylovCyclic** of the certificate. In the TRAJ
reading the analogous "successor injective on label sets" lemma is not merely
unproven but **refuted** (the successor is a function: +1 law). So no reading
yields doubling without proving cyclicity first.

## 5. Circularity vs `strictPermanent_cyclic_iff_prime_capacity`

Exact statement (GSTCardinalTernaryGeometryReturn.lean:317-326, read at source):

```
theorem strictPermanent_cyclic_iff_prime_capacity (n q : ℕ) [Fact (Nat.Prime q)]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p)) :
    C.IsKrylovCyclic ↔
      q^n < Nat.card (nativeRadixSpace q b
        (Submodule.span ℚ (Set.range
          (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))))
```

proved by `rw [← native_top_iff_prime_capacity q b, forcedWave_span_eq_orbit]`,
with the engine `prime_capacity` (MixedRadix:165): U proper ⇒ |D_q(U)| ≤ q^n.
Combined with the saturation law |D_q(U)| = q^{dim U} (wave-2, stage2), the
capacity condition **is** "dim U = d" in cardinal dress:

  population crosses q^{d-1}  ⟺  |D_q(U)| > q^{d-1}  ⟺  dim U = d  ⟺  IsKrylovCyclic.

Therefore the doubling claim, insofar as it is true (SPAN/CLOSURE readings,
q-regular seeds), is **equivalent** to the conclusion it purports to discharge:
assuming the population grows to the capacity threshold assumes cyclicity.
A *verified* crossing witness is a legitimate (stronger) cyclicity certificate
— but §3 shows it needs ≥ q^{d-1}+1 successor iterations, i.e. it is viable
only at d = 2 and never for the d ≥ 3 certificates the corpus targets.
Corpus grep: no doubling/monotonicity/freshness-for-radix-populations lemma
exists anywhere in GSTCardinal*/Reserve (the only "fresh" hits are unrelated
source-class/word-detector theorems).

## 6. Bottom line for the farm

1. Kill the doubling claim as stated (first fail (d=2, gen=1) TRAJ; (d, gen=r)
   SPAN for any non-cyclic instance; gen 0 for divisible seeds even when
   Q-cyclic).
2. If a population argument is still wanted, the honest restatement is the
   equivalence "doubling-to-crossing ⟺ cyclicity" — a reformulation, not a
   proof route.
3. The only non-circular population fact: an *explicit* crossing witness
   (iterate successor, count > q^{d-1} distinct labels) implies cyclicity —
   but requires q^{d-1}+1 iterations, so it is d=2-only and never needed there.

Reproduction: `python directionC.py` (≈2 min; Parts 0-1 re-run wave2_2g
stage2/stage3; two-method law throughout; sweep blocks ≤ 501 instances).
