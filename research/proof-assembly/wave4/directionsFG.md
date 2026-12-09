# Wave 4 — Directions F & G (research agent, task 3-e-v2)

Source of truth: `hc-repo/GSTCardinalTernaryGeometryReturn.lean` (F) and
`hc-repo/GSTCMRankTwoKrylovDischarge.lean` + corpus grep (G).
Computation: `directionsFG_tolerance.py` → `directionsFG_tolerance_output.txt`
(exact `fractions.Fraction` arithmetic, 20 000 random primitive integer
functionals per d, exhaustive sweep of primitive ℓ ∈ {−2..2}^d, all
assertions passed).

---

## MISSION F — finiteHilbertTolerance: the exact condition and its sharpness

### F.1 The exact tolerance condition (extracted, lines 435–483)

```lean
theorem finiteHilbertTolerance (n : ℕ) (b : Module.Basis (Fin (n+1)) ℚ M)
    (U : Submodule ℚ M)
    (h : ∀ j, ∃ v ∈ U, ∀ i,
      |b.repr (b j - v) i| < 1 / (n+1 : ℚ)) : U = ⊤
```

* **Dimension**: `d = n+1` (`Fin (n+1)` coordinates; fiber `M` over ℚ).
* **Frame**: the basis vectors `b j`, `j : Fin d`.
* **Cube**: the *open* coordinate cube of radius `1/d` around each frame
  vector — per-coordinate, sup-norm, **strict** inequality
  `|b.repr (b j − v) i| < 1/d` for **all** `i`, simultaneously for **every** `j`,
  with the witness `v` required to lie **in** `U`.
* **Proof engine**: separating functional `ℓ` (Hodge atomic annihilator) with
  `j` = argmax of `|ℓ (b k)|`; triangle inequality gives
  `|ℓ (b j)| ≤ Σ_k |y_k| |ℓ (b k)| < d · (1/d) · |ℓ (b j)|`.
* **Consumption** (`originalX_sources_of_finite_hilbert_tolerance`, lines
  490–534): rational packets `v a = Σ a_i • b i` inside the cube are sources;
  a countable union of negligible world-sets keeps one packet non-negligible;
  `returnLaw` promotes it into `AlgebraicHodgeSubspace`; the tolerance lemma
  then forces the algebraic subspace to be `⊤`.

### F.2 Sharp constant per d — computed (and proved)

For a primitive integer functional `ℓ` with `U ⊆ ker ℓ` (exists for every
proper `U ⊆ ℚ^d`), **exact identity**
`dist_∞(e_j, ker ℓ) = |ℓ_j| / ‖ℓ‖₁` (witness `y_i = ℓ_j·sgn(ℓ_i)/‖ℓ‖_1`),
hence `max_j dist_∞(e_j, U) ≥ max_j |ℓ_j|/‖ℓ‖₁ ≥ 1/d` by pigeonhole
(max ≥ mean). Equality iff `|ℓ_1| = … = |ℓ_d|` (balanced functionals —
exactly the 2^(d−1) sign vectors, confirmed by exhaustive sweep).

| d | sharp window τ(d) (sup, NOT attained) | closed 1/d fails? | extremal proper U | witness deviation | is < 1/2 sufficient? |
|---|---|---|---|---|---|
| 2 | **1/2** | yes (span{(1,1)}, v=(½,½)) | `span{(1,1)} = {x+y=0}` | exactly 1/2 | **YES** (= 1/d) |
| 3 | **1/3** | yes | `{Σx_i = 0}`, `v_j = e_j − ⅓·𝟙` | exactly 1/3 | **NO** (1/3 < 1/2) |
| 4 | **1/4** | yes | `{Σx_i = 0}`, `v_j = e_j − ¼·𝟙` | exactly 1/4 | **NO** (1/4 < 1/2) |
| 5 | **1/5** | yes | `{Σx_i = 0}`, `v_j = e_j − ⅕·𝟙` | exactly 1/5 | **NO** (1/5 < 1/2) |

Counterexample shape (universal): **`U = {x ∈ ℚ^d : Σ_i x_i = 0}`** with
**`v_j = e_j − (1/d)·(1,…,1) ∈ U`**; every coordinate deviation is exactly
`1/d`. Verified in exact arithmetic; for `d ≥ 3` all these sources sit
*strictly inside* the 1/2 rounding window while `U` is proper.

**Verdict on 1/2:** `< 1/2` forces span **only for d = 2** (where it *is*
1/d — the lemma as stated). For every `d ≥ 3` it **fails**: the sum-zero
hyperplane has all sources within `1/d ≤ 1/3 < 1/2`. The inequality is also
sharp in *strictness*: the closed window `≤ 1/d` already fails at every d.
**Integer-lattice rounding is NOT a source factory for d ≥ 3** — rounding
each source coordinate-wise within 1/2 lands on the frame `e_j`, but the
frame need not lie in (or span anything about) the source submodule: `U` is
not closed under rounding.

### F.3 The provable widened lemma (ℓ¹ gauge, dimension-free, sharp)

The argmax step of the existing proof tolerates a **different, strictly
weaker hypothesis**: bound the *total* deviation per frame vector instead of
the per-coordinate one.

```lean
/-- ℓ¹-widened finite Hilbert tolerance: per-frame-vector TOTAL coordinate
deviation < 1 (dimension-free) forces complete native span. Sharp: for any
proper U and any integer ℓ vanishing on U, the heavy coordinate j* of ℓ has
ℓ¹-distance exactly 1 (already attained by v = 0). -/
theorem finiteHilbertTolerance_l1 (n : ℕ) (b : Module.Basis (Fin (n+1)) ℚ M)
    (U : Submodule ℚ M)
    (h : ∀ j, ∃ v ∈ U, ∑ i, |b.repr (b j - v) i| < 1) : U = ⊤ := by
  -- identical skeleton: separating ℓ, y := b j - v, hy : ℓ y = ℓ (b j);
  -- replace the per-coordinate `hlt`/`hs` by
  --   |b.repr y k * ℓ (b k)| ≤ |b.repr y k| * |ℓ (b j)|   (hmax k)
  -- and sum: ∑ k |…| ≤ |ℓ (b j)| * ∑ k |b.repr y k| < |ℓ (b j)| * 1,
  -- contradicting Finset.abs_sum_le_sum_abs at hy. (~10-line diff.)
```

* **Why it is strictly wider**: `max_i |y_i| < 1/d ⟹ Σ_i |y_i| < 1`, but not
  conversely — a source may violate a *single* coordinate by up to just
  under 1 (e.g. d = 5, deviations (0.9, 0.02, 0.02, 0.02, 0.02)) and still
  force span.
* **Why it is sharp**: for every proper `U` and primitive `ℓ ⊥ U`,
  `dist_ℓ1(e_j, ker ℓ) = |ℓ_j| / max_k |ℓ_k|`, which equals **exactly 1**
  at the heavy coordinate `j*` (attained by `v = 0`); so the window cannot
  be pushed to `≥ 1` at any dimension. Verified on all probes.
* **Rounding moral**: coordinate-wise rounding of a d-dimensional source
  spends ℓ¹-budget up to `d/2`, which exceeds 1 for `d ≥ 3`; the ℓ¹ lemma
  quantifies exactly how much non-rounding slack a source may carry.

### F.4 Sharpness proof sketch (write-up grade, no computation needed)

Any proper `U ⊊ ℚ^d` admits `0 ≠ ℓ ∈ ℤ^d` primitive with `U ⊆ ker ℓ`. For
each `j`, any `v ∈ U` has `y := e_j − v` with `ℓ(y) = ℓ_j`, so
`|ℓ_j| ≤ max_i |y_i| · ‖ℓ‖₁` ⟹ `max_i |y_i| ≥ |ℓ_j|/‖ℓ‖₁`; taking `j` =
argmax `|ℓ_j|` and pigeonhole gives `≥ 1/d`. The balanced functional
`ℓ = (1,…,1)` attains the bound exactly with `v_j = e_j − 𝟙/d`. Hence the
uniform guarantee holds **iff** the window is `< 1/d` (strict), and `1/d`
is the exact infimum of achievable maximal deviations over proper
subspaces. ∎

---

## MISSION G — single-letter Krylov: rank-r generalization status

### G.1 Corpus status: NOT stated anywhere

* `isKrylovCyclic_of_rank_two_CM_word` lives at
  `GSTCMRankTwoKrylovDischarge.lean:163` (used at :289, checked :367/:376).
* Rank-2 engine: pointwise CM identity
  `T(Tz) − 2a·Tz + (a²+b²)z = 0` (`b ≠ 0`) ⟹ no rational eigenline
  (`imaginary_quadratic_CM_no_rational_eigenline`,
  `GSTCMQuadraticNativeRankForcing.lean:61`) ⟹ the first two orbit vectors
  `hodgeOrbit 0, hodgeOrbit 1` are independent ⟹
  `hLI.span_eq_top_of_card_eq_finrank'` with `finrank = 2` ⟹ `IsKrylovCyclic`
  (`span ℚ (range hodgeOrbit) = ⊤`, defined at
  `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123`).
* Greps across all 1074 corpus modules (`.lean` only): **zero** hits for
  `aeval` × (`LinearIndependent` | `Krylov`), zero for `IsCoprime`/`bezout`
  × Krylov, zero for `LinearIndependent ℚ (fun i : Fin _ => _ ^ _)` power
  families. All `aeval` uses are `MvPolynomial` quadric-chart plumbing.
  `minpoly` appears only in comments (Rounds 38/39). **Conclusion: the
  rank-r version does not exist in the corpus; the eigenline elimination is
  intrinsically rank-2 (it only kills degree-1 factors).**

### G.2 The spec (15-line lemma, D7 cross-check)

```lean
open Polynomial

/-- **RANK-r KRYLOV INDEPENDENCE (single letter, irreducible annihilator).**
One endomorphism `T` annihilated by an irreducible degree-`r` polynomial,
with a nonzero seed `v`, has `v, T v, …, T ^ (r-1) v` linearly independent.
No finrank hypothesis is needed for independence. -/
theorem linearIndependent_krylov_of_irreducible_annihilator
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Module.End ℚ W) {r : ℕ} (hr : 0 < r)
    (p : Polynomial ℚ) (hp : p.Irreducible) (hdeg : p.natDegree = r)
    (hann : aeval T p = 0) (v : W) (hv : v ≠ 0) :
    LinearIndependent ℚ (fun i : Fin r => (T ^ (i : ℕ)) v) := by
  -- (1) Ann(v) := {f | (aeval T f) v = 0} is an ideal of ℚ[X]:
  --     map_mul : (aeval T (f * g)) v = (aeval T f) ((aeval T g) v).
  -- (2) Contrapositive via Fintype.linearIndependent_iff: a relation gives
  --     q := ∑ i, c i * X ^ i with q ≠ 0, q.natDegree < r, (aeval T q) v = 0.
  -- (3) p ∤ q (degree: natDegree_le_of_dvd vs. hdeg), so
  --     hcop : IsCoprime p q := (irreducible_coprime_iff_not_dvd hp).mpr hnd
  --     (ℚ[X] is a EuclideanDomain; fallback: EuclideanDomain gcd route).
  -- (4) Bézout ⟨u, w⟩ : p * u + q * w = 1 (hcop.bezout). Apply aeval T at v:
  --     v = (aeval T 1) v = (aeval T p) ((aeval T u) v)
  --       + (aeval T q) ((aeval T w) v) = 0 + 0 = 0 — contradicts hv. ∎

/-- Cyclicity form for the D7 discharge: r independent vectors in an
r-dimensional fiber span — the corpus's own closing move. -/
theorem isKrylovCyclic_of_irreducible_annihilator_word
    {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (T : Module.End ℚ W) {r : ℕ} (hr : 0 < r)
    (p : Polynomial ℚ) (hp : p.Irreducible) (hdeg : p.natDegree = r)
    (hann : aeval T p = 0) (hrank : Module.finrank ℚ W = r)
    (v : W) (hv : v ≠ 0) :
    Submodule.span ℚ (Set.range fun i : Fin r => (T ^ (i : ℕ)) v) = ⊤ :=
  (linearIndependent_krylov_of_irreducible_annihilator T hr hp hdeg hann v hv)
    .span_eq_top_of_card_eq_finrank' (by simpa [hrank])
```

**Bridges D7 will need** (both routine):

1. *Pointwise ⟹ operator*: from
   `hMin : ∀ z, T (T z) − (2*a) • T z + (a^2+b^2) • z = 0` conclude
   `aeval T (X ^ 2 - C (2*a) * X + C (a^2+b^2)) = 0` by `funext` +
   `aeval_def`/`aeval_monomial` simp expansion.
2. *CM irreducibility*: `b ≠ 0` ⟹ `Irreducible (X ^ 2 - C (2*a) * X +
   C (a^2+b^2))` over ℚ (no rational root: `(c-a)^2 + b^2 > 0` — the same
   `nlinarith [sq_nonneg (c-a)]` shape as
   `imaginary_quadratic_CM_no_rational_eigenline`; for quadratics
   no-root ⟺ irreducible).

**Subsumption check (cross-check for D7):** the eigenline theorem and CM
irreducibility are the *same fact* — a rational eigenvalue would exhibit a
degree-1 factor of `p`. Hence
`isKrylovCyclic_of_rank_two_CM_word` is exactly the `r = 2` instance of the
spec above (with `p` the CM quadratic), and the Bézout step is the
rank-free replacement for the eigenline elimination. Caveats to respect:
`hp` irreducibility is essential (for `p = (X - 1)^2`, `T = id` kills the
orbit at step 2); independence alone already forces `finrank ≥ r`, so
`hrank : finrank = r` is the consistency case, needed only for the span
conclusion; `hr : 0 < r` is free since irreducibles over a field are
non-constant.
