import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTProjectiveOverC
import GSTQuadricWorldCarrier

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# STRIKE 127, F2c — THE QUADRIC SMOOTHNESS (the chart-equivalence kill)

THE F2c GATE of the genuine quadric world carrier (the front named by
STRIKE 126, run 46808461886 at b66f6b91): the structure morphism of the
split-quadric world is SMOOTH over `Spec ℂ`, at every dimension `m`.

THE ARCHITECTURE — the exact transposition of the CI-green finite-line
smoothness module (`GSTFiniteLineSmoothness.lean`, wave 2.3) from the
cross-monomial quotient to the split-quadric quotient, with ONE new
mathematical mechanism (the reflection partner):

* the chart ring `Away (quadGrading m) (q (X j))` is a POLYNOMIAL
  ALGEBRA — but in the `2m` FREE variables, not one: on the chart
  `D₊(X j)` the quadric equation degenerates to a LINEAR equation in
  the partner variable `X (quadPartner m j)` with unit coefficient
  `q (X j)`, so the partner ratio `q (X j') / q (X j)` is a POLYNOMIAL
  (the negative sum of the free pair-products) in the free ratios
  `q (X a) / q (X j)`;

* SURJECTIVITY of the chart map rides the homogeneous evaluation (the
  Finsupp/per-monomial induction, ported verbatim) composed with the
  block identity — the three-way trichotomy (`j` reads `1`, the
  partner reads the negative pair-sum polynomial, a free variable
  reads itself);

* INJECTIVITY rides the `Localization.awayLift` retraction of the
  block projection's quotient descent (the unit witness: the
  projection reads `q (X j)` as `1`), whose polynomial induction only
  ever meets the FREE variables — the retraction reads `q (X a) /
  q (X j)` back as `X ⟨a⟩`;

* the cascade: source-locality at the variable cover
  (`Proj.iSup_basicOpen_eq_top'`), the per-chart `basicOpenIsoSpec`
  retype, the chart square, `HasRingHomProperty.Spec_iff`, and the
  chart ring hom's smoothness (`Algebra.Smooth.of_equiv`).

THE NEW MECHANISM (vs. the finite line): `quadPartner m j = ⟨2m+1-j⟩`
is the REFLECTION involution (the quadric form pairs `X i · X (2m+1-i)`),
and the partner-case identity of the block trichotomy is the core
relation
  `q (X j') / q (X j) = -(chartMap (pair sum))`
proved by the away-fraction arithmetic: the degree lift
(`mk 1 x = mk 1 x * mk 1 f = mk 2 (x * f)`, `mk 1 f = 1` by
`mk_self_frac`) plus the quotient-level sum split of the quadric form
(the `i₀`-term is the `(j, j')` pair, the rest are the free pairs) and
the form's annihilation in the quotient — finished through the
localization `val` (the dependent-membership rewrite is impossible
inside `Away.mk`, the val route bypasses it).

When this module lands, the quadric world is a
`SmoothProjectiveComplexScheme` (`GSTQuadricWorld.lean`, this same
strike) — and the remaining front is F3 (the analytification with the
ruling-swap realized word + the Hodge data), after which
`quadric_world_pattern_closure` closes BOTH conjecture forms at the
quadric world at EVERY even dimension `2m`.

Honesty ledger: every statement is proved unconditionally. No `sorry`,
no new axioms, no `native_decide`. The GitHub CI lane
`gst-quadric-world.yml` owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory
open GSTProjectiveOverC GSTQuadricRing GSTQuadricWorldCarrier
open MvPolynomial DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTQuadricSmoothness

/-! ## §1 The reflection partner (the quadric's pair involution) -/

/-- **THE REFLECTION PARTNER** — `quadPartner m j = ⟨2m+1-j⟩`, the other
element of `j`'s coordinate pair under the split hyperbolic form
`Σ i ≤ m, X i * X (2m+1-i)` (STRIKE 125's `quadricForm`).  The spec is
carried entirely by `quadPartner_ne` and `quadPartner_involution`
below. -/
def quadPartner (m : ℕ) (j : Fin (2 * m + 2)) : Fin (2 * m + 2) :=
  ⟨2 * m + 1 - j.val, by have := j.isLt; omega⟩

/-- The value bridge (`rfl` unfolding of the `Fin`-valued def). -/
theorem quadPartner_val (m : ℕ) (j : Fin (2 * m + 2)) :
    (quadPartner m j).val = 2 * m + 1 - j.val :=
  rfl

/-- **The partner is the OTHER element of the pair** (the reflection has
no fixed point: `2j = 2m+1` is unsolvable). -/
theorem quadPartner_ne (m : ℕ) (j : Fin (2 * m + 2)) :
    quadPartner m j ≠ j := by
  intro h
  have hv : (quadPartner m j).val = j.val := by rw [h]
  rw [quadPartner_val] at hv
  have := j.isLt
  omega

/-- **The reflection is an involution** (`j ≤ 2m+1` for every index, so
subtraction subtracts back). -/
theorem quadPartner_involution (m : ℕ) (j : Fin (2 * m + 2)) :
    quadPartner m (quadPartner m j) = j := by
  have hval : (quadPartner m (quadPartner m j)).val = j.val := by
    rw [quadPartner_val, quadPartner_val]
    have := j.isLt
    omega
  exact Fin.ext hval

/-- The partner of a small index (the second factor of the form's
`i`-th term): the form's second factor IS the partner of the first. -/
theorem quadPartner_castLE (m : ℕ) (i : Fin (m + 1)) :
    quadPartner m (i.castLE (by omega)) =
      Fin.mk (2 * m + 1 - (i : ℕ)) (by omega) := by
  apply Fin.ext
  rfl

/-! ## §2 The cover twins of the quadric grading -/

/-- **THE COVER TWIN (DEGREE ONE)** — every variable's image in the
quotient grading is homogeneous of degree 1: the `f_deg` argument of
`Proj.awayι` / `Proj.basicOpenIsoSpec` at `f := q (X j)`, `m := 1`.  The
membership core is the substrate's `quadQuotientMap_mem_quadGrading`
fed by `isHomogeneous_X` through `mem_homogeneousSubmodule`. -/
theorem quadCoverHomogeneousOneQ (m : ℕ) (j : Fin (2 * m + 2)) :
    quadQuotientMap m (MvPolynomial.X j) ∈ quadGrading m 1 :=
  quadQuotientMap_mem_quadGrading m 1 (MvPolynomial.X j)
    ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).mpr
      (MvPolynomial.isHomogeneous_X ℂ j))

/-- **THE COVER TWIN (HOMOGENEITY, ∃-degree form)** — the `hfn` side
condition of `Proj.iSup_basicOpen_eq_top'`. -/
theorem quadCoverHomogeneousQ (m : ℕ) (j : Fin (2 * m + 2)) :
    ∃ n : ℕ, quadQuotientMap m (MvPolynomial.X j) ∈ quadGrading m n :=
  ⟨1, quadCoverHomogeneousOneQ m j⟩

/-- **THE COVER TWIN (ADJOIN)** — the variables generate the quotient
as an algebra over its degree-0 piece: the `hf` side condition of
`Proj.iSup_basicOpen_eq_top'`.  The twin of the green `lineCoverAdjoin`
with the induction lifted through `quadQuotientMap_surjective`. -/
theorem quadCoverAdjoin (m : ℕ) :
    Algebra.adjoin ↥(quadGrading m 0)
      (Set.range (fun j : Fin (2 * m + 2) =>
        quadQuotientMap m (MvPolynomial.X j))) = ⊤ := by
  set S := Algebra.adjoin ↥(quadGrading m 0)
      (Set.range (fun j : Fin (2 * m + 2) =>
        quadQuotientMap m (MvPolynomial.X j)))
  refine top_unique fun x hx => ?_
  obtain ⟨p, rfl⟩ := quadQuotientMap_surjective m x
  clear hx
  induction p using MvPolynomial.induction_on with
  | C a =>
      exact S.algebraMap_mem
        ⟨quadQuotientMap m (MvPolynomial.C a),
          quadQuotientMap_mem_quadGrading m 0 (MvPolynomial.C a)
            ((MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C a)).mpr
              (MvPolynomial.isHomogeneous_C (σ := Fin (2 * m + 2)) (R := ℂ) a))⟩
  | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
  | mul_X p k hp =>
      rw [map_mul]
      exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self k))

/-! ## §3 The free index type, the pair index, and the block projection -/

/-- **THE FREE INDEX TYPE** — the `2m` indices outside `j`'s pair.  A
subtype of `Fin (2m+2)` (hence finite: both smoothness instances of
the polynomial algebra fire on it; at `m = 0` it is empty and the chart
ring is the ground field — the two-point calibration).  An `abbrev` so
the subtype coercion `(e : Fin (2m+2))` elaborates (the point-world
carrier law: `rw` pattern matching and instance synthesis run at
`.instances` transparency, where a plain `def` is opaque). -/
abbrev quadFree (m : ℕ) (j : Fin (2 * m + 2)) : Type :=
  {k : Fin (2 * m + 2) // k ≠ j ∧ k ≠ quadPartner m j}

instance (m : ℕ) (j : Fin (2 * m + 2)) : Finite (quadFree m j) :=
  Subtype.finite

/-- **THE PAIR INDEX** — the small element of `j`'s pair, as an index
of the form's summation range `Fin (m+1)`: `min j (2m+1-j) ≤ m`. -/
def quadPairIndex (m : ℕ) (j : Fin (2 * m + 2)) : Fin (m + 1) :=
  ⟨min j.val (2 * m + 1 - j.val), by have := j.isLt; omega⟩

theorem quadPairIndex_val (m : ℕ) (j : Fin (2 * m + 2)) :
    (quadPairIndex m j).val = min j.val (2 * m + 1 - j.val) :=
  rfl

/-- **THE PAIR LEMMA (the junk branch)** — at the pair index, one of the
two form factors is `j` and the other is the partner. -/
theorem quadPairIndex_pair (m : ℕ) (j : Fin (2 * m + 2)) :
    (quadPairIndex m j).castLE (by omega) = j ∨
      quadPartner m ((quadPairIndex m j).castLE (by omega)) = j := by
  by_cases hj : j.val ≤ m
  · refine Or.inl ?_
    apply Fin.ext
    show ((quadPairIndex m j).castLE (by omega)).val = j.val
    show (quadPairIndex m j).val = j.val
    rw [quadPairIndex_val]
    have hj2 : j.val < 2 * m + 2 := j.isLt
    omega
  · refine Or.inr ?_
    apply Fin.ext
    show (quadPartner m ((quadPairIndex m j).castLE (by omega))).val = j.val
    show 2 * m + 1 - (quadPairIndex m j).val = j.val
    rw [quadPairIndex_val]
    have hj2 : j.val < 2 * m + 2 := j.isLt
    omega

/-- **THE FREE-PAIR LEMMA** — away from the pair index, both form
factors are free: the first factor misses `j` and the partner, and so
does the second (the reflection of a free index is free). -/
theorem quadFree_of_ne_pairIndex (m : ℕ) (j : Fin (2 * m + 2))
    (i : Fin (m + 1)) (hi : i ≠ quadPairIndex m j) :
    (i.castLE (by omega)) ≠ j ∧ (i.castLE (by omega)) ≠ quadPartner m j ∧
      (quadPartner m (i.castLE (by omega))) ≠ j ∧
        (quadPartner m (i.castLE (by omega))) ≠ quadPartner m j := by
  have hij : i.val ≠ (quadPairIndex m j).val := fun h => hi (Fin.ext h)
  have hilt : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  have hjlt : j.val < 2 * m + 2 := j.isLt
  have h1 : (i.castLE (by omega)) ≠ j := by
    intro hcon
    apply hij
    have hv : i.val = j.val :=
      congrArg (fun k : Fin (2 * m + 2) => k.val) hcon
    rw [quadPairIndex_val]
    omega
  have h2 : (i.castLE (by omega)) ≠ quadPartner m j := by
    intro hcon
    apply hij
    have hv : i.val = 2 * m + 1 - j.val := by
      have hval := congrArg (fun k : Fin (2 * m + 2) => k.val) hcon
      rw [quadPartner_val] at hval
      exact hval
    rw [quadPairIndex_val]
    omega
  have h3 : (quadPartner m (i.castLE (by omega))) ≠ j := by
    intro hcon
    apply hij
    have hv : 2 * m + 1 - i.val = j.val := by
      have hval := congrArg (fun k : Fin (2 * m + 2) => k.val) hcon
      rw [quadPartner_val] at hval
      exact hval
    rw [quadPairIndex_val]
    omega
  have h4 : (quadPartner m (i.castLE (by omega))) ≠ quadPartner m j := by
    intro hcon
    apply hij
    have hv : 2 * m + 1 - i.val = 2 * m + 1 - j.val := by
      have hval := congrArg (fun k : Fin (2 * m + 2) => k.val) hcon
      rw [quadPartner_val] at hval
      exact hval
    rw [quadPairIndex_val]
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- **THE PAIR TERM** — the `i`-th term of the pair-sum polynomial: at
the pair index the junk value `0` (the term is never read there — the
block projection's product against `X j ↦ 1` reproduces the full sum),
away from it the product of the two free pair variables. -/
def quadPairTerm (m : ℕ) (j : Fin (2 * m + 2)) (i : Fin (m + 1)) :
    MvPolynomial (quadFree m j) ℂ :=
  if h : ((i.castLE (by omega)) = j ∨ (i.castLE (by omega)) = quadPartner m j ∨
        (quadPartner m (i.castLE (by omega))) = j ∨
          (quadPartner m (i.castLE (by omega))) = quadPartner m j)
  then 0
  else MvPolynomial.X ⟨(i.castLE (by omega)),
      fun hc => h (Or.inl hc), fun hc => h (Or.inr (Or.inl hc))⟩ *
    MvPolynomial.X ⟨quadPartner m (i.castLE (by omega)),
      fun hc => h (Or.inr (Or.inr (Or.inl hc))),
      fun hc => h (Or.inr (Or.inr (Or.inr hc)))⟩

/-- **THE PAIR TERM AT THE PAIR INDEX IS JUNK** — the four-way
disjunction holds there (the pair lemma), so the term is `0`. -/
theorem quadPairTerm_pairIndex (m : ℕ) (j : Fin (2 * m + 2)) :
    quadPairTerm m j (quadPairIndex m j) = 0 :=
  dif_pos (by
    rcases quadPairIndex_pair m j with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h)))

/-- **THE PAIR SUM** — the partner's polynomial: the negative sum of the
free pair-products (the junk term at the pair index reads `0`). -/
def quadPairSum (m : ℕ) (j : Fin (2 * m + 2)) :
    MvPolynomial (quadFree m j) ℂ :=
  ∑ i : Fin (m + 1), quadPairTerm m j i

/-- **THE BLOCK PROJECTION** — the `ℂ`-algebra retraction of the
coordinate ring onto the chart's free structure: `X j ↦ 1`, the
partner `X j' ↦ -(the pair sum)`, every free variable `X a ↦ X ⟨a⟩`.
The d-ite discipline carries the freeness proofs into the third
branch. -/
noncomputable def quadBlockEval (m : ℕ) (j : Fin (2 * m + 2)) :
    quadRing m →ₐ[ℂ] MvPolynomial (quadFree m j) ℂ :=
  MvPolynomial.aeval (fun a =>
    if haj : a = j then (1 : MvPolynomial (quadFree m j) ℂ)
    else if hajp : a = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨a, haj, hajp⟩)

/-- **THE SELF-COMPUTATION** — the projection reads `X j` as `1`. -/
theorem quadBlockEval_X_self (m : ℕ) (j : Fin (2 * m + 2)) :
    quadBlockEval m j (MvPolynomial.X j) = 1 := by
  show MvPolynomial.aeval (fun a =>
    if haj : a = j then (1 : MvPolynomial (quadFree m j) ℂ)
    else if hajp : a = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨a, haj, hajp⟩) (MvPolynomial.X j) = _
  rw [MvPolynomial.aeval_X]
  show (if haj : j = j then (1 : MvPolynomial (quadFree m j) ℂ)
    else if hajp : j = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨j, haj, hajp⟩) = _
  exact dif_pos rfl

/-- **THE PARTNER-COMPUTATION** — the projection reads the partner
variable `X j'` as the negative pair sum. -/
theorem quadBlockEval_X_partner (m : ℕ) (j : Fin (2 * m + 2)) :
    quadBlockEval m j (MvPolynomial.X (quadPartner m j)) =
      -(quadPairSum m j) := by
  show MvPolynomial.aeval (fun a =>
    if haj : a = j then (1 : MvPolynomial (quadFree m j) ℂ)
    else if hajp : a = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨a, haj, hajp⟩) (MvPolynomial.X (quadPartner m j)) = _
  rw [MvPolynomial.aeval_X]
  show (if haj : quadPartner m j = j then (1 : MvPolynomial (quadFree m j) ℂ)
    else if hajp : quadPartner m j = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨quadPartner m j, haj, hajp⟩) = _
  rw [dif_neg (quadPartner_ne m j)]
  exact dif_pos rfl

/-- **THE FREE-COMPUTATION** — the projection reads a free variable as
its own free polynomial. -/
theorem quadBlockEval_X_free (m : ℕ) (j a : Fin (2 * m + 2))
    (haj : a ≠ j) (hajp : a ≠ quadPartner m j) :
    quadBlockEval m j (MvPolynomial.X a) =
      MvPolynomial.X ⟨a, haj, hajp⟩ := by
  show MvPolynomial.aeval (fun a =>
    if haj : a = j then (1 : MvPolynomial (quadFree m j) ℂ)
    else if hajp : a = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨a, haj, hajp⟩) (MvPolynomial.X a) = _
  rw [MvPolynomial.aeval_X]
  show (if haj : a = j then (1 : MvPolynomial (quadFree m j) ℂ)
    else if hajp : a = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨a, haj, hajp⟩) = _
  rw [dif_neg haj]
  show (if hajp : a = quadPartner m j then -(quadPairSum m j)
    else MvPolynomial.X ⟨a, haj, hajp⟩) = _
  rw [dif_neg hajp]

/-- **THE PAIR FACTORS AT THE PAIR INDEX** — the product of the two
form factors at `i₀` reads back as the negative pair sum: one of the
two factors is `X j ↦ 1`, the other is `X j' ↦ -(pair sum)`. -/
theorem quadBlockEval_pairIndex_product (m : ℕ) (j : Fin (2 * m + 2)) :
    quadBlockEval m j (MvPolynomial.X ((quadPairIndex m j).castLE (by omega))) *
      quadBlockEval m j (MvPolynomial.X
        (quadPartner m ((quadPairIndex m j).castLE (by omega)))) =
      -(quadPairSum m j) := by
  rcases quadPairIndex_pair m j with h | h
  · rw [h, quadBlockEval_X_self, quadBlockEval_X_partner, one_mul]
  · rw [h]
    have hfirst : (quadPairIndex m j).castLE (by omega) = quadPartner m j := by
      have hinv := quadPartner_involution m ((quadPairIndex m j).castLE (by omega))
      rw [h] at hinv
      exact hinv.symm
    rw [hfirst, quadBlockEval_X_partner, quadBlockEval_X_self, mul_one]

/-- **THE BLOCK PROJECTION KILLS THE FORM** — the core retraction
identity: the `i₀`-term of the form's image is `-(pair sum)`, every
other term is the pair term (both factors free), so the total is
`-(pair sum) + ∑_{i ≠ i₀} pair term = -(pair term i₀) = 0`. -/
theorem quadBlockEval_quadricForm (m : ℕ) (j : Fin (2 * m + 2)) :
    quadBlockEval m j (quadricForm m) = 0 := by
  have hmap : quadBlockEval m j (quadricForm m) =
      ∑ i : Fin (m + 1),
        (quadBlockEval m j (MvPolynomial.X (i.castLE (by omega))) *
          quadBlockEval m j (MvPolynomial.X
            (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) := by
    simp only [quadricForm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
  rw [hmap]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
      (fun i => quadBlockEval m j (MvPolynomial.X (i.castLE (by omega))) *
        quadBlockEval m j (MvPolynomial.X
          (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))
      (Finset.mem_univ (quadPairIndex m j))]
  rw [← quadPartner_castLE m (quadPairIndex m j),
    quadBlockEval_pairIndex_product m j]
  have hrest : ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
      (quadBlockEval m j (MvPolynomial.X (i.castLE (by omega))) *
        quadBlockEval m j (MvPolynomial.X
          (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) =
    ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
      quadPairTerm m j i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hine : i ≠ quadPairIndex m j := (Finset.mem_erase.mp hi).1
    obtain ⟨h1, h2, h3, h4⟩ := quadFree_of_ne_pairIndex m j i hine
    have hsecond : quadPartner m (i.castLE (by omega)) =
        Fin.mk (2 * m + 1 - (i : ℕ)) (by omega) := quadPartner_castLE m i
    have hneg : ¬((i.castLE (by omega)) = j ∨
        (i.castLE (by omega)) = quadPartner m j ∨
        (quadPartner m (i.castLE (by omega))) = j ∨
          (quadPartner m (i.castLE (by omega))) = quadPartner m j) := by
      rintro (r1 | r2 | r3 | r4)
      · exact h1 r1
      · exact h2 r2
      · exact h3 r3
      · exact h4 r4
    rw [← hsecond,
      quadBlockEval_X_free m j (i.castLE (by omega)) h1 h2,
      quadBlockEval_X_free m j (quadPartner m (i.castLE (by omega))) h3 h4,
      (show quadPairTerm m j i =
        MvPolynomial.X ⟨(i.castLE (by omega)), h1, h2⟩ *
          MvPolynomial.X ⟨quadPartner m (i.castLE (by omega)), h3, h4⟩ from
        dif_neg hneg)]
  rw [hrest]
  have hsum : quadPairSum m j =
      quadPairTerm m j (quadPairIndex m j) +
      ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
        quadPairTerm m j i := by
    simp only [quadPairSum]
    exact (Finset.add_sum_erase Finset.univ (fun i => quadPairTerm m j i)
      (Finset.mem_univ _)).symm
  rw [hsum, quadPairTerm_pairIndex, zero_add]
  ring

/-- **THE BLOCK PROJECTION KILLS THE IDEAL** (the ideal is principal,
spanned by the form). -/
theorem quadBlockEval_mem_ker (m : ℕ) (j : Fin (2 * m + 2)) :
    quadIdeal m ≤ RingHom.ker (quadBlockEval m j).toRingHom := by
  rw [show quadIdeal m = Ideal.span (quadFormSet m) from rfl, Ideal.span_le]
  intro p hp
  unfold quadFormSet at hp
  rw [Set.mem_singleton_iff] at hp
  subst hp
  exact RingHom.mem_ker.mpr (quadBlockEval_quadricForm m j)

/-- **THE POINTWISE DESCENT FORM** (the `hI` shape of `liftₐ`). -/
theorem quadBlockEval_mem_quadIdeal (m : ℕ) (j : Fin (2 * m + 2))
    {p : quadRing m} (hp : p ∈ quadIdeal m) :
    quadBlockEval m j p = 0 :=
  RingHom.mem_ker.mp (quadBlockEval_mem_ker m j hp)

/-- **THE DESCENT** — the retraction of the quadric quotient onto the
free polynomial algebra (the universal property of the quotient
algebra, the pin's pointwise `liftₐ`). -/
noncomputable def quadBlockEvalQuot (m : ℕ) (j : Fin (2 * m + 2)) :
    quadQuotient m →ₐ[ℂ] MvPolynomial (quadFree m j) ℂ :=
  Ideal.Quotient.liftₐ (quadIdeal m) (quadBlockEval m j)
    (fun p hp => quadBlockEval_mem_quadIdeal m j hp)

/-- The computation rule of the descent on quotient classes. -/
theorem quadBlockEvalQuot_mk (m : ℕ) (j : Fin (2 * m + 2)) (t : quadRing m) :
    quadBlockEvalQuot m j (quadQuotientMap m t) = quadBlockEval m j t :=
  rfl

/-! ## §4 Constants through degree zero -/

/-- **T6** — the constants through the degree-zero piece (the pin's
`SetLike.GradeZero.coe_algebraMap`). -/
theorem quadHzero (m : ℕ) (c : ℂ) :
    (algebraMap ℂ (quadGrading m 0) c : quadQuotient m) =
      algebraMap ℂ (quadQuotient m) c :=
  SetLike.GradeZero.coe_algebraMap (quadGrading m) c

/-! ## §5 The chart square -/

/-- **THE CHART SQUARE** — the away-chart of the structure map is the
`Spec` of the canonical ℂ-structure composite of the chart.  Route:
unfold `quadricStructureMap` (the `rfl` retype), regroup, the pin's
per-chart square `Proj.awayι_toSpecZero`, fuse the two `Spec.map`s,
close by the `ofHom`-fusion. -/
theorem quadChart_awayι_comp' (m : ℕ) (j : Fin (2 * m + 2)) :
    Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one ≫
      quadricStructureMap m =
    Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom (quadGrading m)
          (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))).comp
        (algebraMap ℂ (quadGrading m 0)))) := by
  rw [show quadricStructureMap m =
      (Proj.toSpecZero (quadGrading m) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (quadGrading m 0)))) from rfl,
    ← CategoryTheory.Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  exact congrArg Spec.map
    (CommRingCat.ofHom_comp (algebraMap ℂ (quadGrading m 0))
      (HomogeneousLocalization.fromZeroRingHom (quadGrading m)
        (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j))))).symm

/-! ## §6 The chart algebra structure and the chart ring hom -/

/-- The ℂ-structure ring hom of the chart: the composite of the
constants into the degree-zero piece and the pin's `fromZeroRingHom`
(the fraction `f/1`).  This is the ring map whose `Spec` is the
per-chart structure map (§5) and whose smoothness is the F2c battle's
target. -/
noncomputable def quadChartRingHom (m : ℕ) (j : Fin (2 * m + 2)) :
    ℂ →+* HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) :=
  (HomogeneousLocalization.fromZeroRingHom (quadGrading m)
    (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))).comp
    (algebraMap ℂ (quadGrading m 0))

/-- The induced ℂ-algebra structure on the chart ring.  Registered
through `@[instance] def` — the `j` binder lives inside the
`quadQuotientMap m (MvPolynomial.X j)` spine of the type, which instance
synthesis unifies first-order but the declaration lint cannot see. -/
@[instance]
noncomputable def quadChartAlgebra (m : ℕ) (j : Fin (2 * m + 2)) :
    Algebra ℂ (HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) :=
  (quadChartRingHom m j).toAlgebra

/-! ## §6.5 The smul-form memberships (the Away.mk degree discipline) -/

/-- The smul-degree collapse, proved once in isolation. -/
private theorem nsmul_one_eq (n : ℕ) : n • 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [succ_nsmul, ih]

theorem quadQuotientMap_mem_quadGrading_smul (m : ℕ) (n : ℕ) (t : quadRing m)
    (ht : t ∈ MvPolynomial.homogeneousSubmodule (Fin (2 * m + 2)) ℂ n) :
    quadQuotientMap m t ∈ quadGrading m (n • 1) := by
  rw [nsmul_one_eq]
  exact quadQuotientMap_mem_quadGrading m n t ht

/-- Every variable's quotient image is homogeneous of degree one, in the
smul form the `Away.mk` discipline demands. -/
theorem quadX_mem_smul_one (m : ℕ) (a : Fin (2 * m + 2)) :
    quadQuotientMap m (MvPolynomial.X a) ∈ quadGrading m (1 • 1) :=
  quadQuotientMap_mem_quadGrading_smul m 1 (MvPolynomial.X a)
    ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X a)).mpr
      (MvPolynomial.isHomogeneous_X ℂ a))

/-! ## §7 The chart battle — the chart ring is a free polynomial algebra -/

/-- **THE RATIO ASSIGNMENT** — the per-variable ratio `q (X a) / q (X j)`:
the chart's free generators, at every index. -/
noncomputable def quadChartAssign (m : ℕ) (j a : Fin (2 * m + 2)) :
    HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) :=
  HomogeneousLocalization.Away.mk (quadGrading m)
    (quadCoverHomogeneousOneQ m j) 1
    (quadQuotientMap m (MvPolynomial.X a))
    (quadX_mem_smul_one m a)

/-- **THE CHART MAP** — the polynomial evaluation at the free ratio
assignment: `X e ↦ q (X e) / q (X j)` for the free index `e`. -/
noncomputable def quadChartMap (m : ℕ) (j : Fin (2 * m + 2)) :
    MvPolynomial (quadFree m j) ℂ →ₐ[ℂ]
      HomogeneousLocalization.Away (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j)) :=
  MvPolynomial.aeval (fun e : quadFree m j =>
    quadChartAssign m j (e : Fin (2 * m + 2)))

/-! ### §7.A The away-fraction arithmetic (the val calculus) -/

/-- **THE SAME-DENOMINATOR PRODUCT** — the product of the fractions
`x / f ^ n` and `y / f ^ e` is the fraction `x * y / f ^ (n + e)`. -/
private theorem away_mk_mul (m : ℕ) (j : Fin (2 * m + 2)) (n e : ℕ)
    (x y : quadQuotient m)
    (hx : x ∈ quadGrading m (n • 1)) (hy : y ∈ quadGrading m (e • 1)) :
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) n x hx *
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) e y hy =
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) (n + e) (x * y)
      (by
        have h := SetLike.mul_mem_graded hx hy
        have heq : n • 1 + e • 1 = (n + e) • 1 := by rw [← add_nsmul]
        rwa [heq] at h) := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  rw [HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
  refine congrArg (Localization.mk (x * y)) (Subtype.ext ?_)
  simp [pow_add]

/-- **THE SAME-DENOMINATOR SUM** — the sum of two fractions with the
same denominator `f ^ n` is the fraction of the sum. -/
private theorem away_mk_add (m : ℕ) (j : Fin (2 * m + 2)) (n : ℕ)
    (x y : quadQuotient m)
    (hx : x ∈ quadGrading m (n • 1)) (hy : y ∈ quadGrading m (n • 1)) :
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) n x hx +
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) n y hy =
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) n (x + y)
      (by
        exact (quadGrading m (n • 1)).add_mem hx hy) := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  rw [HomogeneousLocalization.val_add,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, Localization.add_mk_self]

/-- **THE DEGREE-CAST** — the fraction is invariant under the transport
of the membership proof along an equality of degrees. -/
private theorem away_mk_cast (m : ℕ) (j : Fin (2 * m + 2))
    {n e : ℕ} (hne : n = e) (x : quadQuotient m)
    (hx : x ∈ quadGrading m (n • 1)) (hx' : x ∈ quadGrading m (e • 1)) :
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) n x hx =
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) e x hx' := by
  subst hne
  rfl

/-- **THE DEGREE-TWO ZERO** — the fraction `0 / f ^ 2` is zero. -/
private theorem away_mk_zero_two (m : ℕ) (j : Fin (2 * m + 2)) :
    HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) 2 (0 : quadQuotient m)
      ((quadGrading m (2 • 1)).zero_mem) = 0 := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_zero]

/-! ### §7.B The per-monomial evaluation (the Finsupp induction) -/

/-- **THE CONSTANT CASE** — the evaluation of a constant is the chart
ring hom, which IS the fraction `constant / 1`. -/
private theorem const_eval (m : ℕ) (j : Fin (2 * m + 2)) (c : ℂ) :
    MvPolynomial.aeval (quadChartAssign m j) (MvPolynomial.C c) =
    HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) 0 (quadQuotientMap m (MvPolynomial.C c))
      (quadQuotientMap_mem_quadGrading_smul m 0 (MvPolynomial.C c)
        ((MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C c)).mpr
          (MvPolynomial.isHomogeneous_C (σ := Fin (2 * m + 2)) (R := ℂ) c))) := by
  rw [MvPolynomial.aeval_C]
  show quadChartRingHom m j c = _
  rw [quadChartRingHom]
  apply HomogeneousLocalization.val_injective
    (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  show HomogeneousLocalization.val
      (HomogeneousLocalization.fromZeroRingHom (quadGrading m)
        (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
        (algebraMap ℂ (quadGrading m 0) c)) =
    HomogeneousLocalization.val _
  have hconst : (algebraMap ℂ (quadGrading m 0) c : quadQuotient m) =
      quadQuotientMap m (MvPolynomial.C c) := by
    rw [show MvPolynomial.C c = algebraMap ℂ (quadRing m) c from rfl,
      (quadQuotientMap m).commutes c]
    exact quadHzero m c
  conv_lhs => rw [show HomogeneousLocalization.fromZeroRingHom (quadGrading m)
      (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
      (algebraMap ℂ (quadGrading m 0) c) =
    HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) 0
      (algebraMap ℂ (quadGrading m 0) c : quadQuotient m)
      (algebraMap ℂ (quadGrading m 0) c).2 from rfl]
  rw [HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, hconst]

/-- **THE POWER OF A FRACTION** — the `e`-th power of the fraction
`x / f` is the fraction `x ^ e / f ^ e`. -/
private theorem mk_pow (m : ℕ) (j : Fin (2 * m + 2))
    (x : quadQuotient m) (hx : x ∈ quadGrading m (1 • 1)) (e : ℕ) :
    (HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 1 x hx) ^ e =
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) e (x ^ e)
      (SetLike.pow_mem_graded e hx) := by
  induction e with
  | zero =>
      apply HomogeneousLocalization.val_injective
        (𝒜 := quadGrading m)
        (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
      rw [pow_zero, HomogeneousLocalization.val_one,
        HomogeneousLocalization.Away.val_mk, pow_zero]
      rw [show ((⟨(quadQuotientMap m (MvPolynomial.X j)) ^ 0,
          (Submonoid.mem_powers_iff _ _).mpr ⟨0, rfl⟩⟩ :
          Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))) =
          (1 : Submonoid.powers (quadQuotientMap m (MvPolynomial.X j))) from
          Subtype.ext (pow_zero _),
        Localization.mk_one]
  | succ e ih =>
      rw [pow_succ, ih,
        away_mk_mul m j e 1 (x ^ e) x
          (SetLike.pow_mem_graded e hx) hx]
      apply HomogeneousLocalization.val_injective
        (𝒜 := quadGrading m)
        (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
      rw [HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk,
        show x ^ (e + 1) = x ^ e * x from pow_succ x e]

/-- **THE PER-MONOMIAL EVALUATION** — evaluating a monomial at the
ratio assignment is the single fraction `q (monomial d c) / f ^ (d.degree)`,
by the Finsupp induction. -/
private theorem monomial_eval (m : ℕ) (j : Fin (2 * m + 2))
    (d : Fin (2 * m + 2) →₀ ℕ) (c : ℂ) :
    MvPolynomial.aeval (quadChartAssign m j) (MvPolynomial.monomial d c) =
    HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) d.degree
      (quadQuotientMap m (MvPolynomial.monomial d c))
      (quadQuotientMap_mem_quadGrading_smul m d.degree
        (MvPolynomial.monomial d c)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.isHomogeneous_monomial c rfl))) := by
  induction d using Finsupp.induction with
  | zero =>
      exact const_eval m j c
  | single_add a e d' _ _ ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single a e + d') c =
          MvPolynomial.X a ^ e * MvPolynomial.monomial d' c :=
        MvPolynomial.monomial_single_add
      have hdeg : (Finsupp.single a e + d').degree = e + d'.degree := by
        rw [map_add, Finsupp.degree_single]
      have hX : quadChartAssign m j a =
          HomogeneousLocalization.Away.mk (quadGrading m)
            (quadCoverHomogeneousOneQ m j) 1
            (quadQuotientMap m (MvPolynomial.X a))
            (quadX_mem_smul_one m a) := rfl
      have hXmem : quadQuotientMap m (MvPolynomial.X a) ∈ quadGrading m (1 • 1) :=
        quadX_mem_smul_one m a
      conv_lhs => rw [hsplit]
      rw [map_mul, map_pow, MvPolynomial.aeval_X, hX, ih,
        mk_pow m j (quadQuotientMap m (MvPolynomial.X a)) hXmem e,
        away_mk_mul m j e d'.degree
          (quadQuotientMap m (MvPolynomial.X a) ^ e)
          (quadQuotientMap m (MvPolynomial.monomial d' c))
          (SetLike.pow_mem_graded e hXmem)
          (quadQuotientMap_mem_quadGrading_smul m _ _
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial c rfl))),
        away_mk_cast m j hdeg
          (quadQuotientMap m (MvPolynomial.monomial (Finsupp.single a e + d') c))
          (quadQuotientMap_mem_quadGrading_smul m _ _
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial c rfl)))
          (quadQuotientMap_mem_quadGrading_smul m (e + Finsupp.degree d')
            (MvPolynomial.monomial (Finsupp.single a e + d') c)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial c hdeg)))]
      apply HomogeneousLocalization.val_injective
        (𝒜 := quadGrading m)
        (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
      rw [HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk]
      have hnum : quadQuotientMap m (MvPolynomial.X a) ^ e *
          quadQuotientMap m (MvPolynomial.monomial d' c) =
          quadQuotientMap m
            (MvPolynomial.monomial (Finsupp.single a e + d') c) := by
        rw [← map_pow, ← map_mul, ← hsplit]
      rw [hnum]

/-! ### §7.C The homogeneous evaluation (the ported core) -/

/-- **THE HOMOGENEOUS EVALUATION, AUXILIARY FORM** — at the
`IsWeightedHomogeneous` form, so that the pin's own eliminator applies
with a type-correct motive. -/
private theorem homogeneous_eval_aux (m : ℕ) (j : Fin (2 * m + 2))
    (n : ℕ) (s : MvPolynomial (Fin (2 * m + 2)) ℂ)
    (hs : MvPolynomial.IsWeightedHomogeneous (1 : Fin (2 * m + 2) → ℕ) s n) :
    (MvPolynomial.aeval (quadChartAssign m j) :
        MvPolynomial (Fin (2 * m + 2)) ℂ →ₐ[ℂ]
          HomogeneousLocalization.Away (quadGrading m)
            (quadQuotientMap m (MvPolynomial.X j))) s =
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) n (quadQuotientMap m s)
        (quadQuotientMap_mem_quadGrading_smul m n s
          ((MvPolynomial.mem_homogeneousSubmodule n s).mpr hs)) := by
  induction hs using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
      rw [map_zero]
      apply HomogeneousLocalization.val_injective
        (𝒜 := quadGrading m)
        (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
      rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk,
        map_zero (quadQuotientMap m), Localization.mk_zero]
  | add p q hp hq ihp ihq =>
      rw [map_add, ihp, ihq]
      apply HomogeneousLocalization.val_injective
        (𝒜 := quadGrading m)
        (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
      rw [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.add_mk_self, map_add]
  | monomial d r hr =>
      have hdn : d.degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact hr
      rw [monomial_eval m j d r,
        away_mk_cast m j hdn
          (quadQuotientMap m (MvPolynomial.monomial d r))
          (quadQuotientMap_mem_quadGrading_smul m d.degree
            (MvPolynomial.monomial d r)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial r rfl)))
          (quadQuotientMap_mem_quadGrading_smul m n
            (MvPolynomial.monomial d r)
            ((MvPolynomial.mem_homogeneousSubmodule n
              (MvPolynomial.monomial d r)).mpr
              (MvPolynomial.isWeightedHomogeneous_monomial 1 d r hr)))]

/-- **THE HOMOGENEOUS EVALUATION LEMMA** — for a homogeneous polynomial
`s` of degree `n`, the polynomial evaluation of `s` at the
ratio-assignment `a ↦ q (X a) / f` equals the single fraction
`q (s) / f ^ n`. -/
private theorem homogeneous_eval (m : ℕ) (j : Fin (2 * m + 2))
    (n : ℕ) (s : MvPolynomial (Fin (2 * m + 2)) ℂ)
    (hs : s ∈ MvPolynomial.homogeneousSubmodule (Fin (2 * m + 2)) ℂ n) :
    (MvPolynomial.aeval (quadChartAssign m j) :
        MvPolynomial (Fin (2 * m + 2)) ℂ →ₐ[ℂ]
          HomogeneousLocalization.Away (quadGrading m)
            (quadQuotientMap m (MvPolynomial.X j))) s =
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) n (quadQuotientMap m s)
        (quadQuotientMap_mem_quadGrading_smul m n s hs) :=
  homogeneous_eval_aux m j n s hs

/-! ### §7.D The self-fraction and the degree lift -/

/-- **THE SELF-FRACTION** — `f / f = 1` in the chart ring. -/
private theorem mk_self_frac (m : ℕ) (j : Fin (2 * m + 2)) :
    HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) 1
      (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) = 1 := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  refine Eq.trans ?_ (Localization.mk_self
    (⟨(quadQuotientMap m (MvPolynomial.X j)) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ :
      Submonoid.powers (quadQuotientMap m (MvPolynomial.X j))))
  exact congrArg (fun a => Localization.mk a
    ⟨(quadQuotientMap m (MvPolynomial.X j)) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩) (pow_one _).symm

/-- **THE DEGREE LIFT** — a degree-one fraction lifts to degree two by
multiplying against the self-fraction:
`mk 1 x = mk 1 x * 1 = mk 1 x * mk 1 f = mk 2 (x * f)`. -/
private theorem mk_one_lift (m : ℕ) (j : Fin (2 * m + 2))
    (x : quadQuotient m) (hx : x ∈ quadGrading m (1 • 1)) :
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 1 x hx =
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 2 (x * quadQuotientMap m (MvPolynomial.X j))
      (SetLike.mul_mem_graded hx (quadCoverHomogeneousOneQ m j)) := by
  rw [(mul_one (HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) 1 x hx)).symm,
    ← mk_self_frac m j,
    away_mk_mul m j 1 1 x (quadQuotientMap m (MvPolynomial.X j)) hx
      (quadCoverHomogeneousOneQ m j)]

/-- **THE MK CAST** — the fraction is invariant under the transport of
both the numerator and its membership proof along an equality of
numerators (proof irrelevance).  THE DEPENDENT-MEMBERSHIP TRANSPORT:
rewriting the numerator inside `Away.mk` is impossible (the membership
argument depends on it), so every value-level rewrite inside a
degree-two fraction goes through this cast. -/
private theorem mk_two_cast (m : ℕ) (j : Fin (2 * m + 2))
    {y z : quadQuotient m} (hyz : y = z)
    (hy : y ∈ quadGrading m (2 • 1)) (hz : z ∈ quadGrading m (2 • 1)) :
    HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 2 y hy =
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 2 z hz := by
  subst hyz
  rfl

/-- **THE SUM-OF-FRACTIONS COLLAPSE** — a finite sum of same-degree-two
fractions is the fraction of the sum (the empty case is the
degree-two zero, the insert case is the same-denominator sum plus the
mk cast). -/
private theorem sum_mk_two (m : ℕ) (j : Fin (2 * m + 2))
    (s : Finset (Fin (m + 1))) (x : Fin (m + 1) → quadQuotient m)
    (hx : ∀ i, x i ∈ quadGrading m (2 • 1))
    (hsum : ∑ i ∈ s, x i ∈ quadGrading m (2 • 1)) :
    (∑ i ∈ s, HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 2 (x i) (hx i)) =
    HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) 2 (∑ i ∈ s, x i) hsum := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (away_mk_zero_two m j).symm
  | insert i s hi ih =>
      have hxi : x i ∈ quadGrading m (2 • 1) := hx i
      have hxs : ∀ k ∈ s, x k ∈ quadGrading m (2 • 1) := fun k _ => hx k
      have hsum_s : ∑ k ∈ s, x k ∈ quadGrading m (2 • 1) :=
        Submodule.sum_mem _ fun k hk => hxs k hk
      have ih' := ih hsum_s
      rw [Finset.sum_insert hi, ih']
      exact (away_mk_add m j 2 _ _ hxi hsum_s).trans
        (mk_two_cast m j (Finset.sum_insert hi).symm
          ((quadGrading m (2 • 1)).add_mem hxi hsum_s)
          (Submodule.sum_mem _ fun k _ => hx k))

/-! ### §7.E The quotient-level sum split and the core relation -/

/-- **THE QUOTIENT-LEVEL SUM SPLIT** — the quadric form's image splits
at the pair index: the `i₀`-term is `q (X j) * q (X j')` and the rest is
the free-pair sum — and the total is `q (quadricForm m) = 0`. -/
theorem quadForm_sum_split (m : ℕ) (j : Fin (2 * m + 2)) :
    quadQuotientMap m (MvPolynomial.X j) *
        quadQuotientMap m (MvPolynomial.X (quadPartner m j)) +
      ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
        (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
          quadQuotientMap m (MvPolynomial.X
            (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) = 0 := by
  have hform : quadQuotientMap m (quadricForm m) =
      ∑ i : Fin (m + 1),
        (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
          quadQuotientMap m (MvPolynomial.X
            (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) := by
    simp only [quadricForm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
  have hsplit : ∑ i : Fin (m + 1),
      (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
        quadQuotientMap m (MvPolynomial.X
          (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) =
    quadQuotientMap m (MvPolynomial.X ((quadPairIndex m j).castLE (by omega))) *
      quadQuotientMap m (MvPolynomial.X
        (quadPartner m ((quadPairIndex m j).castLE (by omega)))) +
      ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
        (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
          quadQuotientMap m (MvPolynomial.X
            (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) :=
    (Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
      (fun i => quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
        quadQuotientMap m (MvPolynomial.X
          (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))
      (Finset.mem_univ (quadPairIndex m j))).symm
  have hpair : quadQuotientMap m (MvPolynomial.X ((quadPairIndex m j).castLE (by omega))) *
      quadQuotientMap m (MvPolynomial.X
        (quadPartner m ((quadPairIndex m j).castLE (by omega)))) =
    quadQuotientMap m (MvPolynomial.X j) *
      quadQuotientMap m (MvPolynomial.X (quadPartner m j)) := by
    rcases quadPairIndex_pair m j with h | h
    · rw [h]
    · rw [h]
      have hfirst : (quadPairIndex m j).castLE (by omega) = quadPartner m j := by
        have hinv := quadPartner_involution m ((quadPairIndex m j).castLE (by omega))
        rw [h] at hinv
        exact hinv.symm
      rw [hfirst, mul_comm]
  have hzero : quadQuotientMap m (quadricForm m) = 0 :=
    (quadQuotientMap_eq_zero_iff m (quadricForm m)).mpr
      (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl))
  rw [← hpair, ← hsplit, ← hform, hzero]

/-- **THE CORE RELATION** — the partner ratio is the negative free
pair-sum polynomial in the chart map's image:
`q (X j') / q (X j) = -(chartMap (pair sum))`.  The proof: the partner
assignment lifts to degree two against the self-fraction, the chart
map's pair sum collapses to the degree-two fraction of the free-pair
sum, their sum is the fraction of the total (the quotient-level sum
split) — finished through the localization `val` (the dependent
membership argument makes the direct numerator rewrite impossible). -/
theorem quadPartner_relation (m : ℕ) (j : Fin (2 * m + 2)) :
    quadChartAssign m j (quadPartner m j) =
      -(quadChartMap m j (quadPairSum m j)) := by
  have hassign : quadChartAssign m j (quadPartner m j) =
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 1
        (quadQuotientMap m (MvPolynomial.X (quadPartner m j)))
        (quadX_mem_smul_one m (quadPartner m j)) := rfl
  have hterm : ∀ i : Fin (m + 1), i ≠ quadPairIndex m j →
      quadChartMap m j (quadPairTerm m j i) =
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 2
        (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
          quadQuotientMap m (MvPolynomial.X
            (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))
        (SetLike.mul_mem_graded (quadX_mem_smul_one m (i.castLE (by omega)))
          (quadX_mem_smul_one m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) := by
    intro i hine
    obtain ⟨h1, h2, h3, h4⟩ := quadFree_of_ne_pairIndex m j i hine
    have hneg : ¬((i.castLE (by omega)) = j ∨
        (i.castLE (by omega)) = quadPartner m j ∨
        (quadPartner m (i.castLE (by omega))) = j ∨
          (quadPartner m (i.castLE (by omega))) = quadPartner m j) := by
      rintro (r1 | r2 | r3 | r4)
      · exact h1 r1
      · exact h2 r2
      · exact h3 r3
      · exact h4 r4
    show MvPolynomial.aeval (fun e : quadFree m j =>
        quadChartAssign m j (e : Fin (2 * m + 2))) (quadPairTerm m j i) = _
    rw [(show quadPairTerm m j i =
        MvPolynomial.X ⟨(i.castLE (by omega)), h1, h2⟩ *
          MvPolynomial.X ⟨quadPartner m (i.castLE (by omega)), h3, h4⟩ from
      dif_neg hneg)]
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact away_mk_mul m j 1 1
      (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))))
      (quadQuotientMap m (MvPolynomial.X (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))
      (quadX_mem_smul_one m (i.castLE (by omega)))
      (quadX_mem_smul_one m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))
  have hchartsum : quadChartMap m j (quadPairSum m j) =
      HomogeneousLocalization.Away.mk (quadGrading m)
        (quadCoverHomogeneousOneQ m j) 2
        (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
          (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
            quadQuotientMap m (MvPolynomial.X
              (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))))
        (Submodule.sum_mem (quadGrading m (2 • 1)) fun i _ =>
          SetLike.mul_mem_graded (quadX_mem_smul_one m (i.castLE (by omega)))
            (quadX_mem_smul_one m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) := by
    have hsplit : quadPairSum m j =
        quadPairTerm m j (quadPairIndex m j) +
        ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
          quadPairTerm m j i := by
      simp only [quadPairSum]
      exact (Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
        (fun i => quadPairTerm m j i) (Finset.mem_univ _)).symm
    have hsummap : ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
          quadChartMap m j (quadPairTerm m j i) =
        ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase (quadPairIndex m j),
          HomogeneousLocalization.Away.mk (quadGrading m)
            (quadCoverHomogeneousOneQ m j) 2
            (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
              quadQuotientMap m (MvPolynomial.X
                (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))
            (SetLike.mul_mem_graded (quadX_mem_smul_one m (i.castLE (by omega)))
              (quadX_mem_smul_one m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))) :=
      Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_erase.mp hi).1
    rw [hsplit, quadPairTerm_pairIndex, zero_add, map_sum, hsummap]
    exact sum_mk_two m j _ _ (fun i =>
      SetLike.mul_mem_graded (quadX_mem_smul_one m (i.castLE (by omega)))
        (quadX_mem_smul_one m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))
      (Submodule.sum_mem _ fun i _ =>
        SetLike.mul_mem_graded (quadX_mem_smul_one m (i.castLE (by omega)))
          (quadX_mem_smul_one m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))
  have htotal : quadChartAssign m j (quadPartner m j) +
      quadChartMap m j (quadPairSum m j) = 0 := by
    have hmem1 : quadQuotientMap m (MvPolynomial.X (quadPartner m j)) ∈
        quadGrading m (1 • 1) := quadX_mem_smul_one m _
    have hmem2 : quadQuotientMap m (MvPolynomial.X j) ∈ quadGrading m (1 • 1) :=
      quadX_mem_smul_one m _
    have hmemsum : (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase
          (quadPairIndex m j),
          (quadQuotientMap m (MvPolynomial.X (i.castLE (by omega))) *
            quadQuotientMap m (MvPolynomial.X
              (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))))) ∈ quadGrading m (2 • 1) :=
      Submodule.sum_mem _ fun i _ => by
        exact SetLike.mul_mem_graded (quadX_mem_smul_one m _)
          (quadX_mem_smul_one m _)
    rw [hassign, hchartsum, mk_one_lift m j _ hmem1,
      away_mk_add m j 2 _ _ (SetLike.mul_mem_graded hmem1 hmem2) hmemsum]
    apply HomogeneousLocalization.val_injective
      (𝒜 := quadGrading m)
      (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
      mul_comm (quadQuotientMap m (MvPolynomial.X (quadPartner m j)))
        (quadQuotientMap m (MvPolynomial.X j)),
      quadForm_sum_split m j, Localization.mk_zero]
  exact eq_neg_of_add_eq_zero_left htotal

/-! ### §7.F The block identity (the trichotomy and the induction) -/

/-- **THE CHART MAP ON VARIABLES** — the computation rule (the `aeval_X`
rewrite as a THEOREM — the direct defeq route through `eval₂`'s
Quotient lift does not unify at default transparency against the
quotient ring's instance path). -/
private theorem quadChartMap_X (m : ℕ) (j : Fin (2 * m + 2))
    (e : quadFree m j) :
    quadChartMap m j (MvPolynomial.X e) =
      quadChartAssign m j (e : Fin (2 * m + 2)) := by
  show MvPolynomial.aeval (fun e : quadFree m j =>
    quadChartAssign m j (e : Fin (2 * m + 2))) (MvPolynomial.X e) = _
  rw [MvPolynomial.aeval_X]

/-- **THE PER-VARIABLE IDENTITY** — the chart map reads the block
projection of every variable exactly as the ratio assignment does: the
three-way trichotomy (`j` reads `1`, the partner reads the negative
pair sum via the core relation, a free variable reads itself). -/
private theorem quadBlock_identity_var (m : ℕ) (j a : Fin (2 * m + 2)) :
    quadChartMap m j (quadBlockEval m j (MvPolynomial.X a)) =
      quadChartAssign m j a := by
  by_cases haj : a = j
  · rw [haj, quadBlockEval_X_self, map_one]
    exact (mk_self_frac m j).symm
  · by_cases hajp : a = quadPartner m j
    · rw [hajp, quadBlockEval_X_partner, map_neg, quadPartner_relation m j]
    · rw [quadBlockEval_X_free m j a haj hajp, quadChartMap_X m j ⟨a, haj, hajp⟩]

/-- **THE BLOCK IDENTITY** — the chart map of the block projection is
the ratio-assignment evaluation (the polynomial induction over the
per-variable identity). -/
private theorem quadBlock_identity (m : ℕ) (j : Fin (2 * m + 2))
    (t : quadRing m) :
    quadChartMap m j (quadBlockEval m j t) =
      MvPolynomial.aeval (quadChartAssign m j) t := by
  have hC : ∀ c : ℂ, quadBlockEval m j (MvPolynomial.C c) = MvPolynomial.C c := by
    intro c
    rw [show MvPolynomial.C c = algebraMap ℂ (quadRing m) c from rfl,
      (quadBlockEval m j).commutes c, ← MvPolynomial.algebraMap_eq]
  induction t using MvPolynomial.induction_on with
  | C c =>
      rw [hC c,
        show MvPolynomial.C c =
          algebraMap ℂ (MvPolynomial (quadFree m j) ℂ) c from rfl,
        (quadChartMap m j).commutes c, MvPolynomial.aeval_C]
  | add p q hp hq =>
      simp only [map_add]
      rw [hp, hq]
  | mul_X p a hp =>
      simp only [map_mul]
      rw [quadBlock_identity_var m j a, hp, MvPolynomial.aeval_X]

/-! ### §7.G The chart map is surjective -/

/-- **THE CHART MAP IS SURJECTIVE** — every chart element is a
polynomial in the free ratios: `z = mk (q s) / f ^ n` (mk-surjectivity
+ the piece-level lift), and the homogeneous evaluation lemma identifies
the fraction with the ratio-assignment evaluation of `s`, which by the
block identity is the chart map of the block projection of `s`. -/
theorem quadChartMap_surjective (m : ℕ) (j : Fin (2 * m + 2)) :
    Function.Surjective (quadChartMap m j) := by
  intro z
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (quadGrading m) (quadCoverHomogeneousOneQ m j) z
  have han : a ∈ quadGrading m n := by rwa [nsmul_one_eq] at ha
  obtain ⟨t, ht, rfl⟩ := (mem_quadGrading m n a).mp han
  refine ⟨quadBlockEvalQuot m j (quadQuotientMap m t), ?_⟩
  show quadChartMap m j (quadBlockEval m j t) = _
  rw [quadBlock_identity m j t, homogeneous_eval m j n t ht]

/-! ### §7.H The chart retraction (the injectivity kill) -/

/-- **THE CHART RETRACTION** — the away-chart's retraction onto the
free polynomial algebra: the `Localization.awayLift` of the block
projection's quotient descent, through the localization embedding
`val`.  The unit witness: the block projection reads `q (X j)` as `1`. -/
noncomputable def quadChartRetracts (m : ℕ) (j : Fin (2 * m + 2)) :
    HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) →+*
      MvPolynomial (quadFree m j) ℂ :=
  (Localization.awayLift (quadBlockEvalQuot m j).toRingHom
      (quadQuotientMap m (MvPolynomial.X j))
      (isUnit_iff_exists_inv.mpr ⟨1, by
          show quadBlockEvalQuot m j
              (quadQuotientMap m (MvPolynomial.X j)) * 1 = 1
          rw [mul_one, quadBlockEvalQuot_mk, quadBlockEval_X_self]⟩)).comp
    (algebraMap (HomogeneousLocalization.Away (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j)))
      (Localization
        (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))))

/-- **THE RETRACTION'S COMPUTATION RULE** — the retraction reads the
fraction `x / f ^ n` as the block projection of `x` (the awayLift
computation rule: `blockEvalQuot x * 1 ^ n`). -/
theorem quadChartRetracts_mk (m : ℕ) (j : Fin (2 * m + 2)) (n : ℕ)
    (x : quadQuotient m) (hx : x ∈ quadGrading m (n • 1)) :
    quadChartRetracts m j (HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) n x hx) = quadBlockEvalQuot m j x := by
  have hv : (quadBlockEvalQuot m j).toRingHom
      (quadQuotientMap m (MvPolynomial.X j)) * 1 = 1 := by
    show quadBlockEvalQuot m j (quadQuotientMap m (MvPolynomial.X j)) * 1 = 1
    rw [mul_one, quadBlockEvalQuot_mk, quadBlockEval_X_self]
  simp only [quadChartRetracts, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  rw [Localization.awayLift_mk _ _ _ _ hv n, one_pow, mul_one]
  rfl

/-- **THE RETRACTION OF THE CHART MAP IS THE IDENTITY** — the retraction
reads every chart-map value back to its polynomial (the ℂ-structure
case, the additivity, and the single free-variable ratio case — the
retraction's polynomial induction only ever meets the FREE variables). -/
theorem quadChart_retract (m : ℕ) (j : Fin (2 * m + 2))
    (p : MvPolynomial (quadFree m j) ℂ) :
    quadChartRetracts m j (quadChartMap m j p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have hmap : quadChartMap m j (MvPolynomial.C c) =
          HomogeneousLocalization.fromZeroRingHom (quadGrading m)
            (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
            (algebraMap ℂ (quadGrading m 0) c) := by
        show MvPolynomial.aeval (fun e : quadFree m j =>
          quadChartAssign m j (e : Fin (2 * m + 2))) (MvPolynomial.C c) = _
        rw [MvPolynomial.aeval_C]
        rfl
      rw [hmap,
        show HomogeneousLocalization.fromZeroRingHom (quadGrading m)
            (Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
            (algebraMap ℂ (quadGrading m 0) c) =
          HomogeneousLocalization.Away.mk (quadGrading m)
            (quadCoverHomogeneousOneQ m j) 0
            (algebraMap ℂ (quadGrading m 0) c : quadQuotient m)
            (algebraMap ℂ (quadGrading m 0) c).2 from rfl,
        quadChartRetracts_mk m j 0 _ _, quadHzero m c,
        (quadBlockEvalQuot m j).commutes c,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
  | mul_X p e hp =>
      have hchartX := quadChartMap_X m j e
      have hassign : quadChartAssign m j (e : Fin (2 * m + 2)) =
          HomogeneousLocalization.Away.mk (quadGrading m)
            (quadCoverHomogeneousOneQ m j) 1
            (quadQuotientMap m (MvPolynomial.X (e : Fin (2 * m + 2))))
            (quadX_mem_smul_one m (e : Fin (2 * m + 2))) := rfl
      have hfree : quadBlockEval m j
          (MvPolynomial.X (e : Fin (2 * m + 2))) =
          MvPolynomial.X e :=
        quadBlockEval_X_free m j (e : Fin (2 * m + 2)) e.2.1 e.2.2
      rw [map_mul, map_mul, hp, hchartX, hassign,
        quadChartRetracts_mk m j 1 _ _, quadBlockEvalQuot_mk, hfree]

/-- **THE CHART MAP IS INJECTIVE** — the retraction reads every
chart-map value back to its polynomial, so the chart map is
left-cancellable. -/
theorem quadChartMap_injective (m : ℕ) (j : Fin (2 * m + 2)) :
    Function.Injective ⇑(quadChartMap m j) := by
  intro p q hpq
  have h := congrArg (quadChartRetracts m j) hpq
  rw [quadChart_retract, quadChart_retract] at h
  exact h

/-! ## §8 THE EQUIVALENCE AND THE CASCADE -/

/-- **THE CHART EQUIVALENCE** — the chart ring IS the free polynomial
algebra. -/
noncomputable def quadChartEquiv (m : ℕ) (j : Fin (2 * m + 2)) :
    MvPolynomial (quadFree m j) ℂ ≃ₐ[ℂ]
      HomogeneousLocalization.Away (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j)) :=
  AlgEquiv.ofBijective (quadChartMap m j)
    ⟨quadChartMap_injective m j, quadChartMap_surjective m j⟩

/-- The free polynomial algebra is a smooth ℂ-algebra (the pin's
`FormallySmooth` MvPolynomial instance + finite presentation; the free
index type is a subtype of a finite type, so both instances fire). -/
instance quadPolySmooth (m : ℕ) (j : Fin (2 * m + 2)) :
    Algebra.Smooth ℂ (MvPolynomial (quadFree m j) ℂ) :=
  ⟨inferInstance, inferInstance⟩

/-- **THE CHART RING IS SMOOTH** — the F2c battle's per-chart kill: the
chart ring is the free polynomial algebra (the chart equivalence), and
smoothness transports along algebra isomorphisms (the pin's
`Algebra.Smooth.of_equiv`). -/
theorem quadChart_smooth (m : ℕ) (j : Fin (2 * m + 2)) :
    Algebra.Smooth ℂ (HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) :=
  Algebra.Smooth.of_equiv (quadChartEquiv m j)

/-- **THE CHART RING HOM IS SMOOTH** — the consumption form (the §5
square's ring map): `RingHom.Smooth` unfolds against the induced
algebra structure, where the chart smoothness applies. -/
theorem quadChart_ringHom_smooth (m : ℕ) (j : Fin (2 * m + 2)) :
    RingHom.Smooth (quadChartRingHom m j) :=
  quadChart_smooth m j

/-- **THE QUADRIC WORLD IS SMOOTH OVER ℂ** — the F2c gate: the structure
morphism is smooth, at every dimension `m`.  The locality cascade, the
pin's own compiling pattern (the line world's `finiteLine_smoothness`
verbatim under the rename): source-locality at the variable cover
(`iSup_basicOpen_eq_top'`), the per-chart `basicOpenIsoSpec` retype,
the §5 chart square, and the affine criterion
`HasRingHomProperty.Spec_iff`. -/
theorem quadric_smoothness (m : ℕ) :
    Smooth (quadricStructureMap m) := by
  -- THE LOCAL-INSTANCE FORK: the universe is pinned explicitly (the
  -- diagnostic receipt: Quiver.Hom.{0,1} — the world lives at Scheme.{0}),
  -- so the locality instance is synthesized ONCE at the concrete universe
  -- and found locally by every downstream elaboration (the floating-
  -- universe synthesis disease of runs 44963149127/44968228948/44969325482).
  -- THE BY-NAME KILL: the instance is applied BY NAME in @-mode with the
  -- universe explicit (0), bypassing the TC engine's rejected conclusion
  -- unification; the bottom-layer HasRingHomProperty argument is
  -- synthesized in place.
  haveI httl : IsZariskiLocalAtTarget
      (@Smooth : MorphismProperty (Scheme.{0})) :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget.{0} _ _ inferInstance
  -- THE LAST LAYER: the RespectsIso for the per-chart iso-cancellation,
  -- from the AtTarget instance's own parent projection (IsLocalAtTarget
  -- extends RespectsIso).
  haveI hriso : MorphismProperty.RespectsIso
      (@Smooth : MorphismProperty (Scheme.{0})) := httl.toRespects
  haveI hloc : IsZariskiLocalAtSource
      (@Smooth : MorphismProperty (Scheme.{0})) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource.{0} _ _ inferInstance
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) _
    (Proj.iSup_basicOpen_eq_top' (quadGrading m)
      (fun j : Fin (2 * m + 2) => quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousQ m) (quadCoverAdjoin m))).mpr fun j => by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
      (Proj.basicOpenIsoSpec (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one).inv,
      ← CategoryTheory.Category.assoc,
      Proj.basicOpenIsoSpec_inv_ι,
      quadChart_awayι_comp']
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (quadChart_ringHom_smooth m j)

/-! ## Receipts -/

#check quadPartner
#check quadPartner_ne
#check quadPartner_involution
#check quadCoverHomogeneousOneQ
#check quadCoverAdjoin
#check quadBlockEval
#check quadBlockEval_X_self
#check quadBlockEval_X_partner
#check quadBlockEval_X_free
#check quadBlockEval_quadricForm
#check quadBlockEvalQuot
#check quadForm_sum_split
#check quadPartner_relation
#check quadChartMap_surjective
#check quadChartMap_injective
#check quadChartEquiv
#check quadChart_smooth
#check quadChart_awayι_comp'
#check quadric_smoothness

#print axioms quadPartner_involution
#print axioms quadCoverAdjoin
#print axioms quadBlockEval_quadricForm
#print axioms quadForm_sum_split
#print axioms quadPartner_relation
#print axioms quadChart_awayι_comp'
#print axioms quadChartMap_surjective
#print axioms quadChartMap_injective
#print axioms quadChart_smooth
#print axioms quadric_smoothness

end GSTQuadricSmoothness

end

/-! ## DRAFT STATUS

The exact transposition of the CI-green `GSTFiniteLineSmoothness.lean`
(wave 2.3) from the cross-monomial quotient to the split-quadric
quotient, with the new reflection-partner mechanism:

* the partner is the REFLECTION `2m+1-j` (the quadric's own pairing),
  not the parity block of the line world;
* the chart ring is a free polynomial algebra in the `2m` FREE
  variables (the line world's single partner ratio generalizes to the
  free ratios), with the partner ratio a POLYNOMIAL in the free ones —
  the core relation rides the away-fraction arithmetic (the degree
  lift through the self-fraction) plus the quotient-level sum split of
  the form, finished through the localization `val`;
* the retraction's polynomial induction only ever meets the free
  variables (the line world's property, preserved), so the injectivity
  kill is the line world's proof verbatim under the rename.

Kernel-checked by the CI lane `gst-quadric-world.yml` on push (repo
law: no local Lean, CI owns compilation).  This module is the F2c slab
of the genuine quadric world carrier; the world bundle is
`GSTQuadricWorld.lean` (this same strike). -/
