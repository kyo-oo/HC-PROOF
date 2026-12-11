# WAVE 14 — LANE 14-b BATTLE DRAFT: THE AMBIENT SUBSPACE SOURCES (banked, not yet registered)

**Status:** DRAFT — the module `GSTAmbientSubspaceSource.lean` below is fully designed
from CI-green templates + pin-verified API; it is NOT yet registered as a spine root.
The next round registers it as a NEW ROOT after `"GSTAmbientRankOneClosure"` and runs
the CI repair loop.  Target: the honest codimension-p linear-subspace source at
`projectiveWorld n` for every `1 ≤ p ≤ n` — the generic point of `{x₀ = … = x_{p-1} = 0}`
with `Order.coheight = p`, the native subspace cycle `[ℙ^{n-p}]`, and the derived
seed machinery for the lane-14-a rank-one rows.

## The verified battle plan (three CI-green templates + the pin)

1. **The kernel equality** — transposed from `GSTFiniteLinePointAlgebra.lean`
   (`ker_blockProjClosedAt` route, lines 448-679).  The substitution
   `σ_p := eval₂Hom (algebraMap) (fun i => if i.val < p then 0 else X i)` is an
   ENDOMORPHISM, so the template's section collapses to `id` and the keystone
   congruence is `q - σ_p q ∈ J_p` (one `MvPolynomial.ringHom_ext` + `Ideal.Quotient.eq`
   battle).  Then: `mem_subspaceIdeal_iff`, `subspaceIdeal_isPrime` (via `map_mul` +
   `mul_eq_zero` in the domain), relevance `X ⟨p⟩ ∉ J_p`, homogeneity
   (`Ideal.homogeneous_span` + `isHomogeneous_X` witnesses, the `quadIdeal_isHomogeneous`
   mirror).

2. **The Proj point** — the `separatorSuccessorPoint` assembly pattern
   (`GSTClassicalHodgeProjectiveSeparatorSuccessorPoint.lean:183-210`):
   `⟨⟨J_p, isHomogeneous⟩, isPrime, not_irrelevant_le⟩ : projectiveSpace n`.

3. **The coheight** — `Order.coheight η_p = p`:
   * LOWER: the variable tower `η_p < η_{p-1} < … < η_0` (strict by
     `mem_subspaceIdeal_iff` at both levels) + `Order.coheight_add_one_le` (pin:306)
     induction + `Order.coheight_eq_zero.mpr IsMax` at the base (η_0 = the
     generic point: everything above it with ideal ⊥ is itself, by the bridge +
     ideal-antisymmetry).
   * UPPER: `Order.coheight_le` (pin:192) over every `LTSeries` with head η_p; the
     ascending points give a strictly descending chain of homogeneous primes from
     `J_p` (via the bridge mirror `projective_le_iff_prime_reverse_le`,
     `GSTClassicalHodgeSeparatorRelativeCover.lean:45-56` — the 10-line Mathlib-only
     proof mirrored locally to keep the cone lean); each strict step drops the height
     (`Ideal.height_strict_mono_of_isPrime_of_isPrime` — corpus-green at
     `GSTClassicalHodgeSeparatorPrimeCover.lean:67-69` with `FiniteHeight` inferable in
     the Noetherian polynomial ring); the top is `ht(J_p) ≤ p` by Krull
     (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset` — corpus-green at
     `GSTClassicalHodgeProjectiveSeparatorHeightOne.lean:99`; membership by the
     self-minimality `simpa using hspan` idiom of the same file).

4. **The cycle** — `ambientSubspaceCycle n p hp := codimensionPointCycle
   (projectiveWorld n).X p ⟨η_p, coheight⟩ : codimensionCycles (projectiveWorld n).X p`
   (the `projectiveWorld_carrier` rfl bridge), feeding the lane-14-a rank-one rows'
   seed parameter.

## The Lean draft (module `GSTAmbientSubspaceSource.lean`)

```lean
import Mathlib
import GSTAmbientRankOneClosure

/-!
# WAVE 14 — LANE 14-b: THE AMBIENT LINEAR-SUBSPACE SOURCES
The honest codimension-p source at every ambient projective world: the generic
point of the linear subspace {x₀ = … = x_{p-1} = 0} ⊆ ℙⁿ with coheight exactly p
(the height of the homogeneous prime ⟨x₀,…,x_{p-1}⟩, by the tower and Krull), the
native subspace cycle [ℙ^{n-p}], and the CodimensionPoint certificate.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTProjectiveHodgeBigrading
open GSTAmbientRankOneClosure
open TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] specializationOrder

namespace GSTAmbientSubspaceSource

/-! ## §1 The substitution and the linear-subspace ideal -/

abbrev subspaceRing (n : ℕ) : Type := MvPolynomial (Fin (n + 1)) ℂ

def subspaceIdeal (n p : ℕ) (hp : p ≤ n) : Ideal (subspaceRing n) :=
  Ideal.span (Set.range fun i : Fin p => (MvPolynomial.X ⟨i.val, by omega⟩ : subspaceRing n))

def subspaceVarFamily (n p : ℕ) : Fin (n + 1) → subspaceRing n :=
  fun a => if a.val < p then 0 else (MvPolynomial.X a : subspaceRing n)

/-- σ_p — the substitution killing the first p variables. -/
def subspaceProj (n p : ℕ) : subspaceRing n →+* subspaceRing n :=
  MvPolynomial.eval₂Hom (algebraMap ℂ (subspaceRing n)) (subspaceVarFamily n p)

theorem subspaceProj_X_lt (n p : ℕ) {a : Fin (n + 1)} (ha : a.val < p) :
    subspaceProj n p (MvPolynomial.X a) = 0 := by
  rw [subspaceProj, MvPolynomial.eval₂Hom_X', subspaceVarFamily, if_pos ha]

theorem subspaceProj_X_ge (n p : ℕ) {a : Fin (n + 1)} (ha : ¬ a.val < p) :
    subspaceProj n p (MvPolynomial.X a) = MvPolynomial.X a := by
  rw [subspaceProj, MvPolynomial.eval₂Hom_X', subspaceVarFamily, if_neg ha]

theorem mem_subspaceIdeal_of_var {n p : ℕ} (hp : p ≤ n) {a : Fin (n + 1)}
    (ha : a.val < p) : (MvPolynomial.X a : subspaceRing n) ∈ subspaceIdeal n p hp := by
  refine Ideal.subset_span ⟨(⟨a.val, ha⟩ : Fin p), ?_⟩
  have haidx : (⟨a.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext rfl
  rw [haidx]

theorem subspaceIdeal_le_ker (n p : ℕ) (hp : p ≤ n) :
    subspaceIdeal n p hp ≤ RingHom.ker (subspaceProj n p) := by
  rw [subspaceIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [RingHom.mem_ker]
  exact subspaceProj_X_lt n p i.isLt

/-- THE KEYSTONE CONGRUENCE (the ker_blockProjClosedAt template, section := id). -/
theorem sub_subspaceProj_mem (n p : ℕ) (hp : p ≤ n) (q : subspaceRing n) :
    q - subspaceProj n p q ∈ subspaceIdeal n p hp := by
  have hagree : (Ideal.Quotient.mk (subspaceIdeal n p hp)).comp
      (subspaceProj n p) = Ideal.Quotient.mk (subspaceIdeal n p hp) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun a => ?_
    · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, ← MvPolynomial.algebraMap_eq]
    · rw [RingHom.comp_apply]
      by_cases h : a.val < p
      · have hgen : (MvPolynomial.X a : subspaceRing n) - subspaceProj n p (MvPolynomial.X a) ∈
            subspaceIdeal n p hp := by
          rw [subspaceProj_X_lt n p h, sub_self]; exact Submodule.zero_mem _
        exact ((Ideal.Quotient.eq (I := subspaceIdeal n p hp)).mpr hgen).symm
      · have hgen : (MvPolynomial.X a : subspaceRing n) - subspaceProj n p (MvPolynomial.X a) ∈
            subspaceIdeal n p hp := by
          rw [subspaceProj_X_ge n p h, sub_self]; exact Submodule.zero_mem _
        exact ((Ideal.Quotient.eq (I := subspaceIdeal n p hp)).mpr hgen).symm
  have happ := DFunLike.congr_fun hagree q
  have hz : Ideal.Quotient.mk (subspaceIdeal n p hp)
      (q - subspaceProj n p q) = 0 := by
    rw [map_sub, ← happ, sub_self]
  rw [← map_zero (Ideal.Quotient.mk (subspaceIdeal n p hp))] at hz
  exact (Ideal.Quotient.eq (I := subspaceIdeal n p hp)).mp hz

theorem ker_subspaceProj (n p : ℕ) (hp : p ≤ n) :
    RingHom.ker (subspaceProj n p) = subspaceIdeal n p hp := by
  apply le_antisymm
  · intro t ht
    rw [RingHom.mem_ker] at ht
    have hcongr := sub_subspaceProj_mem n p hp t
    rwa [ht, sub_zero] at hcongr
  · exact subspaceIdeal_le_ker n p hp

theorem mem_subspaceIdeal_iff (n p : ℕ) (hp : p ≤ n) (q : subspaceRing n) :
    q ∈ subspaceIdeal n p hp ↔ subspaceProj n p q = 0 := by
  rw [← ker_subspaceProj n p hp]; exact RingHom.mem_ker

theorem subspaceIdeal_isPrime (n p : ℕ) (hp : p ≤ n) :
    (subspaceIdeal n p hp).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : subspaceRing n) ∈ subspaceIdeal n p hp := by
      rw [htop]; trivial
    have hz := (mem_subspaceIdeal_iff n p hp 1).mp h1
    rw [map_one] at hz
    exact one_ne_zero hz
  · intro x y hxy
    have hx : subspaceProj n p (x * y) = 0 :=
      (mem_subspaceIdeal_iff n p hp _).mp hxy
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with h | h
    · exact Or.inl ((mem_subspaceIdeal_iff n p hp _).mpr h)
    · exact Or.inr ((mem_subspaceIdeal_iff n p hp _).mpr h)

theorem subspaceIdeal_isHomogeneous (n p : ℕ) (hp : p ≤ n) :
    (subspaceIdeal n p hp).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := by
  refine Ideal.homogeneous_span _ _ fun q hq => ?_
  obtain ⟨i, rfl⟩ := hq
  exact ⟨1, (mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ _)⟩

theorem X_p_not_mem_subspaceIdeal (n p : ℕ) (hp : p ≤ n) :
    (MvPolynomial.X ⟨p, by omega⟩ : subspaceRing n) ∉ subspaceIdeal n p hp := by
  intro hmem
  have hz := (mem_subspaceIdeal_iff n p hp _).mp hmem
  rw [subspaceProj_X_ge n p (by omega)] at hz
  exact MvPolynomial.X_ne_zero hz

/-! ## §2 The projective point of the subspace -/

/-- The linear-subspace generic point of ℙⁿ, as a point of Proj. -/
noncomputable def subspacePoint (n : ℕ) (p : ℕ) (hp : p ≤ n) : projectiveSpace n where
  asHomogeneousIdeal := ⟨subspaceIdeal n p hp, subspaceIdeal_isHomogeneous n p hp⟩
  isPrime := subspaceIdeal_isPrime n p hp
  not_irrelevant_le := by
    intro hbad
    have h1 : (HomogeneousIdeal.irrelevant (ProjectiveGrading n)).toIdeal ≤
        subspaceIdeal n p hp := hbad
    have hmem : (MvPolynomial.X ⟨p, by omega⟩ : subspaceRing n) ∈ subspaceIdeal n p hp := by
      have hx := HomogeneousIdeal.mem_irrelevant_of_mem (ProjectiveGrading n)
        (by omega : (0 : ℕ) < 1) (MvPolynomial.isHomogeneous_X ℂ _)
      exact h1 hx
    exact X_p_not_mem_subspaceIdeal n p hp hmem

theorem subspacePoint_asHomogeneousIdeal_toIdeal (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    (subspacePoint n p hp).asHomogeneousIdeal.toIdeal = subspaceIdeal n p hp := rfl

/-! ## §3 The order bridge (local mirror, Mathlib-only) -/

theorem subspacePoint_le_iff (n : ℕ) {a b : projectiveSpace n} :
    a ≤ b ↔ b.asHomogeneousIdeal.toIdeal ≤ a.asHomogeneousIdeal.toIdeal := by
  rw [specializationOrder_iff_specializes]
  have key : ∀ (a b : ProjectiveSpectrum (ProjectiveGrading n)),
      a ∈ closure ({b} : Set (ProjectiveSpectrum (ProjectiveGrading n))) ↔
        b.asHomogeneousIdeal.toIdeal ≤ a.asHomogeneousIdeal.toIdeal := by
    intro a b
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.mem_zeroLocus _ _ _
  exact key a b

/-! ## §4 The coheight tower and Krull bound (THE BATTLE) -/

-- LOWER BOUND: induction over the tower subspacePoint n p < subspacePoint n (p-1)
--   with Order.coheight_add_one_le (pin:306); base coheight (subspacePoint n 0) = 0
--   via Order.coheight_eq_zero.mpr IsMax (the generic point of the whole space).
-- UPPER BOUND: Order.coheight_le (pin:192) over every LTSeries s with s.head =
--   subspacePoint: each strict ascent gives a strictly smaller homogeneous prime
--   (the bridge), heights drop strictly (Ideal.height_strict_mono_of_isPrime_of_isPrime),
--   ht(J_p) ≤ p by Ideal.height_le_card_of_mem_minimalPrimes_span_finset over the
--   p-element variable finset (self-minimality), so s.length ≤ p.

theorem subspacePoint_coheight (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    Order.coheight (subspacePoint n p hp) = p := by
  sorry -- THE BATTLE: the two bounds, per the §4 plan above

/-! ## §5 The CodimensionPoint and the subspace cycle -/

noncomputable def ambientSubspaceCodimensionPoint (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    CodimensionPoint (projectiveWorld n).X p :=
  ⟨subspacePoint n p hp, subspacePoint_coheight n p hp⟩

noncomputable def ambientSubspaceCycle (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    codimensionCycles (projectiveWorld n).X p :=
  codimensionPointCycle (projectiveWorld n).X p (ambientSubspaceCodimensionPoint n p hp)

end GSTAmbientSubspaceSource
end -- noncomputable section
```

(The `sorry` at `subspacePoint_coheight` is the DECLARED battle site — the draft is
banked as a battle plan, NOT pushed as a compiling module; it must be filled before
any registration.  Everything above the battle site is drafted from verified-green
templates and is expected to survive CI with only name-repair rounds.)

## Addendum (post-lane-14-a agents E-1/E-2/E-3, banked same round)

**LTSeries API (E-1, pin-verified):** element access via `s i` (CoeFun → toFun) or
`s.toFun ⟨j, _⟩`; the step field: `s.step : ∀ i : Fin length, toFun i.castSucc <
toFun i.succ`; `head` is defeq `toFun ⟨0, _⟩`; `RelSeries.singleton` available.

**The corrected tower step (E-2) — insert in §3 after `subspacePoint_le_iff`:**

```lean
theorem subspacePoint_lt_of_ideal_lt (n : ℕ) {k p : ℕ} (hk : k ≤ n) (hp : p ≤ n)
    (hkp : k < p) : subspacePoint n p hp < subspacePoint n k hk := by
  have hle : subspacePoint n p hp ≤ subspacePoint n k hk := by
    rw [subspacePoint_le_iff, subspacePoint_asHomogeneousIdeal_toIdeal,
      subspacePoint_asHomogeneousIdeal_toIdeal, subspaceIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_subspaceIdeal_of_var hp (lt_trans i.isLt hkp)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1 : (subspacePoint n p hp).asHomogeneousIdeal.toIdeal
      = (subspacePoint n k hk).asHomogeneousIdeal.toIdeal := by rw [heq]
  rw [subspacePoint_asHomogeneousIdeal_toIdeal,
    subspacePoint_asHomogeneousIdeal_toIdeal] at h1
  have hmem : (MvPolynomial.X ⟨k, by omega⟩ : subspaceRing n) ∈ subspaceIdeal n p hp :=
    mem_subspaceIdeal_of_var hp hkp
  rw [h1] at hmem
  have hz := (mem_subspaceIdeal_iff n k hk _).mp hmem
  rw [subspaceProj_X_ge n k (by omega)] at hz
  exact MvPolynomial.X_ne_zero hz
```

**The `hne` discharge verdict (E-3):** the FULL `ProjectiveDegreeTraceSemantics`
instance at the ambient world is strictly harder than the cohomology core (cup
products + degree theory are unformalized here) — do NOT build it.  The honest
cheap route: a REDUCED one-weight trace (only `trace p`, `pointDegree p`, its
positivity, and the single compat equation at the subspace point) delivers
`hne` at `(n, p)` in three lines via `cycleClass_ne_zero_of_effective_presentation`.

**Instantiation sites for lane 14-a's closure (E-5):** (1) `projectiveWorld n`,
`p = 0` — the wave-13 `canonicalAmbientWeightZeroFiberBasis` + the wave-11 seed
nonvanishing already give `hrank = 1` + `hne` (immediate); (2) the 14-b subspace
sites at `1 ≤ p ≤ n` (after the coheight battle + the reduced trace); (3) the
finite-line world at `p = 1` (the sphere point-class receipts).

## The named repair risks (for the CI loop)

1. `MvPolynomial.eval₂Hom_X'` exact name (fallback: `eval₂Hom_X` / the `aeval` route).
2. `MvPolynomial.ringHom_ext` vs `algHom_ext` (fallback: switch to
   `aeval` + `algHom_ext` + `mkₐ` — the exact template machinery).
3. `rintro _ ⟨i, rfl⟩` over the `Fin p`-indexed range (flat rcases pattern).
4. `Ideal.Quotient.eq` orientation (`mk x = mk y ↔ x - y ∈ I`).
5. `Ideal.homogeneous_span` argument shape (the `quadIdeal_isHomogeneous` mirror).
6. The irrelevant-membership route in `not_irrelevant_le` (`mem_irrelevant_of_mem` shape).
7. The tower's `Fin` literal juggling (`by omega` inside terms with `hp` in scope).
8. The `LTSeries` surgery: `s.head`, `s.toFun ⟨j, _⟩`, `s.step j` field names, the
   ENat casts (`ENat.coe_le_coe`, `exact_mod_cast`).
9. The `FiniteHeight` instances for the intermediate primes (infer vs derive).
10. The `height_le_card_of_mem_minimalPrimes_span_finset` membership (the
    self-minimality `simpa using hspan` idiom + the Finset-image-vs-range set equality).

## Registration plan (next round)

Fill the §4 battle; append `"GSTAmbientSubspaceSource"` after `"GSTAmbientRankOneClosure"`
in the lakefile roots; regenerate the inventory in the same commit; run the repair
loop; then the derived corollaries: the subspace cycle feeds the lane-14-a rows'
`Z` parameter at `(n, p)`, and the remaining named classical input per ambient chart
reduces to `hrank` (the Betti one-dimensionality) + `hne` (the fundamental-class
nonvanishing of the constructed subspace cycle) — the degree-trace route
(`cycleClass_ne_zero_of_effective_presentation`) is the named candidate for
discharging `hne` next.
