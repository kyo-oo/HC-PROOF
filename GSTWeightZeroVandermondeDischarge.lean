import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTClassicalHodgeCodimensionZeroFundamentalCycle
import GSTFinitePointHodgeData
import GSTVandermondeKrylov

/-!
# The multi-component weight-zero discharge (Wave 6, lane 6-b-ii)

The committed `GSTWeightZeroUniversalDischarge` closes every MONOGENIC
weight-`0` chart (the seed cycle's class alone generating the fiber) and
explicitly defers the multi-component case (`pi_0 >= 2`).  This module is
that deferred increment in CONDITIONAL form, produced by gluing the
pure-algebra Vandermonde-Krylov engine of lane 6-b-i (module
`GSTVandermondeKrylov`) to the realized-correspondence certificate
machinery of the Krylov finale.

## What is proven here (the reduction ONLY)

If a weight-`0` chart carries

* a finite component-model basis `B` of the degree-`0` rational singular
  cohomology,
* ONE Hodge-compatible realized closed correspondence `R` whose
  cohomological operator acts diagonally on `B` with pairwise DISTINCT
  rational eigenvalues (the single-letter shape of a family of
  per-component projector letters), and
* a native codimension-`0` seed cycle `Z` whose class has ALL basis
  coordinates nonzero (the augmentation-type input),

then the one-letter realized word `[(1, R)]` with `Z` as seed is a
Krylov-cyclic certificate: the weight-`0` chart closes.  The proof
consumes `GSTVandermondeKrylov.krylov_span_eq_top_of_basis_diagonal`,
which delivers the AMBIENT orbit span `⊤` from the diagonal-distinct
action and the all-nonzero seed coordinates (the classical Vandermonde
argument).  This module contributes only the certificate construction
and the transport of the ambient saturation down to the fiber subtype
of `IsKrylovCyclic`.

## Honesty labels (every hypothesis is a named geometric input)

NONE of the following is proven here; each is an explicit hypothesis of
the discharge: the existence of the letter `R` and its Hodge
compatibility `hR`; the diagonal-distinct action `hdiag`/`hdist` (the
per-component projector assembly); and the seed's all-nonzero coordinate
property `hseed` (the classical augmentation input).  With these named
inputs the multi-component weight-`0` charts close CONDITIONALLY; the
inputs themselves remain the operator-supply frontier's obligations.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTFinitePointHodgeData

namespace GSTWeightZeroVandermondeDischarge

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}

/-! ## §1 The one-letter word operator

A one-letter weighted word `[(1, R)]` folds, by the additive
`realizedWordPair` recursion, to `1 • R.operatorPair + 0`; its
cohomological operator is therefore the letter's own operator.  The
`rfl` step goes through the definitionally-transparent structure
instances of `CycleClassOperatorPair.add`, `.smul` and `.zero` and the
`rfl`-proven `operatorPair_cohomology`. -/

/-- The cohomology operator of the one-letter word `[(1, R)]` is exactly
the letter's cohomology operator. -/
theorem oneLetter_word_cohomologyOperator
    (R : RealizedFiniteClosedCorrespondence V H 0) :
    (realizedWordPair ([(1, R)] : RealizedCorrespondenceWord V H 0)).cohomologyOperator
      = R.cohomologyOperator := by
  have h1 :
      (realizedWordPair ([(1, R)] : RealizedCorrespondenceWord V H 0)).cohomologyOperator
        = (1 : ℚ) • R.cohomologyOperator + 0 := rfl
  rw [h1, one_smul, add_zero]

/-! ## §2 The one-letter Vandermonde certificate

The certificate shape mirrors `emptyWordSeedCertificate` from the
committed weight-zero discharge, with the single Hodge-compatible letter
in place of the empty word.  The `word_hodge` obligation reduces via §1
to the letter's own Hodge compatibility `hR`; the seed side is carried
by the given cycle `Z` with its Hodge membership `hZ`. -/

/-- The one-letter realized word with the augmentation seed cycle.  The
word acts by the letter's cohomology operator, so Hodge preservation of
the word operator IS the letter's Hodge compatibility `hR`. -/
noncomputable def oneLetterVandermondeCertificate
    (R : RealizedFiniteClosedCorrespondence V H 0)
    (hR : R.HodgeCompatible)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0)) :
    RealizedCorrespondenceKrylovCertificate V H 0 where
  word := [(1, R)]
  word_hodge := by
    intro alpha
    rw [oneLetter_word_cohomologyOperator R]
    exact hR alpha
  seedCycle := Z
  seed_hodge := hZ

/-! ## §3 The orbit bridge

`hodgeOrbit` is the subtype Krylov orbit `seed, O seed, O (O seed), …`
with `O` the word's cohomology operator (file: `hodgeOrbit 0 = C.seed`,
`hodgeOrbit (n + 1) = C.hodgeOperator (C.hodgeOrbit n)`, and
`C.hodgeOperator alpha = ⟨O alpha.1, _⟩`).  The one-letter certificate
therefore realizes, at the ambient level, exactly the power orbit of
the seed class under `O`. -/

/-- The Hodge orbit of the one-letter certificate IS the ambient Krylov
power orbit of the seed class under the one-letter word operator. -/
theorem oneLetter_hodgeOrbit_eq_krylov
    (R : RealizedFiniteClosedCorrespondence V H 0)
    (hR : R.HodgeCompatible)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0))
    (k : ℕ) :
    ((oneLetterVandermondeCertificate R hR Z hZ).hodgeOrbit k).1 =
    ((realizedWordPair ([(1, R)] : RealizedCorrespondenceWord V H 0)).cohomologyOperator ^ k)
      (H.cycleClass 0 Z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show (realizedWordPair ([(1, R)] : RealizedCorrespondenceWord V H 0)).cohomologyOperator
          ((oneLetterVandermondeCertificate R hR Z hZ).hodgeOrbit k).1
        = ((realizedWordPair ([(1, R)] : RealizedCorrespondenceWord V H 0)).cohomologyOperator
            ^ (k + 1)) (H.cycleClass 0 Z)
      rw [ih, pow_succ']
      exact (Module.End.mul_apply _ _ _).symm

/-! ## §4 The multi-component weight-zero discharge

The Vandermonde engine gives the ambient span of the power orbit as
`⊤`; the transport below pushes that saturation into the fiber subtype:
every fiber element `x` has its ambient body in the ambient span, a
`Submodule.span_induction` on the power orbit exhibits a fiber witness
`z` with `z.1 = x.1` lying in the subtype span of the Hodge orbit, and
`Subtype.ext` identifies `z` with `x`. -/

/-- **THE MULTI-COMPONENT WEIGHT-`0` DISCHARGE (CONDITIONAL).**  Given a
finite component-model basis, one Hodge-compatible realized letter acting
diagonally on the basis with distinct rational eigenvalues, and a seed
cycle with all-nonzero basis coordinates, the one-letter certificate is
Krylov-cyclic.  All geometric inputs (letter existence, Hodge
compatibility, the diagonal-distinct projector action, the augmentation
coordinate condition) are named hypotheses; none is proven here. -/
theorem exists_cyclic_certificate_of_vandermonde_weight_zero
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    {ι : Type} [Fintype ι]
    (B : Module.Basis ι ℚ (RationalSingularCohomology H.analytification 0))
    (R : RealizedFiniteClosedCorrespondence V H 0)
    (hR : R.HodgeCompatible)
    (lam : ι → ℚ)
    (hdist : ∀ i j : ι, lam i = lam j → i = j)
    (hdiag : ∀ i : ι, R.cohomologyOperator (B i) = lam i • B i)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0))
    (hseed : ∀ i : ι, (B.repr (H.cycleClass 0 Z)) i ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic := by
  refine ⟨oneLetterVandermondeCertificate R hR Z hZ, ?_⟩
  show Submodule.span ℚ
      (Set.range (oneLetterVandermondeCertificate R hR Z hZ).hodgeOrbit) = ⊤
  apply top_unique
  intro x _
  have hspan : Submodule.span ℚ
      (Set.range fun k : ℕ =>
        (R.cohomologyOperator ^ k) (H.cycleClass 0 Z)) = ⊤ :=
    GSTVandermondeKrylov.krylov_span_eq_top_of_basis_diagonal
      B R.cohomologyOperator lam hdist hdiag (H.cycleClass 0 Z) hseed
  have hx1 : x.1 ∈ Submodule.span ℚ
      (Set.range fun k : ℕ =>
        (R.cohomologyOperator ^ k) (H.cycleClass 0 Z)) := by
    rw [hspan]
    exact Submodule.mem_top
  have key : ∀ w : RationalSingularCohomology H.analytification 0,
      w ∈ Submodule.span ℚ
        (Set.range fun k : ℕ =>
          (R.cohomologyOperator ^ k) (H.cycleClass 0 Z)) →
      ∃ z : ClassicalHodgeFiber V H 0,
        z.1 = w ∧ z ∈ Submodule.span ℚ
          (Set.range (oneLetterVandermondeCertificate R hR Z hZ).hodgeOrbit) := by
    intro w hw
    refine Submodule.span_induction
      (p := fun y _ => ∃ z : ClassicalHodgeFiber V H 0,
        z.1 = y ∧ z ∈ Submodule.span ℚ
          (Set.range (oneLetterVandermondeCertificate R hR Z hZ).hodgeOrbit))
      ?_ ?_ ?_ ?_ hw
    · intro y hy
      obtain ⟨k, hk⟩ := Set.mem_range.1 hy
      exact ⟨(oneLetterVandermondeCertificate R hR Z hZ).hodgeOrbit k,
        by
          rw [oneLetter_hodgeOrbit_eq_krylov R hR Z hZ k,
            oneLetter_word_cohomologyOperator R]
          exact hk,
        Submodule.subset_span ⟨k, rfl⟩⟩
    · exact ⟨0, rfl, Submodule.zero_mem _⟩
    · intro u v _ _ hp hq
      obtain ⟨zp, hzp1, hzp2⟩ := hp
      obtain ⟨zq, hzq1, hzq2⟩ := hq
      exact ⟨zp + zq,
        by
          show zp.1 + zq.1 = u + v
          rw [hzp1, hzq1],
        Submodule.add_mem _ hzp2 hzq2⟩
    · intro q y _ hp
      obtain ⟨zp, hzp1, hzp2⟩ := hp
      exact ⟨q • zp,
        by
          show q • zp.1 = q • y
          rw [hzp1],
        Submodule.smul_mem _ q hzp2⟩
  obtain ⟨z, hz1, hzmem⟩ := key x.1 hx1
  have hzx : z = x := Subtype.ext hz1
  subst hzx
  exact hzmem

/-! ## §5 The family weight-`0` slice

The same configuration packaged per chart: a family of Hodge data plus
the full Vandermonde weight-`0` configuration at every carrier closes
every weight-`0` chart of the family.  This is pure ∀-introduction
through §4. -/

/-- The full named-geometric-input configuration of the multi-component
weight-`0` Vandermonde discharge at one chart. -/
def HasVandermondeWeightZeroChart
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) : Prop :=
  ∃ ι : Type, ∃ hι : Fintype ι,
    ∃ B : Module.Basis ι ℚ (RationalSingularCohomology H.analytification 0),
    ∃ R : RealizedFiniteClosedCorrespondence V H 0,
    ∃ lam : ι → ℚ,
      (∀ i j : ι, lam i = lam j → i = j) ∧
      R.HodgeCompatible ∧
      (∀ i : ι, R.cohomologyOperator (B i) = lam i • B i) ∧
      ∃ Z : codimensionCycles V.X 0,
        (H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0)) ∧
        (∀ i : ι, (B.repr (H.cycleClass 0 Z)) i ≠ 0)

/-- **THE FAMILY WEIGHT-`0` SLICE.**  If every carrier of the data family
carries the named Vandermonde weight-`0` configuration, then every
weight-`0` chart of the family closes. -/
theorem weight_zero_vandermonde_family_slice
    (data : ∀ V : SmoothProjectiveComplexScheme, HodgeBigradedBettiData V)
    (h : ∀ V : SmoothProjectiveComplexScheme,
        HasVandermondeWeightZeroChart V (data V)) :
    ∀ V : SmoothProjectiveComplexScheme,
      ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) 0, C.IsKrylovCyclic := by
  intro V
  obtain ⟨ι, hι, B, R, lam, hdist, hR, hdiag, Z, hZ, hseed⟩ := h V
  exact @exists_cyclic_certificate_of_vandermonde_weight_zero V (data V) ι hι B R hR lam
    hdist hdiag Z hZ hseed

#print axioms oneLetter_word_cohomologyOperator
#print axioms oneLetter_hodgeOrbit_eq_krylov
#print axioms exists_cyclic_certificate_of_vandermonde_weight_zero
#print axioms weight_zero_vandermonde_family_slice

end GSTWeightZeroVandermondeDischarge

end
