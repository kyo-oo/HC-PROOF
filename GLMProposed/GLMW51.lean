/-
GLMW5-1.lean — GLM-PROPOSED, unchecked (worker W5-1, Wave 5: the canonical bigrading).

GLM-PROPOSED unchecked. Typed against the repository's actual definitions
(`GSTGeometricRealizationStage2G.lean`, `GSTPositiveDimensionalLiveCoreKit.lean`,
`GSTClassicalHodgeFiberedCosmology.lean`, `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean`,
`GSTHypothesisBBHSAssembler.lean`, `GSTHodgeTriangularDischarge.lean`,
`GSTCanonicalGenuineFamily.lean`, `GSTUniversalGenuineClosure.lean`) plus Mathlib. Checking
requires the pinned Lean/Mathlib toolchain, which this worker was not permitted to run.
Every declaration below is GLM-PROPOSED: none is a statement of the owner. The file contains
no proof placeholder, no kernel-bridging tactic, no native decision procedure, no new
postulate, no changed target, no image-defined target and no renamed completeness premise.
The target `GSTHypothesis (canonicalGenuineFamilyOf inp)` is not redefined or restated.

THE DEGENERATE-BIGRADING FACT — the dual of the owner's pure-`(p,p)` reading
(`purePPBigrading`, `GSTProjectiveHodgeBigrading.lean:130-134`, whose `(p,p)`-component
is `⊤` at EVERY carrier). With the ZERO `(p,p)`-component:
* §1 the rational Hodge fibre `rationalHodgeSubspace D` is `⊥` (any carrier, any weight);
* §2 the chart Hodge statement `rationalHodgeSubspace (H.hodgeBigrading p) ≤ range` is
  true by `bot_le`, and every class of the fibre is represented by the zero cycle;
* §3 the fibre is subsingleton, EVERY certificate is Krylov-cyclic, and in particular the
  owner's two empty-word certificates (`GSTHodgeProofSpine.zeroWordCertificate`;
  `emptyWordSeedCertificate` on the zero cycle) are cyclic — the weight-`p` chart of the
  orbit law holds for free, for the canonical family as well, at any zero-diagonal weight;
* §4 the reading is unavailable at weight `0` unless the degree-`0` cohomology vanishes.
-/
import Mathlib
import GSTUniversalGenuineClosure
import GSTFinitePointHodgeData
import GSTPositiveDimensionalLiveCoreKit

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTCanonicalGenuineFamily

namespace GLMW5

/-! ## §1 Zero diagonal ⇒ zero fibre -/

/-- GLM-PROPOSED. Generalises the owner's `rationalHodgeSubspace_stash_eq_bot`
(`GSTPositiveDimensionalLiveCoreKit.lean:239-252`) from the stash engine to ANY
bigrading: a `⊥` diagonal pulls back to `⊥` because the complexification map is
injective (`complexificationMapQ_injective`, `:144`). No positivity of `p` is used. -/
theorem rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot
    {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ] {p : ℕ}
    (D : HodgeBigrading VQ (2 * p)) (hbot : D.ppComponent = ⊥) :
    rationalHodgeSubspace D = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hv' : complexificationMapQ VQ v ∈ D.ppComponent :=
    (mem_rationalHodgeSubspace_iff D v).mp hv
  rw [hbot] at hv'
  have hzero : complexificationMapQ VQ v = 0 := (Submodule.mem_bot ℂ).mp hv'
  have h0 : complexificationMapQ VQ v = complexificationMapQ VQ 0 := by
    rw [map_zero]
    exact hzero
  exact GSTPositiveDimensionalLiveCoreKit.complexificationMapQ_injective h0

/-- GLM-PROPOSED. The Hodge fibre of a datum is the zero subspace at every weight
whose bigrading has zero diagonal. -/
theorem classicalHodgeFiber_eq_bot_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : (H.hodgeBigrading p).ppComponent = ⊥) :
    ClassicalHodgeFiber V H p = ⊥ :=
  rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot _ hbot

/-! ## §2 The chart Hodge statement is then true by construction -/

/-- GLM-PROPOSED. The `p`-slice of `BigradedBettiHodgeStatement`
(`GSTGeometricRealizationStage2G.lean:152-157`), which is literally the body of
`ChartHodgeStatement` (`GSTStratificationGate.lean:115-118`), holds for free at a
zero-diagonal weight: `⊥ ≤ range`. -/
theorem chartHodge_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : (H.hodgeBigrading p).ppComponent = ⊥) :
    rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p) := by
  rw [rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot _ hbot]
  exact bot_le

/-- GLM-PROPOSED. Element form (one weight of `EveryHodgeClassIsRationalAlgebraic`,
`GSTClassicalHodgeExactClayStatement.lean:49-54`): the zero cycle represents every
class of the zero fibre. -/
theorem exists_cycle_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : (H.hodgeBigrading p).ppComponent = ⊥)
    (alpha : RationalSingularCohomology H.analytification (2 * p))
    (halpha : alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = alpha := by
  rw [rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot _ hbot] at halpha
  have h0 : alpha = 0 := (Submodule.mem_bot ℚ).mp halpha
  exact ⟨0, by rw [map_zero, h0]⟩

/-! ## §3 The empty word is cyclic -/

/-- GLM-PROPOSED. A zero diagonal makes the Hodge fibre subsingleton. -/
theorem subsingleton_hodgeFiber_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : (H.hodgeBigrading p).ppComponent = ⊥) :
    Subsingleton (ClassicalHodgeFiber V H p) := by
  have h : rationalHodgeSubspace (H.hodgeBigrading p) = ⊥ :=
    rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot _ hbot
  refine ⟨fun a b => ?_⟩
  have ha : a.1 = (0 : RationalSingularCohomology H.analytification (2 * p)) := by
    apply (Submodule.mem_bot ℚ).mp
    rw [← h]
    exact a.2
  have hb : b.1 = (0 : RationalSingularCohomology H.analytification (2 * p)) := by
    apply (Submodule.mem_bot ℚ).mp
    rw [← h]
    exact b.2
  exact Subtype.ext (ha.trans hb.symm)

/-- GLM-PROPOSED. EVERY certificate is Krylov-cyclic on a subsingleton fibre (the owner's
dead-branch body `GSTHypothesisBBHSAssembler.lean:93-98`, stated for an arbitrary
certificate rather than for the zero-word one). -/
theorem isKrylovCyclic_of_subsingleton_hodgeFiber
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hsub : Subsingleton (ClassicalHodgeFiber V H p))
    (C : RealizedCorrespondenceKrylovCertificate V H p) :
    C.IsKrylovCyclic := by
  letI := hsub
  apply top_unique
  intro x _
  rw [Subsingleton.elim x 0]
  exact Submodule.zero_mem _

/-- GLM-PROPOSED. THE EMPTY WORD IS CYCLIC AT A ZERO-DIAGONAL WEIGHT: the owner's
zero-word certificate (`GSTHodgeTriangularDischarge.lean:56-71`) is cyclic. -/
theorem zeroWordCertificate_isKrylovCyclic_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : (H.hodgeBigrading p).ppComponent = ⊥) :
    (GSTHodgeProofSpine.zeroWordCertificate V H p).IsKrylovCyclic :=
  isKrylovCyclic_of_subsingleton_hodgeFiber
    (subsingleton_hodgeFiber_of_ppComponent_eq_bot hbot) _

/-- GLM-PROPOSED. The empty-word seed certificate on the zero cycle
(`emptyWordSeedCertificate`, `GSTUniversalGenuineClosure.lean:116-130`) is cyclic too. -/
theorem emptyWordSeedCertificate_isKrylovCyclic_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : (H.hodgeBigrading p).ppComponent = ⊥) :
    (GSTUniversalGenuineClosure.emptyWordSeedCertificate (0 : codimensionCycles V.X p)
      (by
        rw [map_zero, rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot _ hbot]
        exact Submodule.zero_mem _)).IsKrylovCyclic :=
  isKrylovCyclic_of_subsingleton_hodgeFiber
    (subsingleton_hodgeFiber_of_ppComponent_eq_bot hbot) _

/-- GLM-PROPOSED. The weight-`p` chart of the orbit law holds for free at any
zero-diagonal weight. -/
theorem exists_cyclic_certificate_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : (H.hodgeBigrading p).ppComponent = ⊥) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic :=
  GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber
    (subsingleton_hodgeFiber_of_ppComponent_eq_bot hbot)

/-- GLM-PROPOSED. At the CANONICAL FAMILY: the weight-`p` chart of
`NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamilyOf inp V)`
(`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`) holds for free at every weight where the
input record's bigrading has zero diagonal. The constraint that excludes this reading is
not a Lean field of `ClassicalG0Inputs`; it is the field docstring
(`GSTCanonicalGenuineFamily.lean:219-229`). -/
theorem exists_cyclic_certificate_canonical_of_ppComponent_eq_bot
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hbot : (inp.hodgeBigrading V p).ppComponent = ⊥) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) p,
      C.IsKrylovCyclic :=
  exists_cyclic_certificate_of_ppComponent_eq_bot
    (H := canonicalGenuineFamilyOf inp V) hbot

/-! ## §4 The degenerate reading is unavailable at weight `0` on a live carrier -/

/-- GLM-PROPOSED. At weight `0` the fibre is forced to be everything
(`rationalHodgeSubspace_eq_top_of_degree_zero`, `GSTFinitePointHodgeData.lean:460-476`),
so a zero diagonal forces the whole degree-`0` cohomology to vanish: the zero-diagonal
reading can only live at positive weights or at dead carriers. -/
theorem subsingleton_cohomology_zero_of_ppComponent_eq_bot
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (hbot : (H.hodgeBigrading 0).ppComponent = ⊥) :
    Subsingleton (RationalSingularCohomology H.analytification 0) := by
  refine ⟨fun a b => ?_⟩
  have h : rationalHodgeSubspace (H.hodgeBigrading 0) = ⊥ :=
    rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot _ hbot
  rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero H] at h
  have hz := (Submodule.eq_bot_iff _).mp h
  exact (hz a Submodule.mem_top).trans (hz b Submodule.mem_top).symm

end GLMW5
