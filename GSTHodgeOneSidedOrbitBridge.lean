import GSTHodgeTriangularDischarge
import GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale

/-! Existing GST left-finite certificates can be tried against the exact
original-X target, without strengthening the geometry to a right-finite
projection or imposing a model carrier. Two tests exclude invalid candidate
letters before a rank calculation. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeFiniteClosedCorrespondence GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

private noncomputable def oneSidedLetter (C : OneSidedKrylovCertificate V H p) :
    RealizedFiniteClosedCorrespondence V H p :=
  ⟨C.correspondence, C.cohomologyOperator, C.realizesOnPoints⟩

@[simp] private theorem singleton_cohomology (C : OneSidedKrylovCertificate V H p) :
    (realizedWordPair [(1, oneSidedLetter C)]).cohomologyOperator = C.cohomologyOperator := by
  simp [realizedWordPair, CycleClassOperatorPair.add, CycleClassOperatorPair.smul,
    CycleClassOperatorPair.zero, oneSidedLetter]

/-- The one-sided word has exactly one genuine left-finite letter, with the
same native seed and the same cohomological action. -/
noncomputable def singletonCertificate (C : OneSidedKrylovCertificate V H p) :
    RealizedCorrespondenceKrylovCertificate V H p where
  word := [(1, oneSidedLetter C)]
  word_hodge := by
    intro a
    rw [singleton_cohomology]
    exact C.preservesHodge a
  seedCycle := C.seedCycle
  seed_hodge := C.seedHodge

private theorem singleton_step (C : OneSidedKrylovCertificate V H p)
    (a : ClassicalHodgeFiber V H p) :
    (singletonCertificate C).hodgeOperator a = C.hodgeOperator a := by
  apply Subtype.ext
  change (realizedWordPair [(1, oneSidedLetter C)]).cohomologyOperator a.1 =
    C.cohomologyOperator a.1
  rw [singleton_cohomology]

theorem singleton_hodgeOrbit (C : OneSidedKrylovCertificate V H p) (n : ℕ) :
    (singletonCertificate C).hodgeOrbit n = C.hodgeOrbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (singletonCertificate C).hodgeOperator ((singletonCertificate C).hodgeOrbit n) =
      C.hodgeOperator (C.hodgeOrbit n)
    rw [ih, singleton_step]

/-- Cyclicity of the one-sided route is exactly cyclicity of its embedding,
not a replacement of the native GST premise. -/
theorem singleton_cyclic_iff (C : OneSidedKrylovCertificate V H p) :
    (singletonCertificate C).IsKrylovCyclic ↔ C.IsKrylovCyclic := by
  have hOrbit : (singletonCertificate C).hodgeOrbit = C.hodgeOrbit :=
    funext (singleton_hodgeOrbit C)
  unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic OneSidedKrylovCertificate.IsKrylovCyclic
  rw [hOrbit]

theorem gst_of_oneSided_candidates
    (h : ∀ p, ∃ C : OneSidedKrylovCertificate V H p, C.IsKrylovCyclic) :
    NativeGSTSingleFoldOrbitLaw V H := by
  intro p
  obtain ⟨C, hc⟩ := h p
  exact ⟨singletonCertificate C, (singleton_cyclic_iff C).mpr hc⟩

/-- Even when a proposed carrier is left-finite, a point-selective transition
cannot be a realized letter if it separates two equal input cycle classes.
This is a statement about a particular letter, not every possible word. -/
theorem no_realization_of_equal_class_pair
    (K : FiniteClosedCorrespondence V) (x y : CodimensionPoint V.X p)
    (heq : H.cycleClass p (codimensionPointCycle V.X p x) =
      H.cycleClass p (codimensionPointCycle V.X p y))
    (hneq : H.cycleClass p (K.nativePointImage p x) ≠ H.cycleClass p (K.nativePointImage p y)) :
    ¬ ∃ T, K.RealizesAmbientOnPoints (H := H) (p := p) T := by
  rintro ⟨T, hT⟩
  exact hneq ((hT x).trans ((congrArg (fun a => T a) heq).trans (hT y).symm))

/-- Product-type carriers with an infinite family over one source point
cannot supply a finite-left letter. The obstruction is not right finiteness. -/
theorem no_infinite_left_family (K : FiniteClosedCorrespondence V)
    {ι : Type*} [Infinite ι] (x : V.X) (f : ι → K.carrier)
    (hf : Function.Injective f) (hleft : ∀ i, K.left (f i) = x) : False := by
  have hsub : Set.range f ⊆ K.leftFiber x := by
    rintro _ ⟨i, rfl⟩
    exact hleft i
  exact (Set.infinite_range_of_injective hf).not_finite ((K.leftFiber_finite' x).subset hsub)

#print axioms gst_of_oneSided_candidates
#print axioms no_realization_of_equal_class_pair
#print axioms no_infinite_left_family

end GSTHodgeProofSpine
