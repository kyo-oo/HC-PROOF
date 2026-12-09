import GSTCardinalTernaryCapacity
import GSTHilbertFamilyReturn

/-! The cardinal-capacity law lands on the unchanged original-X
permanent source, recursive wave, and strict correspondence word.
Distinct residue labels, rather than prescribed unit targets, drive
the source extraction. -/

noncomputable section
open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTCardinalTernaryCapacity GSTHilbertFamilyReturn
open GSTNativeWorldtraceSourceReturn GSTPersistentHilbertReturn

namespace GSTCardinalTernaryGeometryReturn

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ} {S : Type*}

/-- Count enough recurrent integral labels across marked genuine
geometric worlds, without targeting any residue in advance. Actual
return to the original geometry then constructs every native cycle. -/
theorem originalX_sources_of_cardinal_capacity (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3^n < Nat.card (recurrentLabels J.negligible b U)) :
    ∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = x.1 := by
  let A := AlgebraicHodgeSubspace V H p
  have hu := units_of_recurrent_capacity J.negligible J.mono J.natUnion
    b U A returnLaw hcapacity
  have hs : Function.Surjective A.subtype := by
    apply actual_source_of_unit_digit_sources A.subtype b
    intro j
    obtain ⟨d, hd⟩ := hu j
    exact ⟨⟨b j + (3 : ℚ) • integerPacket b d, hd⟩, d, rfl⟩
  intro x
  obtain ⟨a, ha⟩ := hs x
  have hm : x ∈ A := by rw [← ha]; exact a.property
  change x ∈ AlgebraicHodgeSubspace V H p at hm
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  exact hm

/-- Returned native sources are permanent Sigma packets on the original
chart, not substitute classes in an artificial vector space. -/
theorem originalX_sigma_of_cardinal_capacity (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3^n < Nat.card (recurrentLabels J.negligible b U))
    (x : ClassicalHodgeFiber V H p) :
    ∃ packet : GSTPermanentGeometryReserve.PermanentSigma,
      H.cycleClass p (GSTPermanentGeometryReserve.birth (V,p) packet) = x.1 := by
  obtain ⟨Z,hZ⟩ := originalX_sources_of_cardinal_capacity n J b U returnLaw hcapacity x
  refine ⟨GSTPermanentGeometryReserve.encode (V,p) Z, ?_⟩
  rw [GSTPermanentGeometryReserve.birth_encode, hZ]

/-- Once enough cardinal labels land, the original successor word
uses the actual seed, rather than a prescribed set of unit cycles. -/
theorem originalX_cyclic_of_cardinal_capacity (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3^n < Nat.card (recurrentLabels J.negligible b U))
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  classical
  obtain ⟨Z,hZ⟩ := originalX_sources_of_cardinal_capacity n J b U
    returnLaw hcapacity (b 0)
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  let R : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} →
      RealizedFiniteClosedCorrespondence V H p := Subtype.val
  have hR (r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
      (R r).HodgeCompatible := r.property
  obtain ⟨C,_,_,_,hc⟩ := strictNativeFrame n b b.coord hdual R hR hT Z hZ
  exact ⟨C,hc.mpr b.span_eq⟩

/-- The SAME strict D-fold can be certified directly by the number of
distinct integral ternary labels in its permanent forced wave span.
No second geometric operator, basis source, or selector is assumed. -/
theorem strictPermanent_cyclic_of_cardinal_capacity (n : ℕ)
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hcapacity : 3^n < Nat.card (nativeResidueSpace b
      (Submodule.span ℚ (Set.range
        (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))))) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range
    (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))
  have htop := residueSpace_top_of_capacity b U hcapacity
  have hu := unit_of_residueSpace_top b U htop
  apply GSTHodgeProofSpine.cyclic_of_native_worldtrace_unit_orbit C b
  intro j
  obtain ⟨d,hd⟩ := hu j
  refine ⟨b j + (3 : ℚ) • integerPacket b d, ?_, d, rfl⟩
  change _ ∈ U at hd
  rw [← GSTPermanentGeometryReserve.forcedWave_span_eq_orbit C.hodgeOperator
    C.seed C.hodgeOrbit rfl (fun _ => rfl)]
  exact hd

#print axioms originalX_sources_of_cardinal_capacity
#print axioms originalX_sigma_of_cardinal_capacity
#print axioms originalX_cyclic_of_cardinal_capacity
#print axioms strictPermanent_cyclic_of_cardinal_capacity

end GSTCardinalTernaryGeometryReturn
