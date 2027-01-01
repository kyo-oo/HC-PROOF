import GSTRulingProjectorsRealized
import GLMSingleWord

/-!
# GLM (Session 036) — the Round-5 ruling word is a rank-one word

GLM-PROPOSED instantiation of the Mathlib-only laws in `GLMSingleWord` against the owner's
own definitions. The owner's fold operator is literally a matrix unit
(`quadricFoldOperatorOf = LinearMap.smulRight f β`, GSTQuadricRulingLetterSupply.lean:139-140)
and `rulingCompositePair_cohomologyOperator` (GSTRulingProjectorsRealized.lean:357-370)
identifies the cohomology operator of the Round-5 word `P₁ ∘ S ∘ P₀` with it.

Consequences kernel-checked here: the Krylov span of the fold operator from any seed lies
in `span {z, β}`, and any certificate whose word operator is a rank-one operator is cyclic
only on a Hodge fibre of rank at most two.
-/

noncomputable section

open scoped BigOperators
open AlgebraicGeometry GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTQuadricWorld GSTQuadricRulingLetterSupply

namespace GLMRulingFold

/-- From any seed `z`, the whole Krylov span of the owner's fold operator lies in
`span {z, β}` (the instance of `GLMSingleWord.smulRight_span_le`). -/
theorem quadricFoldOperator_span_le
    (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (z : RationalSingularCohomology A (2 * m)) :
    Submodule.span ℚ (Set.range (fun n => ((quadricFoldOperator m A α β hαβ) ^ n) z)) ≤
      Submodule.span ℚ
        (Set.range (![z, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
  GLMSingleWord.smulRight_span_le _ β z

/-- Every member of a certificate's Hodge orbit is a power of the word operator applied to
the seed class. -/
theorem hodgeOrbit_val_eq_pow
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (C : RealizedCorrespondenceKrylovCertificate V H p) (n : ℕ) :
    (C.hodgeOrbit n).1 =
      (((realizedWordPair C.word).cohomologyOperator) ^ n) (H.cycleClass p C.seedCycle) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (realizedWordPair C.word).cohomologyOperator (C.hodgeOrbit n).1 = _
      rw [ih, pow_succ', Module.End.mul_apply]

/-- **Obstruction on any rank-one word.** A certificate whose word operator is a rank-one
operator `v ↦ f v • β` is cyclic only on a Hodge fibre of rank at most two. In particular
the Round-5 ruling word, whose cohomology operator is `quadricFoldOperator`, can be cyclic
only at fibres of rank at most two. -/
theorem rank_le_two_of_cyclic_rank_one
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (f : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (β : RationalSingularCohomology H.analytification (2 * p))
    (he : (realizedWordPair C.word).cohomologyOperator = LinearMap.smulRight f β)
    (hcyc : C.IsKrylovCyclic) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) ≤ 2 := by
  classical
  have key : ∀ x : ClassicalHodgeFiber V H p,
      x ∈ Submodule.span ℚ (Set.range C.hodgeOrbit) →
      (x : RationalSingularCohomology H.analytification (2 * p)) ∈
        Submodule.span ℚ (Set.range (![H.cycleClass p C.seedCycle, β] :
          Fin 2 → RationalSingularCohomology H.analytification (2 * p))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        rw [hodgeOrbit_val_eq_pow C n, he]
        exact (GLMSingleWord.smulRight_span_le
          (F := RationalSingularCohomology H.analytification (2 * p)) f β
          (H.cycleClass p C.seedCycle)) (Submodule.subset_span ⟨n, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ _ hx
  have hle : (rationalHodgeSubspace (H.hodgeBigrading p)) ≤
      Submodule.span ℚ (Set.range (![H.cycleClass p C.seedCycle, β] :
        Fin 2 → RationalSingularCohomology H.analytification (2 * p))) := by
    rintro y hy
    exact key ⟨y, hy⟩ (by rw [hcyc]; exact Submodule.mem_top)
  haveI hfin : FiniteDimensional ℚ (Submodule.span ℚ (Set.range
      (![H.cycleClass p C.seedCycle, β] :
        Fin 2 → RationalSingularCohomology H.analytification (2 * p)))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range (![H.cycleClass p C.seedCycle, β] :
      Fin 2 → RationalSingularCohomology H.analytification (2 * p)))
  have h2 := Submodule.finrank_mono (R := ℚ) hle
  have hcard := finrank_span_le_card (R := ℚ) (Set.range (![H.cycleClass p C.seedCycle, β] :
    Fin 2 → RationalSingularCohomology H.analytification (2 * p)))
  have hcr : Fintype.card (Set.range (![H.cycleClass p C.seedCycle, β] :
      Fin 2 → RationalSingularCohomology H.analytification (2 * p))) ≤ 2 := by
    simpa using Fintype.card_range_le (![H.cycleClass p C.seedCycle, β] :
      Fin 2 → RationalSingularCohomology H.analytification (2 * p))
  rw [Set.toFinset_card] at hcard
  have hg : Module.finrank ℚ ↥(ClassicalHodgeFiber V H p) =
      Module.finrank ℚ ↥(rationalHodgeSubspace (H.hodgeBigrading p)) := rfl
  omega

#print axioms quadricFoldOperator_span_le
#print axioms hodgeOrbit_val_eq_pow
#print axioms rank_le_two_of_cyclic_rank_one

end GLMRulingFold
