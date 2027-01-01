import GSTSUniversalRead
import GSTCanonicalGenuineFamily

/-!
A scalar test for genuine letters on the original scheme. In the canonical
family a failure of the orbit law either gives a source detector or takes
place in a fiber already equal to the entire native range.
-/
noncomputable section
namespace GSTSConstructionField.QuantaFlux.Return
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTNativeCodimensionCyclePresentation GSTNativeActualPulseRange
open GSTHodgeProofSpine GSTCanonicalGenuineFamily
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTSConstructionField.QuantaFlux.UniversalRead
set_option maxHeartbeats 8000000

section
variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
local notation "E" => RationalSingularCohomology H.analytification (2*p)
local notation "U" => rationalHodgeSubspace (H.hodgeBigrading p)
local notation "Z" => codimensionCycles V.X p
variable {n : ℕ} (z : Fin n → codimensionCycles V.X p)

/-- The test pays every geometric multiplicity through nativeOperator. -/
def score (q : Fin n → E →ₗ[ℚ] ℚ) (R : RealizedFiniteClosedCorrespondence V H p) : ℚ :=
  ∑ i : Fin n, q i (H.cycleClass p (R.geometry.nativeOperator p (z i)))

theorem score_eq (F : (Fin n → E) →ₗ[ℚ] ℚ) (R : RealizedFiniteClosedCorrespondence V H p) :
    score H p z (fun i => F.comp (slot H p i)) R =
      F (readout H p z R.cohomologyOperator) := by
  rw [split_slots H p F]
  unfold score
  apply Finset.sum_congr rfl
  intro i _
  rw [R.cycleClass_natural]
  rfl

/-- A nonzero response on any finite signed word comes from a single
letter already in that very word. -/
theorem select_letter (q : Fin n → E →ₗ[ℚ] ℚ) (W : RealizedCorrespondenceWord V H p)
    (hit : (∑ i : Fin n, q i ((realizedWordPair W).cohomologyOperator
      (H.cycleClass p (z i)))) ≠ 0) :
    ∃ (a : ℚ) (R : RealizedFiniteClosedCorrespondence V H p),
      (a,R) ∈ W ∧ a ≠ 0 ∧ score H p z q R ≠ 0 := by
  induction W with
  | nil =>
    exfalso
    apply hit
    apply Finset.sum_eq_zero
    intro i _
    exact map_zero (q i)
  | cons a w ih =>
    obtain ⟨t,R⟩ := a
    by_cases first : t * score H p z q R = 0
    · have tail : (∑ i : Fin n, q i ((realizedWordPair w).cohomologyOperator
          (H.cycleClass p (z i)))) ≠ 0 := by
        intro zero
        apply hit
        change (∑ i : Fin n, q i ((t • R.cohomologyOperator +
          (realizedWordPair w).cohomologyOperator) (H.cycleClass p (z i)))) = 0
        simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
          smul_eq_mul,Finset.sum_add_distrib,zero,add_zero,← Finset.mul_sum]
        simpa only [score,R.cycleClass_natural] using first
      obtain ⟨s,S,mem,ne,ok⟩ := ih tail
      exact ⟨s,S,List.mem_cons_of_mem _ mem,ne,ok⟩
    · exact ⟨t,R,by simp,fun eq => first (by rw [eq,zero_mul]),
        fun eq => first (by rw [eq,mul_zero])⟩

/-- Two native classes and a fixed read per pulse. The sum is zero
even when a single correspondence moves every pulse. -/
structure Cancellation (c : Z) (q : Fin n → E →ₗ[ℚ] ℚ) : Prop where
  live : H.cycleClass p c ≠ 0
  independent : H.cycleClass p (∑ i, q i (H.cycleClass p c) • z i) ∉
    Submodule.span ℚ {H.cycleClass p c}
  zero : ∀ R : RealizedFiniteClosedCorrespondence V H p, score H p z q R = 0

theorem cancellation_of_block (b c : Z) (g : E →ₗ[ℚ] ℚ) (F : (Fin n → E) →ₗ[ℚ] ℚ)
    (h : Blocked H p z b c g F) :
    Cancellation H p z c (fun i => F.comp (slot H p i)) := by
  have outside := (extract_cycle H p z b c g F h).outside
  rw [pull_apply] at outside
  refine ⟨h.output.2,outside,?_⟩
  intro R
  rw [score_eq]
  have single := h.silent [(1,R)]
  change F (readout H p z ((1 : ℚ) • R.cohomologyOperator + 0)) = 0 at single
  rwa [one_smul,add_zero] at single

/-- The other alternative has an independently visible Hodge direction
and a detector killing every genuine native cycle. -/
def Missing : Prop :=
  ∃ (α : ClassicalHodgeFiber V H p) (r : E →ₗ[ℚ] ℚ),
    r α.val = 1 ∧ ∀ a : Z, r (H.cycleClass p a) = 0

theorem missing_of_out (α : ClassicalHodgeFiber V H p)
    (out : α.val ∉ LinearMap.range (H.cycleClass p)) : Missing H p := by
  obtain ⟨r,blind,see⟩ := exists_linearFunctional_separating_submodule _ _ out
  refine ⟨α,(r α.val)⁻¹ • r,inv_mul_cancel₀ see,?_⟩
  intro a
  rw [LinearMap.smul_apply,blind _ ⟨a,rfl⟩,smul_zero]
end

section
variable (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : ℕ)
local notation "H" => canonicalGenuineFamilyOf inp V
local notation "E" => RationalSingularCohomology (H).analytification (2*p)
local notation "U" => rationalHodgeSubspace ((H).hodgeBigrading p)
local notation "Z" => codimensionCycles V.X p
local notation "d" => Module.finrank ℚ (ClassicalHodgeFiber V H p)

theorem native_le : LinearMap.range ((H).cycleClass p) ≤ U := by
  rintro _ ⟨a,rfl⟩
  exact canonical_algebraic_is_hodge inp V p a

theorem range_of_no_missing (ok : ¬ Missing H p) :
    LinearMap.range ((H).cycleClass p) = U := by
  refine le_antisymm (native_le inp V p) ?_
  intro x hx
  exact Classical.byContradiction fun h => ok (missing_of_out H p ⟨x,hx⟩ h)

/-- A witness includes the entire determining pulse list. Every actual
endomorphism graph is tested, independently of any extension off range. -/
def Obstruction : Prop :=
  Missing H p ∨
    (LinearMap.range ((H).cycleClass p) = U ∧
    ∃ (z : Fin d → Z) (c : Z) (q : Fin d → E →ₗ[ℚ] ℚ),
      Bank H p z ∧ Cancellation H p z c q ∧
      ∀ f : ComplexSchemeEndomorphism V,
        score H p z q (canonicalGraphLetter inp V f p) = 0)

/-- The chart needs finite dimension only on the independently defined
Hodge fiber. No native dimension or basis cycles are supplied. -/
theorem inspect_chart [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∨
    Obstruction inp V p := by
  classical
  by_cases miss : Missing H p
  · exact Or.inr (Or.inl miss)
  have eq := range_of_no_missing inp V p miss
  let _ : FiniteDimensional ℚ (LinearMap.range ((H).cycleClass p)) :=
    Submodule.finiteDimensional_of_le (native_le inp V p)
  have bank : ∃ z : Fin d → Z, Bank H p z := by
    have make := build H p
    rw [eq] at make
    exact make
  obtain ⟨z,hz⟩ := bank
  rcases chart H p z hz with yes|⟨α,out⟩|⟨b,c,g,F,h⟩
  · exact Or.inl yes
  · exact False.elim (miss (missing_of_out H p α out))
  · have bad := cancellation_of_block H p z b c g F h
    exact Or.inr (Or.inr ⟨eq,z,c,_,hz,bad,fun f =>
      bad.zero (canonicalGraphLetter inp V f p)⟩)

#print axioms select_letter
#print axioms cancellation_of_block
#print axioms inspect_chart
end

/-- The success branch is the repository's original universal statement.
If it fails, the obstruction occurs at a definite original V and grade. -/
theorem family_alternative (inp : ClassicalG0Inputs)
    (finite : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      FiniteDimensional ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    GSTHypothesis (canonicalGenuineFamilyOf inp) ∨
    ∃ (V : SmoothProjectiveComplexScheme) (p : ℕ), Obstruction inp V p := by
  classical
  by_cases bad : ∃ (V : SmoothProjectiveComplexScheme) (p : ℕ), Obstruction inp V p
  · exact Or.inr bad
  left
  intro V p
  let _ := finite V p
  exact (inspect_chart inp V p).resolve_right (fun h => bad ⟨V,p,h⟩)

#print axioms family_alternative
end GSTSConstructionField.QuantaFlux.Return
