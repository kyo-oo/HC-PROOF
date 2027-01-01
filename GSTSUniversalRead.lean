import GSTSWordFusion
import GSTSNativeFlux

/-!
A fixed list of physical S pulses for all words and all proposed transfers.
The list is built before the transfer, the detector and the word.
-/
noncomputable section
namespace GSTSConstructionField.QuantaFlux.UniversalRead
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTNativeCodimensionCyclePresentation GSTNativeActualPulseRange
open GSTHodgeProofSpine GSTPermanentDivision.S
open GSTSConstructionField.QuantaFlux.Native GSTSConstructionField.QuantaFlux.Fusion
set_option maxHeartbeats 8000000

variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
local notation "E" => RationalSingularCohomology H.analytification (2*p)
local notation "U" => rationalHodgeSubspace (H.hodgeBigrading p)
local notation "Z" => codimensionCycles V.X p
local notation "dA" => Module.finrank ℚ (LinearMap.range (H.cycleClass p))

/-- Each test is a genuine physical pulse on X with at most two points.
The determining property only concerns classes of actual cycles. -/
structure Bank {n : ℕ} (z : Fin n → Z) : Prop where
  physical : ∀ i, z i ∈ pulseSet V p ∧ ReducedPair V p (z i)
  determines : ∀ P : Submodule ℚ E,
    (∀ i, H.cycleClass p (z i) ∈ P) → LinearMap.range (H.cycleClass p) ≤ P

theorem build [FiniteDimensional ℚ (LinearMap.range (H.cycleClass p))] :
    ∃ z : Fin dA → Z, Bank H p z := by
  let B : ℕ → ℕ → Submodule ℚ E := fun _ _ => ⊥
  obtain ⟨x,hx,full⟩ := saturate V p (H.cycleClass p) B
  let t := birth V p (H.cycleClass p) B x
  refine ⟨fun i => t i.val,fun i => ⟨(hx i.val).1,
    birth_two_points V p (H.cycleClass p) B x i.val⟩,?_⟩
  intro P hp
  have prefix_le (m : ℕ) (hm : m ≤ dA) : past V p (H.cycleClass p) B x m ≤ P := by
    induction m with
    | zero => exact bot_le
    | succ m ih =>
      rw [past_succ]
      refine sup_le (ih (Nat.le_of_succ_le hm)) (Submodule.span_le.mpr ?_)
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact hp ⟨m,hm⟩
  exact le_trans (le_of_eq (full dA le_rfl).symm) (prefix_le dA le_rfl)

variable {n : ℕ} (z : Fin n → codimensionCycles V.X p)

def readout (D : Module.End ℚ E) : Fin n → E :=
  fun i => D (H.cycleClass p (z i))

/-- The subspace consists of actual word responses, with no saturation
by closure, limits, or additional geometric compositions. -/
def responses : Submodule ℚ (Fin n → E) where
  carrier := {r | ∃ W : RealizedCorrespondenceWord V H p,
    readout H p z (realizedWordPair W).cohomologyOperator = r}
  zero_mem' := ⟨[],by funext i; rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    refine ⟨A ++ B,?_⟩
    rw [realizedWordPair_append_cohomology]
    rfl
  smul_mem' := by
    rintro q _ ⟨A,rfl⟩
    refine ⟨scaleRealizedWord q A,?_⟩
    rw [scaleRealizedWord_cohomology]
    rfl

theorem all_cycles (hz : Bank H p z) (A B : Module.End ℚ E)
    (h : readout H p z A = readout H p z B) :
    ∀ y : Z, A (H.cycleClass p y) = B (H.cycleClass p y) := by
  have sub : LinearMap.range (H.cycleClass p) ≤ LinearMap.ker (A - B) := by
    apply hz.determines
    intro i
    rw [LinearMap.mem_ker,LinearMap.sub_apply]
    exact sub_eq_zero.mpr (congrFun h i)
  intro y
  have e := LinearMap.mem_ker.mp (sub ⟨y,rfl⟩)
  rw [LinearMap.sub_apply] at e
  exact sub_eq_zero.mp e

/-- A single scalar test rejects every proposed word at once. The test
uses the same finite list of native pulses for every candidate D. -/
theorem uniform (hz : Bank H p z) (D : Module.End ℚ E)
    (gap : ∀ W : RealizedCorrespondenceWord V H p,
      ∃ y : Z, (realizedWordPair W).cohomologyOperator (H.cycleClass p y) ≠
        D (H.cycleClass p y)) :
    ∃ F : (Fin n → E) →ₗ[ℚ] ℚ,
      F (readout H p z D) = 1 ∧
      ∀ W : RealizedCorrespondenceWord V H p,
        F (readout H p z (realizedWordPair W).cohomologyOperator) = 0 := by
  have out : readout H p z D ∉ responses H p z := by
    rintro ⟨W,hW⟩
    obtain ⟨y,hy⟩ := gap W
    exact hy (all_cycles H p z hz _ _ hW y)
  obtain ⟨q,blind,see⟩ := exists_linearFunctional_separating_submodule _ _ out
  refine ⟨(q (readout H p z D))⁻¹ • q,?_,?_⟩
  · exact inv_mul_cancel₀ see
  · intro W
    rw [LinearMap.smul_apply,blind _ ⟨W,rfl⟩,smul_zero]

#print axioms build
#print axioms uniform

/-- The third alternative contains evidence on native cycles, including
an exact commuting square, and one scalar read valid against ALL words. -/
structure Blocked (b c : Z) (g : E →ₗ[ℚ] ℚ) (F : (Fin n → E) →ₗ[ℚ] ℚ) : Prop where
  input : H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0
  output : H.cycleClass p c ∈ U ∧ H.cycleClass p c ≠ 0
  sends : (transferPair H p g c).cycleOperator b = c
  square : ∀ x, (transferPair H p g c).cycleOperator
    ((transferPair H p g c).cycleOperator x) = 0
  squareClass : ∀ x, (transferPair H p g c).cohomologyOperator
    ((transferPair H p g c).cohomologyOperator x) = 0
  active : F (readout H p z (transferPair H p g c).cohomologyOperator) = 1
  silent : ∀ W : RealizedCorrespondenceWord V H p,
    F (readout H p z (realizedWordPair W).cohomologyOperator) = 0

/-- No seed or positive dimension is assumed. The empty Hodge fiber
uses the zero cycle and the empty word. If a live class has no native
preimage, the first alternative of failure has already been met. -/
theorem chart [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (hz : Bank H p z) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∨
    (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)) ∨
    ∃ (b c : Z) (g : E →ₗ[ℚ] ℚ) (F : (Fin n → E) →ₗ[ℚ] ℚ), Blocked H p z b c g F := by
  classical
  by_cases live : ∃ α : ClassicalHodgeFiber V H p, α.val ≠ 0
  · obtain ⟨α,hα⟩ := live
    by_cases nat : α.val ∈ LinearMap.range (H.cycleClass p)
    · obtain ⟨a,ha⟩ := nat
      have inside : H.cycleClass p a ∈ U := by rw [ha]; exact α.property
      have nonzero : H.cycleClass p a ≠ 0 := by rw [ha]; exact hα
      by_cases ok : ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
          C.seedCycle = a ∧ C.IsKrylovCyclic
      · obtain ⟨C,_,h⟩ := ok
        exact Or.inl ⟨C,h⟩
      right
      rcases failure_split H p a inside nonzero ok with miss|bad
      · exact Or.inl miss
      obtain ⟨b,c,g,hb,nb,hc,nc,send,sq,sc,gap⟩ := bad
      have no : ∀ W : RealizedCorrespondenceWord V H p,
          ∃ y : Z, (realizedWordPair W).cohomologyOperator (H.cycleClass p y) ≠
            (transferPair H p g c).cohomologyOperator (H.cycleClass p y) := by
        intro W
        obtain ⟨x,hx⟩ := gap W
        exact ⟨codimensionPointCycle V.X p x,hx⟩
      obtain ⟨F,on,off⟩ := uniform H p z hz _ no
      exact Or.inr ⟨b,c,g,F,⟨hb,nb⟩,⟨hc,nc⟩,send,sq,sc,on,off⟩
    · exact Or.inr (Or.inl ⟨α,nat⟩)
  · left
    let C : RealizedCorrespondenceKrylovCertificate V H p :=
      ⟨[],fun _ => Submodule.zero_mem (U),0,by rw [map_zero]; exact Submodule.zero_mem (U)⟩
    refine ⟨C,?_⟩
    apply top_unique
    intro α _
    have eq : α.val = 0 := Classical.byContradiction fun h => live ⟨α,h⟩
    have e : α = 0 := Subtype.ext eq
    rw [e]
    exact Submodule.zero_mem _

/-- Starting from V, H and p alone in finite dimension, construct the
physical test bank and return the certificate or explicit obstruction. -/
theorem whole_chart [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    [FiniteDimensional ℚ (LinearMap.range (H.cycleClass p))] :
    ∃ z : Fin dA → Z, Bank H p z ∧
      ((∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∨
      (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)) ∨
      ∃ (b c : Z) (g : E →ₗ[ℚ] ℚ) (F : (Fin dA → E) →ₗ[ℚ] ℚ), Blocked H p z b c g F) := by
  obtain ⟨pulses,hp⟩ := build H p
  exact ⟨pulses,hp,chart H p pulses hp⟩

#print axioms chart
#print axioms whole_chart
end GSTSConstructionField.QuantaFlux.UniversalRead
