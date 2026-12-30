import GSTSOriginalReturn
import GSTSLocalRepair
import GSTClassicalHodgePointKernelOperatorLift

/-! Localize the original measured boundary without changing it.
Every address submitted to B comes from a point of the current chart. -/
noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTPermanentGeometryReserve GSTNativeCodimensionCyclePresentation
open GSTCompactNativeCyclePresentation GSTClassicalHodgePointKernelOperatorLift

namespace GSTPermanentDivision.S
variable (k : Chart) (H : HodgeBigradedBettiData k.1)
  {I : Type*} [Fintype I] (B : PermanentSigma →ₗ[ℚ] (I → ℚ))

def localPacket : codimensionCycles k.1.X k.2 →ₗ[ℚ] PermanentSigma := by
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  exact (Finsupp.linearCombination ℚ
    (fun x : CodimensionPoint k.1.X k.2 =>
      Finsupp.single (some ⟨k,x⟩ : Address) (1 : ℚ))).comp
        (presentationOfNativeCycleLinear k.1.X k.2)

theorem localPacket_eq (a : codimensionCycles k.1.X k.2) :
    localPacket k a = encode k a := by
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  simp only [localPacket,encode,LinearMap.comp_apply,presentationOfNativeCycleLinear_apply,
    Finsupp.linearCombination_apply,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem own_birth (a : codimensionCycles k.1.X k.2) :
    birth k (localPacket k a) = a := by rw [localPacket_eq,birth_encode]

theorem local_controller :
    ∃ P : Module.End ℚ (codimensionCycles k.1.X k.2),
      LocalRepair (H.cycleClass k.2) (B.comp (localPacket k)) P ∧
      ∀ a, B (encode k (P a)) = 0 ↔
        ∃ z, H.cycleClass k.2 z = H.cycleClass k.2 a ∧ B (encode k z) = 0 := by
  obtain ⟨P,h⟩ := local_repair (H.cycleClass k.2) (B.comp (localPacket k))
  exact ⟨P,h,fun a => by
    simpa only [LinearMap.comp_apply,localPacket_eq] using h.exact_read a⟩

/-- DOT's local probe correction on any original scheme. The geometric
class equality and the physical point readings must hold on the actual
cuts. No target class column is supplied. -/
theorem local_point_payment [DecidableEq I]
    (through avoid : I → codimensionCycles k.1.X k.2)
    (same : ∀ i, H.cycleClass k.2 (through i) = H.cycleClass k.2 (avoid i))
    (read : ∀ i j, B (encode k (through i - avoid i)) j = if i = j then 1 else 0) :
    ∃ P : Module.End ℚ (codimensionCycles k.1.X k.2),
      (∀ a, H.cycleClass k.2 (P a) = H.cycleClass k.2 a) ∧
      (∀ a, B (encode k (P a)) = 0) ∧
      (∀ a, B (encode k a) = 0 → P a = a) ∧
      ∀ a, P (P a) = P a := by
  obtain ⟨P,h,_⟩ := local_controller k H B
  have hr : ∀ i j, (B.comp (localPacket k)) (through i - avoid i) j =
      if i = j then 1 else 0 := by
    simpa only [LinearMap.comp_apply,localPacket_eq] using read
  refine ⟨P,h.keep,?_,?_,h.twice⟩
  · intro a
    simpa only [LinearMap.comp_apply,localPacket_eq] using
      LocalRepair.paid _ _ h through avoid same hr a
  · simpa only [LinearMap.comp_apply,localPacket_eq] using h.fixed

#print axioms local_controller
#print axioms local_point_payment
end GSTPermanentDivision.S
end
