import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Exact first-jet unit multiplier from the native product rule. The
admitted affine coordinate jet bank stays full under a nonzero factor. -/
namespace GSTNativeUnitJetBank
variable {K I : Type*} [Field K]

def jetMul (u : K) (du : I → K) (a : K × (I → K)) : K × (I → K) :=
  (u * a.1, fun i => u * a.2 i + a.1 * du i)

def jetUndo (u : K) (du : I → K) (a : K × (I → K)) : K × (I → K) :=
  (u⁻¹ * a.1, fun i => u⁻¹ * (a.2 i - (u⁻¹ * a.1) * du i))

theorem jetUndo_mul (u : K) (du : I → K) (hu : u ≠ 0) (a : K × (I → K)) :
    jetUndo u du (jetMul u du a) = a := by
  apply Prod.ext
  · simp [jetUndo, jetMul, ← mul_assoc, hu]
  · funext i
    simp only [jetUndo, jetMul]
    rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

theorem jetMul_undo (u : K) (du : I → K) (hu : u ≠ 0) (a : K × (I → K)) :
    jetMul u du (jetUndo u du a) = a := by
  apply Prod.ext
  · simp [jetUndo, jetMul, ← mul_assoc, hu]
  · funext i
    simp only [jetUndo, jetMul]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, sub_add_cancel]

theorem unitJet_surjective (u : K) (du : I → K) (hu : u ≠ 0) :
    Function.Surjective (jetMul u du) := fun a => ⟨jetUndo u du a,jetMul_undo u du hu a⟩

theorem unitJet_injective (u : K) (du : I → K) (hu : u ≠ 0) :
    Function.Injective (jetMul u du) :=
  (show Function.LeftInverse (jetUndo u du) (jetMul u du) from jetUndo_mul u du hu).injective

def jetMulLinear (u : K) (du : I → K) : K × (I → K) →ₗ[K] K × (I → K) where
  toFun := jetMul u du
  map_add' a b := by
    apply Prod.ext
    · simp [jetMul, mul_add]
    · funext i
      simp [jetMul, mul_add, add_mul]
      ring
  map_smul' r a := by
    apply Prod.ext
    · simp [jetMul]
      ring
    · funext i
      simp [jetMul]
      ring

theorem unitJet_range_top (u : K) (du : I → K) (hu : u ≠ 0) :
    LinearMap.range (jetMulLinear u du) = ⊤ :=
  LinearMap.range_eq_top.mpr (unitJet_surjective u du hu)

theorem unitJet_span {J : Type*} (u : K) (du : I → K) (hu : u ≠ 0)
    (z : J → K × (I → K)) (hz : Submodule.span K (Set.range z) = ⊤) :
    Submodule.span K (Set.range (fun j => jetMul u du (z j))) = ⊤ := by
  have h := congrArg (Submodule.map (jetMulLinear u du)) hz
  rw [Submodule.map_span, Submodule.map_top, unitJet_range_top u du hu] at h
  rw [← Set.range_comp] at h
  exact h

end GSTNativeUnitJetBank
