import GSTNativeForcedTwoTensor
import GSTNativeMod3PacketLift
import GSTNativeScreenedPencilEncoder
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact one-shot native read return on an authenticated global pulse bank.
Mod-three spanning is an independently checked receipt on the actual
integral-coordinate reads of these pulses; no Hodge class existence or
unproved residual source is assumed. This avoids repeated congruence windows:
a lifted unit-packet matrix is invertible over the rationals. -/
noncomputable section
namespace GSTNativeForcedTwoPulseReturn
open scoped BigOperators
open Matrix GSTNativeForcedTwoTensor GSTNativeMod3PacketLift

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
variable {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- The exact mod-three lift gives a square integer matrix that is
literally the identity after reduction. Its rational determinant is nonzero. -/
theorem lifted_packet_invertible (U : Matrix I I ℤ)
    (hU : ∀ i j, (U i j : ZMod 3) = if i = j then 1 else 0) :
    IsUnit (U.map (Int.castRingHom ℚ)) := by
  have hZ : U.map (Int.castRingHom (ZMod 3)) = 1 := by
    ext i j
    simpa [Matrix.one_apply] using hU i j
  have hint : U.det ≠ 0 := by
    intro h
    have e := congrArg Matrix.det hZ
    change (U.map (fun x => (x : ZMod 3))).det = _ at e
    rw [← Int.cast_det, h, Int.cast_zero, Matrix.det_one] at e
    exact zero_ne_one e
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  change (U.map (fun x => (x : ℚ))).det ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast hint

/-- A finite family of measured native read vectors that spans modulo 3
spans the same rational target by actual finite linear combinations.
No arbitrary precision or repeated lifting is needed. -/
theorem actual_span_of_mod3
    (L : A →ₗ[ℚ] (I → ℚ)) (z : T → A) (c : T → I → ℤ)
    (hread : ∀ t i, L (z t) i = (c t i : ℚ))
    (hspan : Submodule.span (ZMod 3) (Set.range (fun t i => (c t i : ZMod 3))) = ⊤) :
    ∀ y : I → ℚ, ∃ w : T → ℚ, L (∑ t, w t • z t) = y := by
  classical
  choose a d ha using lift_mod3_unit_packets_of_span c hspan
  let U : Matrix I I ℤ := fun i j => ∑ t, a j t * c t i
  have hu (i j : I) : (U i j : ZMod 3) = if i = j then 1 else 0 := by
    change ((∑ t, a j t * c t i : ℤ) : ZMod 3) = _
    rw [ha j i]
    have hz : (3 : ZMod 3) = 0 := by decide
    by_cases hij : i = j <;> simp [hij, hz]
  have hU := lifted_packet_invertible U hu
  intro y
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU y
  let w : T → ℚ := fun t => ∑ j, v j * (a j t : ℚ)
  refine ⟨w, ?_⟩
  ext i
  have hvi := congrFun hv i
  rw [map_sum]
  simp_rw [map_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hread,w]
  rw [← hvi]
  change (∑ t, (∑ j, v j * (a j t : ℚ)) * (c t i : ℚ)) =
    ∑ j, ((∑ t, a j t * c t i : ℤ) : ℚ) * v j
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro t ht
  ring

/-- A whole-pulse optional-two mask has the same exact integer-coordinate
signal as its latent branch. In particular the inverse reconstructs actual
cycle combinations, not just individual read numbers. -/
theorem forced_two_recover_actual_read {n : ℕ}
    (L : A →ₗ[ℚ] (I → ℚ))
    (P : (Fin n → Bool) → A) (c : (Fin n → Bool) → I → ℤ)
    (hP : ∀ s i, L (P s) i =
      (tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s : ℤ))
    (b : Fin n → Bool) :
    ∃ Z : A, ∀ i, L Z i = (c b i : ℚ) := by
  refine ⟨∑ s : Fin n → Bool,
    ((∏ j, inverseKernel (R := ℤ) (b j) (s j) : ℤ) : ℚ) • P s, ?_⟩
  intro i
  rw [map_sum]
  simp_rw [map_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hP]
  have h := forced_two_tensor_inverse n (fun s => c s i) b
  unfold tensorRead at h ⊢
  exact_mod_cast h

/-- Masked whole-pulse reads suffice as the actual source of the lifted
mod-three packet when the independently measured latent digits span. -/
theorem forced_two_actual_span_of_mod3 {n : ℕ}
    (L : A →ₗ[ℚ] (I → ℚ))
    (P : (Fin n → Bool) → A) (c : (Fin n → Bool) → I → ℤ)
    (hP : ∀ s i, L (P s) i =
      (tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s : ℤ))
    (hspan : Submodule.span (ZMod 3) (Set.range (fun t i => (c t i : ZMod 3))) = ⊤) :
    Function.Surjective L := by
  choose Z hZ using forced_two_recover_actual_read L P c hP
  intro y
  obtain ⟨w,hw⟩ := actual_span_of_mod3 L Z c hZ hspan y
  exact ⟨∑ s, w s • Z s, hw⟩

end GSTNativeForcedTwoPulseReturn

#print axioms GSTNativeForcedTwoPulseReturn.lifted_packet_invertible
#print axioms GSTNativeForcedTwoPulseReturn.actual_span_of_mod3
#print axioms GSTNativeForcedTwoPulseReturn.forced_two_recover_actual_read
#print axioms GSTNativeForcedTwoPulseReturn.forced_two_actual_span_of_mod3

