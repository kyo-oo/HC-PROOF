import GSTNativeJacobianPulse

/-! Exact generic-stalk intersection for the native curvilinear support mask.
The global complete-intersection and local length comparisons are separate. -/
namespace GSTNativeMask
open GSTNativeJacobianPulse
variable {R I : Type*} [CommRing R]

theorem power_mask_antitone (t : R) (g : I → R) {a b : ℕ} (h : a ≤ b) :
    jacIdeal (t^b) g ≤ jacIdeal (t^a) g := by
  apply Ideal.span_le.mpr
  intro z hz
  rcases hz with hz | hz
  · have hz' : z = t^b := by simpa using hz
    subst z
    have hp : t^b = t^(b-a) * t^a := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [hp]
    exact (jacIdeal (t^a) g).mul_mem_left _ (value_mem (t^a) g)
  · rcases hz with ⟨i,rfl⟩
    exact row_mem (t^a) g i

theorem power_mask_meet (t : R) (g : I → R) (a b : ℕ) :
    jacIdeal (t^a) g ⊔ jacIdeal (t^b) g = jacIdeal (t^(min a b)) g := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, sup_eq_left.mpr (power_mask_antitone t g h)]
  · rw [min_eq_right h, sup_eq_right.mpr (power_mask_antitone t g h)]

end GSTNativeMask
