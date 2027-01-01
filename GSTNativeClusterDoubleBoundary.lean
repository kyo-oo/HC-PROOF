import Mathlib.Tactic
namespace GSTNativeClusterDoubleBoundary
variable {C D E F G H : Type*} [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]
/-- For actual oriented base/vertical chains the two routes across one
square cancel when face restrictions commute and alternate signs. -/
theorem square_cancels (b₁ : C →+ D) (v₁ : C →+ E)
    (v₂ : D →+ F) (b₂ : E →+ F)
    (h : ∀ x, v₂ (b₁ x) = b₂ (v₁ x)) (x : C) :
    v₂ (b₁ x) - b₂ (v₁ x) = 0 := by rw [h,sub_self]
/-- Descending correction preserves closedness after removing a literal
boundary; geometric cluster cones independently supply that boundary. -/
theorem residual_closed (d : C →+ D) (e : E →+ C)
    (hde : ∀ x, d (e x) = 0) (z : C) (w : E) (hz : d z=0) :
    d (z-e w)=0 := by rw [map_sub,hz,hde,sub_self]
theorem add_correction (d : C →+ D) (z : D) (r w : C)
    (hw : d w = z-d r) : d (r+w)=z := by
  rw [map_add,hw]
  abel
theorem closed_correction_preserves_read (d : E →+ C) (q : C →+ ℚ)
    (hq : ∀ w, q (d w)=0) (z : C) (w : E) :
    q (z+d w)=q z := by rw [map_add,hq,add_zero]
end GSTNativeClusterDoubleBoundary
