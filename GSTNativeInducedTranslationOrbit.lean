import Mathlib.Tactic
namespace GSTNativeInducedTranslationOrbit
variable {G I A : Type*} [Group G] [AddGroup A]
def transport (r : I → G) (p : G → I → I) (g : G) (i : I) : G := (r (p g i))⁻¹ * g * r i
theorem transport_mul (r : I → G) (p : G → I → I) (hp : ∀ a b i, p (a*b) i = p a (p b i)) (a b : G) (i : I) : transport r p (a*b) i = transport r p a (p b i) * transport r p b i := by
  unfold transport
  rw [hp]
  group
theorem transport_fixed_base (r : I → G) (p : G → I → I) (g : G) (i : I) (hp : p g i=i) (hr : r i=1) : transport r p g i = g := by simp [transport,hp,hr]
theorem fixed_slot_translation_impossible (p : I→I) (shift x : I→A) (h : ∀ i, x (p i)=x i+shift i) (i : I) (hi : p i=i) (hn : shift i ≠ 0) : False := by
  have hs := h i
  rw [hi] at hs
  exact hn (add_left_cancel (by simpa using hs.symm : x i + shift i = x i + 0))
end GSTNativeInducedTranslationOrbit
