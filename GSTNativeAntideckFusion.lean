import Mathlib.Tactic
namespace GSTNativeAntideckFusion
variable {A V : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
theorem antideck_push_zero (deck : V →ₗ[ℚ] V) (push : V →ₗ[ℚ] A)
    (hfix : ∀ x, push (deck x) = push x) (x : V) (hanti : deck x = -x) : push x = 0 := by
  have h := congrArg push hanti
  rw [hfix,map_neg] at h
  have hz : push x + push x = 0 := by
    calc push x + push x = -push x + push x := congrArg (fun z => z+push x) h
         _ = 0 := neg_add_cancel _
  have h2 : (2:ℚ) • push x = 0 := by simpa [two_smul] using hz
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
theorem antideck_outside_pull (deck : V →ₗ[ℚ] V) (pull : A →ₗ[ℚ] V)
    (hfix : ∀ a, deck (pull a) = pull a) (x : V) (hanti : deck x = -x) (hx : x ≠ 0) :
    x ∉ LinearMap.range pull := by
  rintro ⟨a, rfl⟩
  rw [hfix] at hanti
  have hz : pull a + pull a = 0 := by
    calc pull a + pull a = -pull a + pull a := congrArg (fun z => z+pull a) hanti
         _ = 0 := neg_add_cancel _
  have h2 : (2:ℚ) • pull a = 0 := by simpa [two_smul] using hz
  exact hx ((smul_eq_zero.mp h2).resolve_left (by norm_num))
theorem graph_contrast_square (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (g h v : V) (m : ℚ)
    (hs : ∀ a b, B a b = B b a) (hg : B g g = 0) (hh : B h h = 0) (hv : B v v = 0)
    (hgh : B g h = m) (hgv : B g v = 1) (hhv : B h v = 1) :
    B (g-h-m • v) (g-h-m • v) = -2*m := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hg, hh, hv, hgh, hgv, hhv]
  rw [hs h g, hs v g, hs v h, hgh, hgv, hhv]
  ring
end GSTNativeAntideckFusion
