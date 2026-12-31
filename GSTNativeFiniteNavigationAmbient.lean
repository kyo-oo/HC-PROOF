import Mathlib.Tactic
namespace GSTNativeFiniteNavigationAmbient
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
theorem selected_branch_ambient (a b : V →ₗ[ℚ] W) (push : W →ₗ[ℚ] V)
    (H : V) (s d : ℚ) (hrel : b H = s • a H)
    (hdegree : ∀ v, push (a v) = d • v) : push (b H) = (s*d) • H := by
  rw [hrel, map_smul, hdegree, smul_smul]
theorem weighted_ambient {I : Type*} [Fintype I]
    (read : I → V) (w c : I → ℚ) (H : V)
    (h : ∀ i, read i = c i • H) :
    (∑ i, w i • read i) = (∑ i, w i * c i) • H := by
  simp only [h, smul_smul, Finset.sum_smul]
theorem primitive_detector_blind (q : V →ₗ[ℚ] ℚ) (H : V) (hH : q H = 0)
    (r : V) (c : ℚ) (hr : r = c • H) : q r = 0 := by
  simp [hr, hH]
end GSTNativeFiniteNavigationAmbient
