import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic

/-! Exact analytic comparison for a genuine locally presented system.
The implicit graph supplies all tangent directions in the actual derivative
kernel, not only the inclusion obtained by differentiating paths. The
invertible dependent-variable minor is an explicit geometric receipt. -/
noncomputable section
open Filter Topology
namespace GSTNativeImplicitAnalyticTangent

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

theorem kernel_graph (L : E × F →L[ℂ] G)
    (hu : (L.comp (ContinuousLinearMap.inr ℂ E F)).IsInvertible)
    (a : E) (b : F) :
    L (a,b) = 0 ↔
      (-(L.comp (ContinuousLinearMap.inr ℂ E F)).inverse ∘L
        (L.comp (ContinuousLinearMap.inl ℂ E F))) a = b := by
  let R := L.comp (ContinuousLinearMap.inr ℂ E F)
  let Q := L.comp (ContinuousLinearMap.inl ℂ E F)
  have hR : R.IsInvertible := hu
  have hL : L (a,b) = Q a + R b := by
    exact (L.comp_inl_add_comp_inr (a,b)).symm
  change L (a,b) = 0 ↔ (-R.inverse) (Q a) = b
  rw [hL, neg_apply]
  constructor
  · intro h
    have hh : R b = - Q a := eq_neg_of_add_eq_zero_right h
    have e := congrArg R.inverse hh
    rw [hR.inverse_apply_self, map_neg] at e
    exact e.symm
  · intro h
    rw [← h, map_neg, hR.self_apply_inverse, add_neg_cancel]

/-- Actual first-order equality between the implicit graph and the relation
kernel. The resulting graph is the whole level set near the point, by the
genuine analytic implicit function theorem. -/
theorem implicit_tangent_model (f : E × F → G) (x : E × F)
    (hs : ContDiffAt ℂ 1 f x)
    (hminor : ((fderiv ℂ f x).comp (ContinuousLinearMap.inr ℂ E F)).IsInvertible) :
    ∃ (ψ : E → F) (D : E →L[ℂ] F),
      ψ x.1 = x.2 ∧
      (∀ᶠ v in 𝓝 x, f v = f x ↔ ψ v.1 = v.2) ∧
      (∀ᶠ a in 𝓝 x.1, f (a,ψ a) = f x) ∧
      HasFDerivAt ψ D x.1 ∧
      (∀ a b, fderiv ℂ f x (a,b) = 0 ↔ D a = b) := by
  let ψ := hs.implicitFunction (by norm_num) hminor
  let D := -((fderiv ℂ f x).comp (ContinuousLinearMap.inr ℂ E F)).inverse ∘L
      ((fderiv ℂ f x).comp (ContinuousLinearMap.inl ℂ E F))
  refine ⟨ψ,D,?_,?_,?_,?_,?_⟩
  · exact hs.implicitFunction_apply_self (by norm_num) hminor
  · exact hs.eventually_apply_eq_iff_implicitFunction (by norm_num) hminor
  · exact hs.eventually_apply_implicitFunction (by norm_num) hminor
  · exact (hs.hasStrictFDerivAt_implicitFunction (by norm_num) hminor).hasFDerivAt
  · intro a b
    exact kernel_graph _ hminor a b

#print axioms kernel_graph
#print axioms implicit_tangent_model
end GSTNativeImplicitAnalyticTangent
