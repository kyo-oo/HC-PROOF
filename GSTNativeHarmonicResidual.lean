import Mathlib.Analysis.InnerProductSpace.Projection.Basic
noncomputable section
namespace GSTNativeHarmonicResidual
open scoped InnerProductSpace
variable {𝕜 E W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
/-- Remove only the closed exact-image direction, not an asserted exact primitive. -/
def residual (D : Submodule 𝕜 E) : E →L[𝕜] E :=
  ContinuousLinearMap.id 𝕜 E - D.topologicalClosure.starProjection
@[simp] theorem residual_apply (D : Submodule 𝕜 E) (x : E) :
    residual D x = x - D.topologicalClosure.starProjection x := by
  simp [residual]
theorem residual_difference_mem_closure (D : Submodule 𝕜 E) (x : E) :
    x - residual D x ∈ D.topologicalClosure := by
  rw [residual_apply, sub_sub_cancel]
  exact D.topologicalClosure.starProjection_apply_mem x
theorem residual_orthogonal (D : Submodule 𝕜 E) (x : E) :
    residual D x ∈ Dᗮ := by
  rw [residual_apply, ← Submodule.orthogonal_closure D]
  exact D.topologicalClosure.sub_starProjection_mem_orthogonal x
theorem continuous_read_on_closure (D : Submodule 𝕜 E) (f : E →L[𝕜] W)
    (hf : ∀ d ∈ D, f d = 0) (x : E) (hx : x ∈ D.topologicalClosure) : f x = 0 := by
  have h : D ≤ f.ker := by
    intro d hd
    exact hf d hd
  exact D.topologicalClosure_minimal h f.isClosed_ker hx
theorem residual_preserves_read (D : Submodule 𝕜 E) (f : E →L[𝕜] W)
    (hf : ∀ d ∈ D, f d = 0) (x : E) : f (residual D x) = f x := by
  rw [residual_apply, map_sub, continuous_read_on_closure D f hf _
    (D.topologicalClosure.starProjection_apply_mem x), sub_zero]
theorem residual_unique (D : Submodule 𝕜 E) (x h : E)
    (hx : x - h ∈ D.topologicalClosure) (hh : h ∈ Dᗮ) : residual D x = h := by
  have hcl : h ∈ D.topologicalClosureᗮ := by rwa [Submodule.orthogonal_closure D]
  have heq : D.topologicalClosure.starProjection x = x - h :=
    D.topologicalClosure.eq_starProjection_of_mem_orthogonal hx
      (by simpa only [sub_sub_cancel] using hcl)
  rw [residual_apply, heq, sub_sub_cancel]
def weakHarmonic (D : Submodule 𝕜 E) {I : Type*} (c : I → E →L[𝕜] 𝕜) :
    Submodule 𝕜 E := (⨅ i, (c i).ker) ⊓ Dᗮ
theorem weakHarmonic_mem (D : Submodule 𝕜 E) {I : Type*}
    (c : I → E →L[𝕜] 𝕜) (h : E) : h ∈ weakHarmonic D c ↔
      (∀ i, c i h = 0) ∧ h ∈ Dᗮ := by
  simp [weakHarmonic, Submodule.mem_inf, Submodule.mem_iInf]
theorem residual_weak_and_periods (D : Submodule 𝕜 E) {I J : Type*}
    (c : I → E →L[𝕜] 𝕜) (p : J → E →L[𝕜] 𝕜) (x : E)
    (hc : ∀ i d, d ∈ D → c i d = 0) (hp : ∀ j d, d ∈ D → p j d = 0)
    (hx : ∀ i, c i x = 0) :
    residual D x ∈ weakHarmonic D c ∧ ∀ j, p j (residual D x) = p j x := by
  constructor
  · rw [weakHarmonic_mem]
    exact ⟨fun i => (residual_preserves_read D (c i) (hc i) x).trans (hx i),
      residual_orthogonal D x⟩
  · exact fun j => residual_preserves_read D (p j) (hp j) x
#print axioms residual_weak_and_periods
#print axioms residual_unique
end GSTNativeHarmonicResidual
