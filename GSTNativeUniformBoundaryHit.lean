import GSTNativeNormalChartOverlapHomotopy
import Mathlib.Tactic
noncomputable section
namespace GSTNativeUniformBoundaryHit
open GSTNativeNormalChartOverlapHomotopy
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Uniform boundary perturbation preserves a genuine nonextension
obstruction. The actual local normalized-sphere degree receipt is independent. -/
theorem robust_zero_from_normalized_boundary (i:C(A,B)) (f:C(A,E))
    (hf:∀ x,f x≠0) (G:C(B,E))
    (hclose:∀ x,‖G (i x)-f x‖<‖f x‖)
    (hobs:∀ F:C(B,Metric.sphere (0:E) 1),
      ¬ ContinuousMap.Homotopic (normalizedMap f f.continuous hf) (F.comp i)) :
    ∃ y,G y=0 := by
  by_contra! hn
  let F:=normalizedMap G G.continuous hn
  let g:=G.comp i
  have hg:∀ x,g x≠0:=fun x=>hn (i x)
  have he:normalizedMap g g.continuous hg=F.comp i:=by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rfl
  have hh:=close_normalized_homotopic f g f.continuous g.continuous hf hg hclose
  rw [he] at hh
  exact hobs F hh
#print axioms robust_zero_from_normalized_boundary
end GSTNativeUniformBoundaryHit
