import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
namespace GSTNativeIntegralSectorContinuity
variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
/-- An actual continuous period which is integer-valued cannot change
between points in the same connected admitted source component. -/
theorem integer_period_constant (f : X → ℤ)
    (h : Continuous (fun x => (f x : ℝ))) (x y : X) : f x = f y := by
  classical
  by_contra hneq
  wlog hxy : f x < f y generalizing x y
  · exact this y x (Ne.symm hneq) (lt_of_le_of_ne (le_of_not_gt hxy) (Ne.symm hneq))
  let r : ℝ := (f x : ℝ) + 1/2
  have hs : IsPreconnected (Set.range (fun x => (f x : ℝ))) := by
    simpa only [Set.image_univ] using isPreconnected_univ.image (fun x => (f x : ℝ)) h.continuousOn
  have hr : r ∈ Set.Icc (f x : ℝ) (f y : ℝ) := by
    have hxy' : (f x : ℝ)+1 ≤ (f y : ℝ) := by exact_mod_cast (show f x+1≤f y by omega)
    constructor <;> dsimp [r] <;> linarith
  have hm := hs.Icc_subset (Set.mem_range_self x) (Set.mem_range_self y) hr
  obtain ⟨z,hz⟩ := hm
  have he : (f z : ℝ) = (f x : ℝ)+1/2 := hz
  have hp : (2:ℝ)*(f z : ℝ) = 2*(f x : ℝ)+1 := by linarith
  have hp' : 2*f z = 2*f x+1 := by exact_mod_cast hp
  omega
end GSTNativeIntegralSectorContinuity
