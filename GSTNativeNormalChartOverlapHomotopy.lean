import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeNormalChartOverlapHomotopy
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Type*} [TopologicalSpace T]
theorem close_interp_ne_zero (v w : E) (h : ‖w-v‖ < ‖v‖)
    (t : unitInterval) : v + (t:ℝ) • (w-v) ≠ 0 := by
  intro hz
  have hv : v = -((t:ℝ) • (w-v)) := eq_neg_of_add_eq_zero_left hz
  have he := congrArg norm hv
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1] at he
  have hle : (t:ℝ)*‖w-v‖ ≤ ‖w-v‖ := by
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  linarith
def sphereNormalize (v : E) (hv : v ≠ 0) : Metric.sphere (0:E) 1 :=
    ⟨(‖v‖⁻¹ : ℝ) • v, by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
theorem continuous_sphereNormalize (v : T → E) (hv : Continuous v)
    (hn : ∀ t,v t ≠ 0) : Continuous (fun t => sphereNormalize (v t) (hn t)) := by
  apply Continuous.subtype_mk
  exact (hv.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hn t))).smul hv
def normalizedMap (v : T → E) (hv : Continuous v) (hn : ∀ t,v t ≠ 0) :
    C(T,Metric.sphere (0:E) 1) :=
  ⟨fun t => sphereNormalize (v t) (hn t),continuous_sphereNormalize v hv hn⟩
theorem close_normalized_homotopic (v w : T → E) (hv : Continuous v)
    (hw : Continuous w) (hn : ∀ t,v t ≠ 0) (hm : ∀ t,w t ≠ 0)
    (hclose : ∀ t, ‖w t-v t‖ < ‖v t‖) :
    ContinuousMap.Homotopic (normalizedMap v hv hn) (normalizedMap w hw hm) := by
  let V : unitInterval × T → E :=
    fun tx => v tx.2 + (tx.1:ℝ) • (w tx.2-v tx.2)
  have hV : Continuous V :=
    (hv.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      ((hw.comp continuous_snd).sub (hv.comp continuous_snd)))
  have hN : ∀ t,V t ≠ 0 := fun tx => close_interp_ne_zero _ _ (hclose tx.2) tx.1
  refine ⟨⟨⟨fun t => sphereNormalize (V t) (hN t),continuous_sphereNormalize V hV hN⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    simp [V,sphereNormalize,normalizedMap]
  · intro x
    apply Subtype.ext
    have he : V (1,x) = w x := by simp [V]
    change (‖V (1,x)‖⁻¹ : ℝ) • V (1,x) = (‖w x‖⁻¹ : ℝ) • w x
    rw [he]
#print axioms close_normalized_homotopic
end GSTNativeNormalChartOverlapHomotopy
