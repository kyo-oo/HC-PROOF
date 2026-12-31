import GSTNativeComplexOrientationPath
import Mathlib.Topology.Homotopy.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic

/-! Actual complex-linear normal-chart changes induce a sphere map
homotopic to the identity; the path is through invertible matrices. -/
noncomputable section
namespace GSTNativeComplexSphereOrientation
open scoped Matrix
open Metric
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Sphere (I : Type*) [Fintype I] := Metric.sphere (0 : I → ℂ) 1

theorem sphere_ne_zero (x : Sphere I) : (x : I → ℂ) ≠ 0 := by
  have h : ‖(x : I → ℂ)‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using x.property
  intro hz
  rw [hz,norm_zero] at h
  norm_num at h

def normalize (x : I → ℂ) (hx : x ≠ 0) : Sphere I :=
  ⟨(‖x‖⁻¹ : ℝ) • x, by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm hx⟩

theorem continuous_normalize {T : Type*} [TopologicalSpace T]
    (v : T → I → ℂ) (hv : Continuous v) (hn : ∀ t,v t ≠ 0) :
    Continuous (fun t => normalize (v t) (hn t)) := by
  apply Continuous.subtype_mk
  exact (hv.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hn t))).smul hv

theorem mulVec_ne_zero (A : Matrix I I ℂ) (hA : A.det ≠ 0) (x : Sphere I) :
    A *ᵥ (x : I → ℂ) ≠ 0 :=
  fun h => sphere_ne_zero x (Matrix.eq_zero_of_mulVec_eq_zero hA h)

theorem continuous_mulVec_family {T : Type*} [TopologicalSpace T]
    (A : T → Matrix I I ℂ) (v : T → I → ℂ)
    (hA : ∀ i j, Continuous (fun t => A t i j)) (hv : Continuous v) :
    Continuous (fun t => A t *ᵥ v t) := by
  apply continuous_pi
  intro i
  change Continuous (fun t => ∑ j,A t i j * v t j)
  exact continuous_finsetSum _ (fun j _ => (hA i j).mul ((continuous_apply j).comp hv))

def normalizedLinear (A : Matrix I I ℂ) (hA : A.det ≠ 0) :
    C(Sphere I,Sphere I) :=
  ⟨fun x => normalize (A *ᵥ (x : I → ℂ)) (mulVec_ne_zero A hA x),
    continuous_normalize _ (continuous_mulVec_family (fun _ => A) _
      (fun _ _ => continuous_const) continuous_subtype_val) _⟩

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizedLinear_homotopic (A : Matrix I I ℂ) (hA : A.det ≠ 0) :
    ContinuousMap.Homotopic (ContinuousMap.id (Sphere I)) (normalizedLinear A hA) := by
  obtain ⟨γ,hγ⟩ := GSTNativeComplexOrientationPath.complex_matrix_path A hA
  let M (t : unitInterval) := 1 + (γ t) • (A-1)
  let v : unitInterval × Sphere I → I → ℂ :=
    fun tx => M tx.1 *ᵥ (tx.2 : I → ℂ)
  have hn (tx : unitInterval × Sphere I) : v tx ≠ 0 :=
    mulVec_ne_zero (M tx.1) (hγ tx.1) tx.2
  have hv : Continuous v := by
    change Continuous (fun tx : unitInterval × Sphere I => M tx.1 *ᵥ (tx.2 : I → ℂ))
    apply continuous_mulVec_family (fun tx : unitInterval × Sphere I => M tx.1) (fun tx : unitInterval × Sphere I => (tx.2 : I → ℂ))
    · intro i j
      change Continuous (fun tx : unitInterval × Sphere I =>
        (1 : Matrix I I ℂ) i j + γ tx.1 * (A-1) i j)
      exact continuous_const.add ((γ.continuous.comp continuous_fst).mul continuous_const)
    · exact continuous_subtype_val.comp continuous_snd
  refine ⟨⟨⟨fun tx => normalize (v tx) (hn tx),continuous_normalize v hv hn⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change (‖v (0,x)‖⁻¹ : ℝ) • v (0,x) = (x:I→ℂ)
    have hz : v (0,x) = (x:I→ℂ) := by
      simp [v,M,γ.source,Matrix.one_mulVec]
    have hx : ‖(x:I→ℂ)‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using x.property
    rw [hz,hx,inv_one,one_smul]
  · intro x
    apply Subtype.ext
    change (‖v (1,x)‖⁻¹ : ℝ) • v (1,x) =
      (‖A *ᵥ (x:I→ℂ)‖⁻¹ : ℝ) • (A *ᵥ (x:I→ℂ))
    have ho : v (1,x) = A *ᵥ (x:I→ℂ) := by simp [v,M,γ.target]
    rw [ho]

#print axioms normalizedLinear_homotopic
end GSTNativeComplexSphereOrientation
