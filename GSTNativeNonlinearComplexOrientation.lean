import GSTNativeNormalChartDerivativeBound
import GSTNativeComplexSphereOrientation

/-! Actual holomorphic normal-overlap orientation follows from the
real derivative estimate and the owner's complex-matrix path.
The independent analytic derivative must genuinely equal the complex
matrix action; the global algebraic fundamental class is separate. -/
noncomputable section
namespace GSTNativeNonlinearComplexOrientation
open Metric GSTNativeNormalChartOverlapHomotopy
open GSTNativeNormalChartDerivativeBound GSTNativeComplexSphereOrientation
open scoped Matrix

variable {I:Type*} [Fintype I] [DecidableEq I]

theorem nonlinear_normal_sphere_orientation
    (f:(I→ℂ)→I→ℂ) (A:(I→ℂ)≃L[ℝ](I→ℂ))
    (M:Matrix I I ℂ) (hM:M.det≠0) (hA:∀ x,A x=M *ᵥ x)
    (hf:HasFDerivAt f A.toContinuousLinearMap 0) (h0:f 0=0)
    (ρ:ℝ) (hρ:0<ρ) (hc:ContinuousOn f (Metric.ball 0 ρ)) :
    ∃ r:ℝ,0<r ∧ r<ρ ∧
    ∃ w:C(Sphere I,Sphere I),
      ContinuousMap.Homotopic (ContinuousMap.id (Sphere I)) w ∧
      ∀ u,(w u:I→ℂ)=(‖f (r • (u:I→ℂ))‖⁻¹:ℝ) • f (r • (u:I→ℂ)) := by
  obtain ⟨r,hr,hrρ,v,w,hvw,hv,hw⟩:=small_normal_sphere_homotopy f A hf h0 ρ hρ hc
  have he : v=normalizedLinear M hM := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    rw [hv u,map_smul,hA]
    change (‖r • (M *ᵥ (u:I→ℂ))‖⁻¹:ℝ) • (r • (M *ᵥ (u:I→ℂ))) =
      (‖M *ᵥ (u:I→ℂ)‖⁻¹:ℝ) • (M *ᵥ (u:I→ℂ))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_smul]
    have hn:‖M *ᵥ (u:I→ℂ)‖≠0:=norm_ne_zero_iff.mpr (mulVec_ne_zero M hM u)
    congr 1
    field_simp [ne_of_gt hr,hn]
  rw [he] at hvw
  exact ⟨r,hr,hrρ,w,(normalizedLinear_homotopic M hM).trans hvw,hw⟩

#print axioms nonlinear_normal_sphere_orientation
end GSTNativeNonlinearComplexOrientation
