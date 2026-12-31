import GSTNativeNormalChartOverlapHomotopy
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! Nonlinear actual normal chart changes near an invertible derivative.
The derivative estimate supplies the strict pointwise normalized
sphere homotopy receipt; no Jacobian sign is guessed. -/
noncomputable section
namespace GSTNativeNormalChartDerivativeBound
open Metric GSTNativeNormalChartOverlapHomotopy
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative_close (f:E→E) (A:E≃L[ℝ]E)
    (hf:HasFDerivAt f A.toContinuousLinearMap 0) (h0:f 0=0) :
    ∃ δ:ℝ,0<δ ∧ ∀ x:E, x≠0 → ‖x‖<δ → ‖f x-A x‖<‖A x‖ := by
  let M:ℝ:=‖A.symm.toContinuousLinearMap‖+1
  have hM:0<M:=by dsimp [M]; positivity
  let ε:ℝ:=1/(2*M)
  have hε:0<ε:=by dsimp [ε]; positivity
  have he:=hf.isLittleO.def hε
  obtain ⟨δ,hδ,hb⟩:=Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro x hx hxδ
  have hsmall := hb (y:=x) (by simpa [dist_zero_right] using hxδ)
  have herror: ‖f x-A x‖ ≤ ε*‖x‖ := by simpa [h0] using hsmall
  have hbound:=A.symm.toContinuousLinearMap.le_opNorm (A x)
  have hxbound : ‖x‖ ≤ M*‖A x‖ := by
    have hbase:‖x‖≤‖A.symm.toContinuousLinearMap‖*‖A x‖ := by simpa using hbound
    apply hbase.trans
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
  have hpos:0<‖A x‖:=norm_pos_iff.mpr (fun hn=>hx (A.injective (by simpa using hn)))
  apply lt_of_le_of_lt herror
  have hhalf: ε*‖x‖ ≤ (1/2:ℝ)*‖A x‖ := by
    calc
      ε*‖x‖ ≤ ε*(M*‖A x‖) := mul_le_mul_of_nonneg_left hxbound hε.le
      _ = (1/2:ℝ)*‖A x‖ := by
        dsimp [ε]
        field_simp [ne_of_gt hM]
  linarith

/-- On an actual sufficiently small sphere the genuine nonlinear
chart overlap is homotopic to its normalized derivative. -/
theorem small_normal_sphere_homotopy (f:E→E) (A:E≃L[ℝ]E)
    (hf:HasFDerivAt f A.toContinuousLinearMap 0) (h0:f 0=0)
    (ρ:ℝ) (hρ:0<ρ) (hc:ContinuousOn f (Metric.ball 0 ρ)) :
    ∃ r:ℝ,0<r ∧ r<ρ ∧
    ∃ (v w : C(Metric.sphere (0:E) 1, Metric.sphere (0:E) 1)),
      ContinuousMap.Homotopic v w ∧
      (∀ u, (v u:E)=(‖A (r • (u:E))‖⁻¹:ℝ) • A (r • (u:E))) ∧
      (∀ u, (w u:E)=(‖f (r • (u:E))‖⁻¹:ℝ) • f (r • (u:E))) := by
  obtain ⟨δ,hδ,hclose⟩:=derivative_close f A hf h0
  let r:=min ρ δ/2
  have hr:0<r:=by dsimp [r]; positivity
  have hrρ:r<ρ:=by dsimp [r]; have:=min_le_left ρ δ; linarith
  have hrδ:r<δ:=by dsimp [r]; have:=min_le_right ρ δ; linarith
  let S:=Metric.sphere (0:E) 1
  let p:S→E:=fun u=>r • (u:E)
  have hp:Continuous p:=continuous_const.smul continuous_subtype_val
  have hnorm (u:S) : ‖p u‖=r := by
    have hu:‖(u:E)‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using u.property
    simp [p,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu]
  have hnon (u:S) : p u≠0:=fun h=>by have hh:=hnorm u; rw [h,norm_zero] at hh; linarith
  let v:S→E:=fun u=>A (p u)
  let w:S→E:=fun u=>f (p u)
  have hv:Continuous v:=A.continuous.comp hp
  have hw:Continuous w:=hc.comp_continuous hp (fun u=>by rw [Metric.mem_ball,dist_zero_right,hnorm]; exact hrρ)
  have hvn (u:S):v u≠0:=fun h=>hnon u (A.injective (by simpa [v] using h))
  have hclose' (u:S): ‖w u-v u‖<‖v u‖ := hclose (p u) (hnon u) (by rw [hnorm]; exact hrδ)
  have hwn (u:S):w u≠0:=by
    intro h
    have hh:=hclose' u
    rw [h,zero_sub,norm_neg] at hh
    exact (lt_irrefl _ hh)
  refine ⟨r,hr,hrρ,normalizedMap v hv hvn,normalizedMap w hw hwn,
    close_normalized_homotopic v w hv hw hvn hwn hclose',?_,?_⟩
  · intro u
    rfl
  · intro u
    rfl

#print axioms derivative_close
#print axioms small_normal_sphere_homotopy
end GSTNativeNormalChartDerivativeBound
