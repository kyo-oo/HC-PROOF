import GSTNativeNormalChartOverlapHomotopy
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic

/-! Actual punctured local normal-chart ball retracts onto its genuine
unit sphere via radial coordinates. No manifold homology or source
existence assertion is built into the retraction. -/
noncomputable section
namespace GSTNativeActualPuncturedBallRetraction
open Metric GSTNativeNormalChartOverlapHomotopy
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def punctured (R:ℝ) : Set E := {x | 0<‖x‖ ∧ ‖x‖<R}
abbrev Sph (E:Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1

def toSphere (R:ℝ) : C(↥(punctured (E:=E) R), Sph E) :=
  normalizedMap Subtype.val continuous_subtype_val (fun x=>norm_pos_iff.mp x.property.1)

def sphereIntoBallFun (R:ℝ) (hR:0<R) (x:Sph E) : ↥(punctured (E:=E) R) :=
  ⟨(R/2) • (x:E), by
    have hx:‖(x:E)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using x.property
    change 0<‖(R/2) • (x:E)‖ ∧ ‖(R/2) • (x:E)‖<R
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<R/2 by positivity),hx,mul_one]
    constructor <;> linarith⟩
def sphereIntoBall (R:ℝ) (hR:0<R) :
    C(Sph E, ↥(punctured (E:=E) R)) :=
  ⟨sphereIntoBallFun R hR, (continuous_const.smul continuous_subtype_val).subtype_mk _⟩

theorem toSphere_intoBall (R:ℝ) (hR:0<R) :
    (toSphere (E:=E) R).comp (sphereIntoBall R hR) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  have hx:‖(x:E)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using x.property
  change (‖(R/2) • (x:E)‖⁻¹:ℝ) • ((R/2) • (x:E)) = (x:E)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hx,mul_one,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

def radialScalar (R t:ℝ) (x:E) : ℝ := (1-t)+t*((R/2)/‖x‖)

theorem radialScalar_pos (R:ℝ) (hR:0<R) (t:unitInterval)
    (x:E) (hx:0<‖x‖) : 0<radialScalar R t.val x := by
  unfold radialScalar
  by_cases ht : t.val=0
  · simp [ht]
  · have htpos : 0<t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hpos : 0<t.val*((R/2)/‖x‖) := by positivity
    linarith [t.property.2]

theorem radial_norm (R:ℝ) (hR:0<R) (t:unitInterval)
    (x:E) (hx:0<‖x‖) :
    ‖radialScalar R t.val x • x‖ = (1-t.val)*‖x‖+t.val*(R/2) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radialScalar_pos R hR t x hx)]
  unfold radialScalar
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ (ne_of_gt hx)]

theorem radial_in_ball (R:ℝ) (hR:0<R) (t:unitInterval) (x:↥(punctured (E:=E) R)) :
    radialScalar R t.val x.val • x.val ∈ punctured R := by
  change 0<‖radialScalar R t.val x.val • x.val‖ ∧ ‖radialScalar R t.val x.val • x.val‖<R
  rw [radial_norm R hR t x.val x.property.1]
  have htx : 0≤1-t.val := by linarith [t.property.2]
  have htn : 0≤t.val:=t.property.1
  constructor
  · by_cases ht : t.val=0
    · simp [ht,x.property.1]
    · have hp:0<t.val:=lt_of_le_of_ne htn (Ne.symm ht)
      nlinarith [mul_nonneg htx x.property.1.le, mul_pos hp (show 0<R/2 by positivity)]
  · by_cases ht : t.val=1
    · simp [ht]; linarith
    · have hp:0<1-t.val := sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
      have h1:=mul_lt_mul_of_pos_left x.property.2 hp
      have h2:=mul_le_mul_of_nonneg_left (show R/2≤R by linarith) htn
      nlinarith

def actualRadialHomotopy (R:ℝ) (hR:0<R) :
    ContinuousMap.Homotopy (ContinuousMap.id (↥(punctured (E:=E) R)))
      ((sphereIntoBall R hR).comp (toSphere R)) where
  toContinuousMap := ⟨fun tx=>⟨radialScalar R tx.1.val tx.2.val • tx.2.val,
    radial_in_ball R hR tx.1 tx.2⟩,by
      apply Continuous.subtype_mk
      have ht:Continuous (fun tx:unitInterval × ↥(punctured (E:=E) R)=>tx.1.val) :=
        continuous_subtype_val.comp continuous_fst
      have hx:Continuous (fun tx:unitInterval × ↥(punctured (E:=E) R)=>tx.2.val) :=
        continuous_subtype_val.comp continuous_snd
      have hd : Continuous (fun tx:unitInterval × ↥(punctured (E:=E) R)=>(R/2)/‖tx.2.val‖) := continuous_const.div hx.norm (fun tx=>ne_of_gt tx.2.property.1)
      exact ((continuous_const.sub ht).add (ht.mul hd)).smul hx⟩
  map_zero_left := by
    intro x
    apply Subtype.ext
    change radialScalar R 0 x.val • x.val=x.val
    simp [radialScalar]
  map_one_left := by
    intro x
    apply Subtype.ext
    change radialScalar R 1 x.val • x.val=(R/2) • ((‖x.val‖⁻¹:ℝ) • x.val)
    simp [radialScalar,smul_smul,div_eq_mul_inv]

def puncturedBallEquiv (R:ℝ) (hR:0<R) :
    ContinuousMap.HomotopyEquiv (↥(punctured (E:=E) R)) (Sph E) where
  toFun:=toSphere R
  invFun:=sphereIntoBall R hR
  left_inv:=⟨(actualRadialHomotopy R hR).symm⟩
  right_inv:=by rw [toSphere_intoBall]

#print axioms actualRadialHomotopy
#print axioms puncturedBallEquiv
end GSTNativeActualPuncturedBallRetraction
