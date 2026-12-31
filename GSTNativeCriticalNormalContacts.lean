import GSTNativeNormalAffineSpan
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
open scoped BigOperators Matrix
open GSTNativeNormalAffineSpan
noncomputable section
namespace GSTNativeCriticalNormalContacts
set_option maxHeartbeats 500000

def normalMat {m : ℕ} (v : Fin (m+1) → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := fun r j => v j.succ r - v 0 r

theorem normalMat_det_iff {m : ℕ} (v : Fin (m+1) → Fin m → ℝ) :
    (normalMat v).det ≠ 0 ↔ normalDirection v = ⊤ := by
  have hspan : LinearMap.range (normalMat v).mulVecLin = normalDirection v := by
    rw [Matrix.range_mulVecLin]
    rfl
  rw [← hspan, LinearMap.range_eq_top, Matrix.coe_mulVecLin,
    Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem interp_eq {m : ℕ} (v : Fin (m+1) → Fin m → ℝ) (w : Fin (m+1) → ℝ) (hs : ∑ i,w i=1) :
    (normalMat v).mulVec (fun j => w j.succ) = (∑ i,w i • v i) - v 0 := by
  ext r
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, normalMat, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ] at hs ⊢
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hc : (∑ j : Fin m, (v j.succ r) * w j.succ) = ∑ j : Fin m, w j.succ * v j.succ r := Finset.sum_congr rfl (fun j _ => mul_comm ..)
  rw [hc]
  nlinarith [congrArg (fun z : ℝ => v 0 r * z) hs]

theorem contact_excluded {k m : ℕ} (v : Fin (k+1) → Fin m → ℝ) (t : Fin m → ℝ)
    (ha : t - (-v 0) ∉ normalDirection v) (w : Fin (k+1) → ℝ) (hs : ∑ j,w j=1) : (∑ j,w j • v j)+t ≠ 0 := by
  intro hz
  apply ha
  have hh := (normalDirection v).neg_mem (affine_interpolant_in_direction v w hs)
  have he : t - (-v 0) = -((∑ j,w j • v j)-v 0) := by
    rw [eq_neg_of_add_eq_zero_right hz]; abel
  rw [he]; exact hh

/-- A full-rank normal affine map is injective on barycentric points. -/
theorem contact_unique {m:ℕ} (v:Fin (m+1)→Fin m→ℝ) (hdet:(normalMat v).det≠0)
    (t:Fin m→ℝ) (w u:Fin (m+1)→ℝ) (hw:∑i,w i=1) (hu:∑i,u i=1)
    (hwc:(∑i,w i • v i)+t=0) (huc:(∑i,u i • v i)+t=0) : w=u := by
  have hunit : IsUnit (normalMat v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have he : (normalMat v).mulVec (fun (j : Fin m)=>w j.succ)=(normalMat v).mulVec (fun (j : Fin m)=>u j.succ) := by
    rw [interp_eq v w hw,interp_eq v u hu,eq_neg_of_add_eq_zero_left hwc,eq_neg_of_add_eq_zero_left huc]
  have he' := Matrix.mulVec_injective_iff_isUnit.mpr hunit he
  funext i
  refine Fin.cases ?_ (fun j=>congrFun he' j) i
  rw [Fin.sum_univ_succ] at hw hu
  change w 0+∑j : Fin m,w j.succ=1 at hw
  change u 0+∑j : Fin m,u j.succ=1 at hu
  rw [show (fun (j : Fin m)=>w j.succ)=fun (j : Fin m)=>u j.succ from he'] at hw
  linarith
#print axioms normalMat_det_iff
#print axioms interp_eq
#print axioms contact_unique
end GSTNativeCriticalNormalContacts
