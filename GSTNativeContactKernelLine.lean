import GSTNativeContactCofactors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeContactKernelLine
open GSTNativeContactCofactors

/-- With a genuine invertible counted facet minor, any kernel vector
whose deleted coordinate is zero is zero. -/
theorem kernel_zero_on_facet {m:ℕ} (A:Matrix (Fin m) (Fin (m+1)) ℝ)
    (k:Fin (m+1)) (hk:(A.submatrix id k.succAbove).det≠0)
    (x:Fin (m+1)→ℝ) (hx:A.mulVec x=0) (hxk:x k=0) : x=0 := by
  let B := A.submatrix id k.succAbove
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)
  have hz : B.mulVec (fun j:Fin m=>x (k.succAbove j))=0 := by
    ext r
    have hh := congrFun hx r
    rw [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_succAbove _ k,hxk,mul_zero,zero_add] at hh
    rw [Matrix.mulVec_apply_eq_sum]
    exact hh
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu (show B.mulVec (fun j:Fin m=>x (k.succAbove j))=B.mulVec 0 by simpa using hz)
  funext j
  by_cases hj : j=k
  · subst j; exact hxk
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hi i

theorem cofactor_line {m:ℕ} (A:Matrix (Fin m) (Fin (m+1)) ℝ)
    (k:Fin (m+1)) (hk:(A.submatrix id k.succAbove).det≠0)
    (x:Fin (m+1)→ℝ) (hx:A.mulVec x=0) :
    x=(x k/cof A k) • cof A := by
  have hc : cof A k≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
  let y := x-(x k/cof A k) • cof A
  have hy : A.mulVec y=0 := by
    change A.mulVecLin y=0
    simp only [y,map_sub,map_smul,Matrix.coe_mulVecLin,hx,cofactor_kernel,smul_zero,sub_zero]
  have hyk : y k=0 := by
    change x k-x k/cof A k*cof A k=0
    rw [div_mul_cancel₀ _ hc,sub_self]
  have hh := kernel_zero_on_facet A k hk y hy hyk
  exact sub_eq_zero.mp hh

#print axioms kernel_zero_on_facet
#print axioms cofactor_line
end GSTNativeContactKernelLine
