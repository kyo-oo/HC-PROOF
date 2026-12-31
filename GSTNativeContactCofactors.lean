import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeContactCofactors

/-- The signed maximal minors of the genuine augmented normal matrix.
Their signs are the oriented facet signs including the alternating
simplicial boundary sign. -/
def cof {m : ℕ} (A : Matrix (Fin m) (Fin (m+1)) ℝ) (j : Fin (m+1)) : ℝ :=
    (-1:ℝ)^(j:ℕ) * (A.submatrix id j.succAbove).det

theorem cofactor_kernel {m : ℕ} (A : Matrix (Fin m) (Fin (m+1)) ℝ) :
    A.mulVec (cof A)=0 := by
  ext r
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => Fin.cases (A r j) (fun k => A k j) i
  have hB : B.det=0 := by
    apply Matrix.det_zero_of_row_eq (i:=0) (j:=r.succ)
    · exact (Fin.succ_ne_zero r).symm
    · funext j
      simp [B]
  rw [Matrix.det_succ_row_zero] at hB
  rw [Matrix.mulVec_apply_eq_sum]
  change (∑ j : Fin (m+1), A r j * cof A j)=0
  rw [←hB]
  apply Finset.sum_congr rfl
  intro j _
  unfold cof
  have hm : B.submatrix Fin.succ j.succAbove=A.submatrix id j.succAbove := by
    ext i k
    rfl
  rw [hm]
  change A r j * ((-1:ℝ)^(j:ℕ) * _) = (-1:ℝ)^(j:ℕ) * A r j * _
  ring
#print axioms cofactor_kernel
end GSTNativeContactCofactors
