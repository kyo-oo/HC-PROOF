import GSTNativeCriticalNormalContacts
import GSTNativeContactCofactors
import Mathlib.Tactic
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeContactDetNormalization
open GSTNativeCriticalNormalContacts GSTNativeContactCofactors

def aug {m:ℕ} (v:Fin (m+1)→Fin m→ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j => Fin.cases 1 (fun r=>v j r) i

theorem aug_det {m:ℕ} (v:Fin (m+1)→Fin m→ℝ) : (aug v).det=(normalMat v).det := by
  let B := aug v
  let D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => Fin.cases 1 (fun r=>v j r-v 0 r) i
  let c : Fin (m+1)→ℝ := Fin.cases 0 (fun r=>-v 0 r)
  have hd : D.det=B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by rfl)
    intro i j
    refine Fin.cases ?_ (fun r=>?_) i
    · simp [D,B,aug,c]
    · simp [D,B,aug,c]
      ring
  have hminor : D.submatrix (0:Fin (m+1)).succAbove Fin.succ=normalMat v := by
    ext i j
    simp [Matrix.submatrix,D,Fin.succAbove_zero,normalMat]
  change B.det=(normalMat v).det
  rw [←hd,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have hrest : (∑ i:Fin m, (-1:ℝ)^i.succ.val * D i.succ 0 * (D.submatrix i.succ.succAbove Fin.succ).det)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [D]
  rw [hrest,add_zero,hminor]
  simp [D]

def augRect {m:ℕ} (v:Fin (m+2)→Fin m→ℝ) : Matrix (Fin (m+1)) (Fin (m+2)) ℝ :=
  fun i j => Fin.cases 1 (fun r=>v j r) i

theorem cofactor_is_oriented_facet {m:ℕ} (v:Fin (m+2)→Fin m→ℝ) (k:Fin (m+2)) :
    cof (augRect v) k=(-1:ℝ)^k.val*(normalMat (fun j=>v (k.succAbove j))).det := by
  unfold cof
  have h : (augRect v).submatrix id k.succAbove=aug (fun j=>v (k.succAbove j)) := by
    ext i j
    rfl
  rw [h,aug_det]

#print axioms aug_det
#print axioms cofactor_is_oriented_facet
end GSTNativeContactDetNormalization
