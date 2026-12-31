import Mathlib.Tactic
namespace GSTNativePairedSideRepair
open scoped BigOperators
variable {J C B : Type*} [Fintype J] [AddCommGroup C] [Module ℚ C] [AddCommGroup B] [Module ℚ B]
theorem coherent_sum_zero (pair : J ≃ J) (sgn : J → ℚ) (g : J → B)
    (hs : ∀ j, sgn (pair j) = -sgn j) (hg : ∀ j, g (pair j)=g j) :
    (∑ j, sgn j • g j) = 0 := by
  let s : B := ∑ j, sgn j • g j
  have hh : s = -s := by
    calc
      s = ∑ j, sgn (pair j) • g (pair j) := (Equiv.sum_comp pair (fun j => sgn j • g j)).symm
      _ = -s := by simp [hs,hg,s,Finset.sum_neg_distrib]
  have ht : (2:ℚ) • s = 0 := by
    rw [two_smul]
    calc s+s = -s+s := congrArg (fun x => x+s) hh
         _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
theorem repaired_closed (d : C →ₗ[ℚ] B) (P : C) (R : J → C)
    (sgn : J → ℚ) (f g : J → B)
    (hP : d P = ∑ j, sgn j • f j)
    (hR : ∀ j, d (R j) = g j-f j)
    (hg : ∑ j, sgn j • g j = 0) :
    d (P+∑ j, sgn j • R j) = 0 := by
  simp only [map_add,map_sum,map_smul,hP,hR,smul_sub,Finset.sum_sub_distrib,hg,zero_sub,add_neg_cancel]
end GSTNativePairedSideRepair
