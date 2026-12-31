import Mathlib.Tactic
namespace GSTNativeCyclicSheetContacts
open scoped BigOperators
variable {n : ℕ}
def read (a : Fin (n+1) → ℚ) (j : Fin n) := a j.succ - a 0
def differenceCoeffs (w : Fin n → ℚ) : Fin (n+1) → ℚ := Fin.cons (-∑ i,w i) w
theorem difference_sum (w : Fin n → ℚ) : ∑ i,differenceCoeffs w i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [differenceCoeffs]
theorem difference_read (w : Fin n → ℚ) (j : Fin n) :
    read (differenceCoeffs w) j = w j + ∑ i,w i := by
  simp [read,differenceCoeffs,sub_neg_eq_add]
theorem zero_sum_complete (a : Fin (n+1) → ℚ) (hs : ∑ i,a i = 0)
    (hr : ∀ j,read a j = 0) : a = 0 := by
  have he (j : Fin n) : a j.succ = a 0 := sub_eq_zero.mp (hr j)
  rw [Fin.sum_univ_succ] at hs
  simp_rw [he] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hm : ((n:ℚ)+1)*a 0 = 0 := by linear_combination hs
  have hz : a 0 = 0 := (mul_eq_zero.mp hm).resolve_left (by positivity)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hz
  · change a j.succ=0
    rw [he j,hz]
theorem solve_difference_reads (b : Fin n → ℚ) :
    ∃! w : Fin n → ℚ, ∀ j, w j + ∑ i,w i = b j := by
  let t := (∑ i,b i)/((n:ℚ)+1)
  let w := fun j => b j-t
  have hne : (n:ℚ)+1 ≠ 0 := by positivity
  have hs : ∑ i,w i = t := by
    simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold t
    field_simp [hne] <;> ring
  refine ⟨w,?_,?_⟩
  · intro j; rw [hs]; simp [w]
  · intro y hy
    have he (j : Fin n) : y j = b j - ∑ i,y i := by linarith [hy j]
    have hh := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => he j)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    have ht : ∑ i,y i = t := by
      unfold t
      apply (eq_div_iff hne).2
      linear_combination hh
    funext j
    rw [he j,ht]
#print axioms difference_sum
#print axioms difference_read
#print axioms zero_sum_complete
#print axioms solve_difference_reads
end GSTNativeCyclicSheetContacts
