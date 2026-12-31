import Mathlib.Tactic
namespace GSTNativeRationalGramCorrection
open scoped BigOperators
variable {I K A : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K] [CommRing A] [Algebra K A]
def gramRead (e : I → A) (m : I → I → K) : A := ∑ i, ∑ j, m i j • (e i * e j)
def correction (b : I) (c : I → K) (i j : I) : K := (if i=b then c j/2 else 0) + (if j=b then c i/2 else 0)
theorem correction_symmetric (b : I) (c : I → K) (i j : I) : correction b c i j = correction b c j i := by simp only [correction, add_comm]
theorem correction_read (e : I → A) (b : I) (he : e b = 1) (c : I → K) : gramRead e (correction b c) = ∑ i, c i • e i := by
  classical
  have row (i : I) : (∑ j, (if i=b then c j/2 else 0) • (e i * e j)) = if i=b then (∑ j, (c j/2) • e j) else 0 := by
    by_cases h : i=b
    · subst i; simp [he]
    · simp [h]
  have col (i : I) : (∑ j, (if j=b then c i/2 else 0) • (e i * e j)) = (c i/2) • e i := by
    rw [Finset.sum_eq_single b]
    · simp [he]
    · intro j _ h; simp [h]
    · simp
  unfold gramRead correction
  simp only [add_smul, Finset.sum_add_distrib]
  simp_rw [row, col]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul]
  congr 1 <;> ring
end GSTNativeRationalGramCorrection
