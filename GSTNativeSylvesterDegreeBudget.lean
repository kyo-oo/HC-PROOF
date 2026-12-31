import GSTNativeWeightedDeterminantDegree
import Mathlib.RingTheory.Polynomial.Resultant.Basic
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeSylvesterDegreeBudget
open MvPolynomial Polynomial GSTNativeWeightedDeterminantDegree
variable {σ K:Type*} [CommRing K]

/-- The sharp degree budget de for the genuine Sylvester matrix in the
finite contact selector. d,e bound the combined parameter plus normal
degrees, so coefficient i contributes at most d-i or e-i. -/
theorem resultant_total_degree_le (f g : Polynomial (MvPolynomial σ K))
    (m n d e : ℕ) (hm:m≤d) (hn:n≤e)
    (hf:∀ i≤m, (((f.coeff i).totalDegree:ℤ)+i)≤d)
    (hg:∀ i≤n, (((g.coeff i).totalDegree:ℤ)+i)≤e) :
    (f.resultant g m n).totalDegree≤d*e := by
  let row (i:Fin (m+n)) : ℤ := -(i.val:ℤ)
  let col (j:Fin (m+n)) : ℤ := j.addCases (fun k:Fin m => (e:ℤ)+k.val) (fun k:Fin n => (d:ℤ)+k.val)
  unfold Polynomial.resultant
  apply weighted_det_degree _ row col
  · intro i j hj
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.val_castAdd] at hj ⊢
      split at hj
      next h =>
        simp only [if_pos h,row,col,Fin.addCases_left,Fin.addCases_right]
        change (j.val ≤ i.val ∧ i.val ≤ j.val+n) at h
        have hh:=hg (i.val-j.val) (by omega)
        change ((g.coeff (i.val-j.val)).totalDegree:ℤ) ≤ -(i.val:ℤ)+(e+j.val)
        omega
      next => exact (hj rfl).elim
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right] at hj ⊢
      split at hj
      next h =>
        simp only [if_pos h,row,col,Fin.addCases_left,Fin.addCases_right]
        change (j.val ≤ i.val ∧ i.val ≤ j.val+m) at h
        have hh:=hf (i.val-j.val) (by omega)
        change ((f.coeff (i.val-j.val)).totalDegree:ℤ) ≤ -(i.val:ℤ)+(d+j.val)
        omega
      next => exact (hj rfl).elim
  · have hb : (∑ i,row i)+(∑ j,col j)=(m:ℤ)*e+(n:ℤ)*d-(m:ℤ)*n := by
      rw [Fin.sum_univ_add,Fin.sum_univ_add]
      simp only [row,col,Fin.val_castAdd,Fin.val_natAdd,Fin.addCases_left,Fin.addCases_right,Nat.cast_add]
      simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    rw [hb]
    push_cast
    have hm' : 0≤(d:ℤ)-m := by omega
    have hn' : 0≤(e:ℤ)-n := by omega
    nlinarith [mul_nonneg hm' hn']

#print axioms resultant_total_degree_le
end GSTNativeSylvesterDegreeBudget
