import GSTNativeDiagonalQuadraticMoments
open Finset Polynomial
open scoped BigOperators
noncomputable section
namespace GSTNativeDiagonalSmoothness
variable {F I:Type*} [Field F] [DecidableEq I]
variable (s:Finset I) (a x:I→F)

/-- If all monomial weighted reads vanish through the size of the
genuine nonzero support, all individual weights vanish. -/
theorem vandermonde_zero (h:Set.InjOn a s) (z:I→F)
    (hz:∀ k<s.card,∑ i∈s,a i^k*z i=0) :
    ∀ i∈s,z i=0 := by
  classical
  intro i hi
  let f:=Lagrange.basis s a i
  have hf:f.natDegree<s.card := by
    rw [show f.natDegree=s.card-1 from Lagrange.natDegree_basis h hi]
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨i,hi⟩) (by decide)
  have hread : ∑ j∈s,f.eval (a j)*z j=0 := by
    simp_rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,hz k (lt_of_lt_of_le (Finset.mem_range.mp hk) hf),mul_zero]
  have hd : ∑ j∈s,f.eval (a j)*z j=z i := by
    rw [Finset.sum_eq_single i]
    · simp [f,Lagrange.eval_basis_self h hi]
    · intro j hj hji
      simp [f,Lagrange.eval_basis_of_ne hji.symm hj]
    · intro hn
      exact (hn hi).elim
  exact hd.symm.trans hread

/-- Actual Jacobian dependence is impossible on any nonzero common
diagonal-moment point.  The polynomial g encodes a candidate relation
among the first r rows, not an assumed rank certificate. -/
theorem no_gradient_relation [CharZero F] (h:Set.InjOn a s) (r:ℕ)
    (hx:∃ i∈s,x i≠0) (hQ:∀ k<r,∑ i∈s,a i^k*(x i)^2=0)
    (g:F[X]) (hg:g.natDegree<r) (hgrad:∀ i∈s,g.eval (a i)*x i=0) : g=0 := by
  classical
  by_contra hg0
  let t:=s.filter (fun i=>x i≠0)
  have ht:t⊆s:=Finset.filter_subset _ _
  have htcard:t.card≤g.natDegree := by
    by_contra! hc
    have hdeg:g.degree<(t.card:WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hc)
    apply hg0
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero t (h.mono ht) hdeg
    intro i hi
    exact (mul_eq_zero.mp (hgrad i (ht hi))).resolve_right (Finset.mem_filter.mp hi).2
  have hQ' : ∀ k<t.card,∑ i∈t,a i^k*(x i)^2=0 := by
    intro k hk
    have hh:=hQ k (lt_trans (hk.trans_le htcard) hg)
    have hsum : (∑ i∈t,a i^k*(x i)^2)=(∑ i∈s,a i^k*(x i)^2) := by
      apply Finset.sum_subset ht
      intro i hi hin
      have hz:x i=0 := by
        by_contra hz
        exact hin (Finset.mem_filter.mpr ⟨hi,hz⟩)
      simp [hz]
    rw [hsum,hh]
  obtain ⟨i,hi,hxi⟩:=hx
  have hi':i∈t:=Finset.mem_filter.mpr ⟨hi,hxi⟩
  exact (pow_ne_zero 2 hxi) (vandermonde_zero t a (h.mono ht) (fun j=>x j^2) hQ' i hi')

#print axioms vandermonde_zero
#print axioms no_gradient_relation
end GSTNativeDiagonalSmoothness
