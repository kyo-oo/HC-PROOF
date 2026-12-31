import GSTNativeFiniteRootNavigation

/-! Exact native root-wall navigation for any finite bank of nonzero
four-coordinate readbacks. This supplies the finite scalar selection in
the genuine compact rotation-avoidance countermodel. It is deliberately
not a source-surjectivity theorem. -/
noncomputable section
namespace GSTNativeCubicNavigationClearance
open Polynomial GSTNativeFiniteRootNavigation
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

def readPoly (g : Fin 4 → K) : K[X] := ∑ i:Fin 4, C (g i) * X^i.val

theorem readPoly_coeff (g : Fin 4 → K) (i : Fin 4) : (readPoly g).coeff i.val = g i := by
  unfold readPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro j hj hji
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : i.val≠j.val:=fun h=>hji (Fin.ext h.symm)
    simp [hne,Ne.symm hne]
  · simp

theorem readPoly_ne_zero (g : Fin 4 → K) (h:∃ i,g i≠0) : readPoly g≠0 := by
  obtain ⟨i,hi⟩:=h
  intro hz
  apply hi
  rw [←readPoly_coeff g i,hz,Polynomial.coeff_zero]

theorem readPoly_degree (g : Fin 4 → K) : (readPoly g).natDegree≤3 := by
  unfold readPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_mul_le).trans (by simp; omega)

theorem finite_four_read_clearance {I:Type*} [Fintype I]
    (g:I→Fin 4→K) (hg:∀ j,∃ i,g j i≠0) :
    ∃ n:ℕ,n≤3*Fintype.card I ∧ ∀ j, (∑ i:Fin 4,g j i*(n:K)^i.val)≠0 := by
  obtain ⟨n,hn,hp⟩ := finite_root_navigation (fun j=>readPoly (g j))
    (fun j=>readPoly_ne_zero _ (hg j))
  refine ⟨n,?_,?_⟩
  · calc
      n ≤ ∑ j,(readPoly (g j)).natDegree := hn
      _ ≤ ∑ _j:I,3 := Finset.sum_le_sum (fun j _=>readPoly_degree (g j))
      _ = 3*Fintype.card I := by simp [Nat.mul_comm]
  · intro j
    have hh := hp j
    unfold readPoly at hh
    rw [Polynomial.eval_finsetSum] at hh
    simpa using hh

#print axioms finite_four_read_clearance
end GSTNativeCubicNavigationClearance
