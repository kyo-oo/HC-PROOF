import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
open scoped BigOperators
noncomputable section
namespace GSTNativeFiniteRootNavigation
open Polynomial

/-- Actual integer scalar navigation outside the forbidden roots of a
finite nonzero polynomial bank. Exact search bound, no generic choice. -/
theorem finite_root_navigation {E I:Type*} [Field E] [CharZero E] [Fintype I]
    (P:I→E[X]) (hP:∀ i,P i≠0) :
    ∃ n:ℕ,n≤∑ i,(P i).natDegree ∧ ∀ i,(P i).eval (n:E)≠0 := by
  classical
  let bad := Finset.univ.biUnion (fun i:I=>(P i).roots.toFinset)
  let N := ∑ i,(P i).natDegree
  let cand := (Finset.range (N+1)).image (fun n:ℕ=>(n:E))
  have hb : bad.card≤N :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun i _ => (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P i))))
  have hc : cand.card=N+1 := by
    simp [cand,Finset.card_image_of_injective _ (Nat.cast_injective)]
  obtain ⟨x,hx,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (show bad.card<cand.card by omega)
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨n,by have := Finset.mem_range.mp hn; omega,?_⟩
  intro i he
  apply hnot
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP i)).mpr he)

#print axioms finite_root_navigation
end GSTNativeFiniteRootNavigation
