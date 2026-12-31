import GSTNativeContactEndpointCancellation
import Mathlib.Tactic
open scoped BigOperators Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace GSTNativeContactWeightedCancellation
open GSTNativeContactEndpointCancellation GSTNativeContactCofactors

theorem weighted_two_cancel {I:Type*} [Fintype I] (P:I→Prop) (c:I→ℝ) (r:I→ℚ)
    (k q:I) (hneq:q≠k) (hs:c q*c k<0) (hP:∀ j,P j↔j=k∨j=q) (hr:r k=r q) :
    (∑ j, if P j then (if 0<c j then (1:ℚ) else -1)*r j else 0)=0 := by
  classical
  let f : I→ℚ := fun j => (if 0<c j then 1 else -1)*r j
  have hpt : ∀ j, (if P j then f j else 0)=(if j=k then f k else 0)+(if j=q then f q else 0) := by
    intro j
    by_cases hjk:j=k
    · subst j; simp [hP,hneq.symm]
    · by_cases hjq:j=q
      · subst j; simp [hP,hneq]
      · simp [hP,hjk,hjq]
  change (∑ j, if P j then f j else 0)=0
  simp_rw [hpt]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rcases mul_neg_iff.mp hs with ⟨hq,hk⟩|⟨hq,hk⟩
  · simp [f,hq,not_lt_of_ge hk.le,hr]
  · simp [f,hk,not_lt_of_ge hq.le,hr]

/-- Signed facet cancellation after the verified common generic shift.
The weight is any independently determined connected-component read
constant on the two true feasible endpoints. -/
theorem weighted_facets_cancel {m:ℕ} (A:Matrix (Fin (m+1)) (Fin (m+2)) ℝ)
    (b:Fin (m+1)→ℝ) (hrow:∀ j,A 0 j=1)
    (hgeneric:∀ w,A.mulVec w=b→∀ k l,w k=0→w l=0→k=l)
    (hn:∀ k,Hit A b k→(A.submatrix id k.succAbove).det≠0)
    (r:Fin (m+2)→ℚ) (hr:∀ k q,Hit A b k→Hit A b q→ r k=r q) :
    (∑ j,if Hit A b j then (if 0<cof A j then (1:ℚ) else -1)*r j else 0)=0 := by
  classical
  by_cases h:∃ k,Hit A b k
  · obtain ⟨k,hk⟩:=h
    obtain ⟨w,hAw,hw,hwk⟩:=hk
    have hk' : Hit A b k := ⟨w,hAw,hw,hwk⟩
    obtain ⟨q,hq,hs,hP⟩:=two_endpoint_contacts A b hrow hgeneric k w (hn k hk') hAw hw hwk
    exact weighted_two_cancel (Hit A b) (cof A) r k q hq hs hP (hr k q hk' ((hP q).mpr (Or.inr rfl)))
  · push_neg at h
    simp [h]
#print axioms weighted_two_cancel
#print axioms weighted_facets_cancel
end GSTNativeContactWeightedCancellation
