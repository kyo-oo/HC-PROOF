import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
namespace GSTNativeBranchParitySignature
open scoped BigOperators
variable {K : Type*} [Fintype K] [DecidableEq K]
theorem disjoint_signature_spans {D : Type*} [DecidableEq D]
    (A B : K → D → ZMod 2) (ha : ∀ d, (∃ i, A i d ≠ 0) → ∀ j, B j d=0)
    (c e : K → ZMod 2)
    (h : ∀ d, ∑ i,A i d*c i = ∑ i,B i d*e i) :
    ∀ d, ∑ i,A i d*c i=0 ∧ ∑ i,B i d*e i=0 := by
  intro d
  by_cases hA : ∃ i, A i d≠0
  · have ht : ∑ i,B i d*e i=0 := by simp [ha d hA]
    exact ⟨(h d).trans ht,ht⟩
  · push_neg at hA
    have ht : ∑ i,A i d*c i=0 := by simp [hA]
    exact ⟨ht,(h d).symm.trans ht⟩
end GSTNativeBranchParitySignature
