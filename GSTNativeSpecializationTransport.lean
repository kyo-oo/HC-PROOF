import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
noncomputable section
namespace GSTNativeSpecializationTransport
open scoped BigOperators
variable {I V : Type*} [AddCommGroup V] [Module ℚ V]
/-- Exact transport of a quotient class along verified two-branch
specialization ratios; valid in the actual cohomology quotient. -/
theorem path_ratio (c:I→V) (v:ℕ→I) (r:ℕ→ℚ) (h:∀ k,c (v (k+1))=r k • c (v k)) :
    ∀ n,c (v n)=(∏ k ∈ Finset.range n,r k) • c (v 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n,ih,smul_smul,Finset.prod_range_succ,mul_comm]

theorem inconsistent_cycle_zero (c:I→V) (v:ℕ→I) (r:ℕ→ℚ) (h:∀ k,c (v (k+1))=r k • c (v k))
    (n:ℕ) (hv:v n=v 0) (hr:(∏ k ∈ Finset.range n,r k)≠1) : c (v 0)=0 := by
  have hh := path_ratio c v r h n
  rw [hv] at hh
  have hz : ((∏ k ∈ Finset.range n,r k)-1) • c (v 0)=0 := by
    rw [sub_smul,one_smul,←hh,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hr)

theorem matching_balance {I J : Type*} [Nonempty I] [Nonempty J] (x : I→ℚ) (y : J→ℚ) (h : ∀ i j, x i+y j=0) :
    ∃ c:ℚ,(∀ i,x i=c) ∧ (∀ j,y j= -c) := by
  classical
  let i₀ := Classical.choice (inferInstance : Nonempty I)
  let j₀ := Classical.choice (inferInstance : Nonempty J)
  refine ⟨x i₀,?_,?_⟩
  · intro i; linarith [h i j₀,h i₀ j₀]
  · intro j; linarith [h i₀ j]
#print axioms path_ratio
#print axioms inconsistent_cycle_zero
#print axioms matching_balance
end GSTNativeSpecializationTransport
