import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
noncomputable section
namespace GSTNativeCyclicCoverSmoothness
open MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def dx (n : ℕ) (x y : K) : K := y * (((n : K)+1)*x^n+y^n)
def dy (n : ℕ) (x y : K) : K := x * (x^n+((n : K)+1)*y^n)

theorem pair_gradient_zero (n : ℕ) (x y : K)
    (hx : dx n x y = 0) (hy : dy n x y = 0) : x=0 ∧ y=0 := by
  unfold dx at hx
  unfold dy at hy
  cases n with
  | zero =>
    have hx' : y * (1+1:K)=0 := by simpa using hx
    have hy' : x * (1+1:K)=0 := by simpa using hy
    exact ⟨(mul_eq_zero.mp hy').resolve_right (by norm_num),(mul_eq_zero.mp hx').resolve_right (by norm_num)⟩
  | succ n =>
    by_cases h0 : x=0
    · subst x
      have hh : y * y^(n.succ)=0 := by simpa using hx
      refine ⟨rfl,?_⟩
      by_contra h
      exact (mul_ne_zero h (pow_ne_zero _ h)) hh
    by_cases h1 : y=0
    · subst y
      have hh : x * x^(n.succ)=0 := by simpa using hy
      refine ⟨?_,rfl⟩
      by_contra h
      exact (mul_ne_zero h (pow_ne_zero _ h)) hh
    exfalso
    have a := (mul_eq_zero.mp hx).resolve_left h1
    have b := (mul_eq_zero.mp hy).resolve_left h0
    have hd : ((n.succ : K)*((n.succ : K)+2))*x^(n.succ)=0 := by
      simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] at a b ⊢
      linear_combination ((n:K)+2)*a-b
    have hn : (n.succ : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnp : ((n.succ : K)+2) ≠ 0 := by
      exact_mod_cast (show n.succ+2 ≠ 0 by omega)
    exact (mul_ne_zero (mul_ne_zero hn hnp) (pow_ne_zero _ h0)) hd

theorem branch_gradient_zero {I : Type*} (n : ℕ) (z : K) (x y : I → K)
    (hz : ((n : K)+2)*z^(n+1)=0)
    (hx : ∀ i, dx n (x i) (y i)=0) (hy : ∀ i, dy n (x i) (y i)=0) :
    z=0 ∧ (∀ i,x i=0) ∧ (∀ i,y i=0) := by
  have hn : ((n : K)+2) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have z0 : z=0 := by
    by_contra h; exact (mul_ne_zero hn (pow_ne_zero _ h)) hz
  exact ⟨z0,fun i => (pair_gradient_zero n _ _ (hx i) (hy i)).1,
    fun i => (pair_gradient_zero n _ _ (hx i) (hy i)).2⟩

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Vars (I : Type*) := Option (I ⊕ I)
def explicitBranch (n : ℕ) : MvPolynomial (Vars I) K :=
  X none^(n+2) + ∑ i : I,
    (X ((some (Sum.inl i) : Vars I))^(n+1)*X ((some (Sum.inr i) : Vars I)) +
      X ((some (Sum.inl i) : Vars I))*X ((some (Sum.inr i) : Vars I))^(n+1))

theorem explicitBranch_homogeneous (n : ℕ) :
    (explicitBranch (K:=K) (I:=I) n).IsHomogeneous (n+2) := by
  unfold explicitBranch
  apply (isHomogeneous_X_pow none (n+2)).add
  apply IsHomogeneous.sum
  intro i hi
  apply IsHomogeneous.add
  · convert (isHomogeneous_X_pow ((some (Sum.inl i) : Vars I)) (n+1)).mul
      (isHomogeneous_X K ((some (Sum.inr i) : Vars I))) using 1 <;> omega
  · convert (isHomogeneous_X K ((some (Sum.inl i) : Vars I))).mul
      (isHomogeneous_X_pow ((some (Sum.inr i) : Vars I)) (n+1)) using 1 <;> omega

theorem derivative_z (n : ℕ) (v : Vars I → K) :
    eval v (pderiv none (explicitBranch n)) = ((n:K)+2)*v none^(n+1) := by
  simp [explicitBranch,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,Finset.sum_add_distrib]

theorem derivative_x (n : ℕ) (v : Vars I → K) (i : I) :
    eval v (pderiv ((some (Sum.inl i) : Vars I)) (explicitBranch n)) =
      dx n (v ((some (Sum.inl i) : Vars I))) (v ((some (Sum.inr i) : Vars I))) := by
  classical
  simp [explicitBranch,dx,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,Finset.sum_add_distrib,Finset.sum_ite_eq',eq_comm]
  ring

theorem derivative_y (n : ℕ) (v : Vars I → K) (i : I) :
    eval v (pderiv ((some (Sum.inr i) : Vars I)) (explicitBranch n)) =
      dy n (v ((some (Sum.inl i) : Vars I))) (v ((some (Sum.inr i) : Vars I))) := by
  classical
  simp [explicitBranch,dy,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,Finset.sum_add_distrib,Finset.sum_ite_eq',eq_comm]
  ring

/-- The actual polynomial has no projective gradient singularity. -/
theorem explicit_gradient_nonzero (n : ℕ) (v : Vars I → K) (hv : v ≠ 0) :
    ∃ i, eval v (pderiv i (explicitBranch n)) ≠ 0 := by
  by_contra! h
  obtain ⟨hz,hx,hy⟩ := branch_gradient_zero n (v none)
    (fun i => v ((some (Sum.inl i) : Vars I))) (fun i => v ((some (Sum.inr i) : Vars I)))
    (derivative_z n v ▸ h none)
    (fun i => derivative_x n v i ▸ h ((some (Sum.inl i) : Vars I)))
    (fun i => derivative_y n v i ▸ h ((some (Sum.inr i) : Vars I)))
  apply hv
  funext i
  cases i with
  | none => exact hz
  | some i => cases i with
    | inl i => exact hx i
    | inr i => exact hy i
#print axioms pair_gradient_zero
#print axioms branch_gradient_zero
#print axioms explicitBranch_homogeneous
#print axioms explicit_gradient_nonzero
end GSTNativeCyclicCoverSmoothness
