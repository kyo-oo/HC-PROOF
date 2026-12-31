import GSTNativeFiniteRootNavigation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Derivative
open Finset Polynomial
open scoped BigOperators
noncomputable section
namespace GSTNativeDiagonalQuadraticMoments

variable {F : Type*} [Field F] {I : Type*} [DecidableEq I]
variable (s : Finset I) (a : I → F)

def rootProduct : F[X] := ∏ i ∈ s, (X - C (a i))

def readWeight (i : I) : F := (∏ j ∈ s.erase i, (a i - a j))⁻¹

theorem readWeight_eq_derivative {i : I} (hi : i ∈ s) :
    readWeight s a i = ((rootProduct s a).derivative.eval (a i))⁻¹ := by
  unfold rootProduct readWeight
  rw [← Finset.mul_prod_erase s (fun j => X - C (a j)) hi]
  simp [Polynomial.derivative_mul, Polynomial.eval_prod]

theorem moment_of_degree (h : Set.InjOn a s) (f : F[X])
    (hf : f.natDegree < s.card - 1) :
    ∑ i ∈ s, f.eval (a i) * readWeight s a i = 0 := by
  have hd : f.degree < (s.card : WithBot ℕ) := by
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (Nat.lt_of_lt_of_le hf (Nat.sub_le _ _)))
  have hpoly := Lagrange.eq_interpolate (s:=s) (v:=a) h hd
  have hc := congrArg (fun p : F[X] => p.coeff (s.card - 1)) hpoly
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hf, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hc
  refine Eq.trans ?_ hc.symm
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_C_mul]
  rw [← Lagrange.natDegree_basis h hi, Polynomial.coeff_natDegree, Lagrange.leadingCoeff_basis h hi]
  rfl

theorem moment (h : Set.InjOn a s) {m : ℕ}
    (hm : m < s.card - 1) :
    ∑ i ∈ s, (a i)^m * ((rootProduct s a).derivative.eval (a i))⁻¹ = 0 := by
  have hX : ((X:F[X])^m).natDegree < s.card-1 := by simpa using hm
  have H := moment_of_degree s a h ((X:F[X])^m) hX
  simp only [Polynomial.eval_pow,Polynomial.eval_X] at H
  rw [← H]
  exact Finset.sum_congr rfl fun i hi => by rw [readWeight_eq_derivative s a hi]

theorem weight_nonzero (h : Set.InjOn a s) {i : I} (hi : i ∈ s) :
    readWeight s a i ≠ 0 := by
  unfold readWeight
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
  intro j hj
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 ((h hi (Finset.mem_erase.mp hj).2 he).symm))

/-- Each actual signed evaluation vector lies in the common zeros of
all requested diagonal moments, independent of any class receipts. -/
theorem diagonal_eval_vanishes (h : Set.InjOn a s) (c ε : I → F)
    (hc : ∀ i ∈ s, c i ^ 2 = readWeight s a i)
    (hε : ∀ i ∈ s, ε i ^ 2 = 1)
    (f : F[X]) (p k : ℕ) (hf : f.natDegree ≤ p)
    (hk : k + 2*p < s.card-1) :
    ∑ i ∈ s, a i ^ k * (ε i * c i * f.eval (a i)) ^ 2 = 0 := by
  have hd : (((X : F[X])^k) * f^2).natDegree < s.card-1 := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Polynomial.natDegree_pow_le_of_le 2 hf) k) hk
  have hm := moment_of_degree s a h (((X : F[X])^k) * f^2) hd
  have he : ∑ i ∈ s, a i ^ k * (ε i * c i * f.eval (a i)) ^ 2 =
      ∑ i ∈ s, (((X : F[X])^k) * f^2).eval (a i) * readWeight s a i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_pow, hε i hi, hc i hi, one_mul]
    ring
  exact he.trans hm

end GSTNativeDiagonalQuadraticMoments
#print axioms GSTNativeDiagonalQuadraticMoments.moment

#print axioms GSTNativeDiagonalQuadraticMoments.diagonal_eval_vanishes
#print axioms GSTNativeDiagonalQuadraticMoments.weight_nonzero
