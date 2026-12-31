import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Genuine analytic first jet of an affine multivariable polynomial.
The analytic derivative and the algebraic partial derivations agree on
all coordinates, not merely on formal test functions.  No claim of
analytic chart compatibility for a supplied topological carrier is made. -/
noncomputable section
open scoped BigOperators
namespace GSTNativePolynomialAnalyticJet
open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def analyticJet (x : ι → ℂ) (f : MvPolynomial ι ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, eval x (pderiv i f) • ContinuousLinearMap.proj i

theorem analyticJet_apply (x : ι → ℂ) (f : MvPolynomial ι ℂ) (v : ι → ℂ) :
    analyticJet x f v = ∑ i, eval x (pderiv i f) * v i := by
  simp [analyticJet, ContinuousLinearMap.sum_apply, smul_eq_mul]

@[simp] theorem analyticJet_C (x : ι → ℂ) (c : ℂ) :
    analyticJet x (C c) = 0 := by
  ext v
  simp [analyticJet_apply]

@[simp] theorem analyticJet_X (x : ι → ℂ) (i : ι) :
    analyticJet x (X i) = ContinuousLinearMap.proj i := by
  ext v
  simp [analyticJet_apply, pderiv_X, Pi.single_apply, eq_comm, apply_ite]

theorem analyticJet_add (x : ι → ℂ) (f g : MvPolynomial ι ℂ) :
    analyticJet x (f+g) = analyticJet x f + analyticJet x g := by
  ext v
  simp only [analyticJet_apply, map_add, add_mul, Finset.sum_add_distrib,
    ContinuousLinearMap.add_apply]

theorem analyticJet_mul (x : ι → ℂ) (f g : MvPolynomial ι ℂ) :
    analyticJet x (f*g) = eval x f • analyticJet x g + eval x g • analyticJet x f := by
  ext v
  simp only [analyticJet_apply, pderiv_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

theorem polynomial_hasFDerivAt (f : MvPolynomial ι ℂ) (x : ι → ℂ) :
    HasFDerivAt (fun y : ι → ℂ => eval y f) (analyticJet x f) x := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C,analyticJet_C] using
      (hasFDerivAt_const (𝕜 := ℂ) c x)
  | add f g hf hg =>
    simpa only [map_add, analyticJet_add] using hf.fun_add hg
  | mul_X f i hf =>
    simpa only [map_mul,eval_X,analyticJet_mul,analyticJet_X] using
      hf.fun_mul (hasFDerivAt_apply (𝕜 := ℂ) i x)

theorem polynomial_fderiv (f : MvPolynomial ι ℂ) (x v : ι → ℂ) :
    fderiv ℂ (fun y : ι → ℂ => eval y f) x v =
      ∑ i, eval x (pderiv i f) * v i := by
  rw [(polynomial_hasFDerivAt f x).fderiv]
  exact analyticJet_apply x f v

variable {σ : Type*} [Fintype σ]

def relationJet (r : σ → MvPolynomial ι ℂ) (x : ι → ℂ) :
    (ι → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.pi (fun j => analyticJet x (r j))

theorem relations_haveFDerivAt (r : σ → MvPolynomial ι ℂ) (x : ι → ℂ) :
    HasFDerivAt (fun y j => eval y (r j)) (relationJet r x) x :=
  hasFDerivAt_pi.mpr (fun j => polynomial_hasFDerivAt (r j) x)

theorem relationJet_apply (r : σ → MvPolynomial ι ℂ) (x v : ι → ℂ) (j : σ) :
    relationJet r x v j = ∑ i, eval x (pderiv i (r j)) * v i :=
  analyticJet_apply x (r j) v

/-- An honest differentiable path in the true polynomial zero set has
tangent in the same Jacobian kernel as the algebraic derivation. -/
theorem path_tangent_in_kernel (r : σ → MvPolynomial ι ℂ)
    (γ : ℂ → (ι → ℂ)) (t : ℂ) (γ' : ℂ →L[ℂ] (ι → ℂ))
    (hγ : HasFDerivAt γ γ' t)
    (hzero : ∀ s, ∀ j, eval (γ s) (r j) = 0)
    (j : σ) :
    ∑ i, eval (γ t) (pderiv i (r j)) * γ' 1 i = 0 := by
  have hp : HasFDerivAt (fun s => eval (γ s) (r j))
      ((analyticJet (γ t) (r j)).comp γ') t :=
    (polynomial_hasFDerivAt (r j) (γ t)).comp t hγ
  have heq : (fun s => eval (γ s) (r j)) = fun _ : ℂ => 0 := funext fun s => hzero s j
  rw [heq] at hp
  have hz : ((analyticJet (γ t) (r j)).comp γ') = 0 := by
    rw [← hp.fderiv]
    simp
  have := congrArg (fun M : ℂ →L[ℂ] ℂ => M 1) hz
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    analyticJet_apply] using this

#print axioms polynomial_fderiv
#print axioms relations_haveFDerivAt
#print axioms path_tangent_in_kernel
end GSTNativePolynomialAnalyticJet
