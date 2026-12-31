import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic

/-! Coefficient faithfulness of the degree-budgeted native jet,
at the translated origin. A certified jet read through the true global
degree is faithful; a fixed order without a degree bound is not. -/
noncomputable section
namespace GSTNativeDegreeBudgetedJet
open MvPolynomial
variable {σ K:Type*} [CommRing K]

theorem mv_degree_jet_faithful (P:MvPolynomial σ K) (D:ℕ)
    (hdeg:P.totalDegree≤D)
    (hjet:∀ a:σ→₀ℕ, a.sum (fun _ n=>n)≤D → P.coeff a=0) : P=0 := by
  classical
  ext a
  by_cases ha:a∈P.support
  · simpa using hjet a ((MvPolynomial.le_totalDegree ha).trans hdeg)
  · simpa using (MvPolynomial.notMem_support_iff.mp ha)

theorem univariate_shifted_jet_faithful (P:Polynomial K) (x:K) (D:ℕ)
    (hdeg:P.natDegree≤D)
    (hjet:∀ n≤D, (Polynomial.taylor x P).coeff n=0) : P=0 := by
  have hzero : Polynomial.taylor x P=0 := by
    ext n
    by_cases hn:n≤D
    · simpa using hjet n hn
    · have hlt:(Polynomial.taylor x P).natDegree<n := by
        rw [Polynomial.natDegree_taylor]
        omega
      simpa using Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hh := congrArg (Polynomial.taylor (-x)) hzero
  simpa [Polynomial.taylor_taylor] using hh

#print axioms mv_degree_jet_faithful
#print axioms univariate_shifted_jet_faithful
end GSTNativeDegreeBudgetedJet
