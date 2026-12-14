import GSTOwnerNumericalVisibleFold
import GSTVandermondeKrylov

/-! # GST trace-arc source certificate
The owner trace interpolation supplies actual source combinations
only when trace values are genuine linear probe readings.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticTraceArc
open GSTVandermondeKrylov

variable {A H : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H]

/-- Distinct trace values on actual sources permit exact native interpolation.
Unlike independence of formal functions, the output is a genuine cycle. -/
theorem source_trace_interpolation {n : ℕ}
    (cl : A →ₗ[ℚ] H) (probe : Fin n → H →ₗ[ℚ] ℚ)
    (z : Fin n → A) (lam v : Fin n → ℚ)
    (hl : Function.Injective lam) (hv : ∀ i, v i ≠ 0)
    (hread : ∀ i k, probe i (cl (z k)) = lam i ^ (k : ℕ) * v i)
    (j : Fin n) :
    ∃ Z : A, ∀ i, probe i (cl Z) = if j=i then 1 else 0 := by
  refine ⟨∑ k : Fin n, scaledAdjugateRow lam v j k • z k, ?_⟩
  intro i
  simp only [map_sum, map_smul, smul_eq_mul, hread]
  exact fin_coefficients lam (fun a b h => hl h) v hv j i

/-- If a trace changes but its actual cohomology source stays fixed,
no pair of distinct evaluation columns can be certified by a linear read. -/
theorem fixed_class_cannot_read_distinct_trace
    (cl : A →ₗ[ℚ] H) (probe : H →ₗ[ℚ] ℚ) (a b : A)
    (hclass : cl a = cl b) (s t : ℚ)
    (ha : probe (cl a) = s) (hb : probe (cl b) = t) : s=t := by
  rw [← ha, ← hb, hclass]

/-- The GL₂ squared-trace expression is genuinely nonconstant already
at the two diagonal matrices diag(2,1), diag(3,1). -/
theorem two_squared_traces_distinct :
    ((2+1 : ℚ)^2/2) ≠ ((3+1 : ℚ)^2/3) := by norm_num

#print axioms source_trace_interpolation
#print axioms fixed_class_cannot_read_distinct_trace
end GSTOwnerExoticTraceArc
