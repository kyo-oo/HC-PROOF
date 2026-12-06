import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The GST projective degree trace can replace the separate degree bound
in the bounded-Chow return when the numerator is effective. The class
identity is supplied by the existing quantized approximation theorem.
No effective source is manufactured by this budget lemma. -/

open scoped BigOperators

namespace GSTNativeEffectiveChowBudget

theorem exact_trace_and_budget
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (trace : V →ₗ[ℚ] ℚ) (alpha cut numerator : V) (k : ℚ)
    (m C : ℕ)
    (hdenominator : m ≤ C)
    (hclass : numerator = (m : ℚ) • (alpha + k • cut))
    (hbudget : 0 ≤ trace alpha + k * trace cut) :
    trace numerator = (m : ℚ) * (trace alpha + k * trace cut) ∧
      trace numerator ≤ (C : ℚ) * (trace alpha + k * trace cut) := by
  have hexact : trace numerator = (m : ℚ) * (trace alpha + k * trace cut) := by
    rw [hclass, map_smul, map_add, map_smul]
    rfl
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hmc : (m : ℚ) ≤ (C : ℚ) := by exact_mod_cast hdenominator
  exact mul_le_mul_of_nonneg_right hmc hbudget

/-- For integral effective support, positive multiplicity and positive
integral projective degree cost at least one unit per distinct component. -/
theorem support_card_le_degree
    {ι : Type*} (support : Finset ι) (coeff degree : ι → ℚ)
    (hcoeff : ∀ i ∈ support, 1 ≤ coeff i)
    (hdegree : ∀ i ∈ support, 1 ≤ degree i) :
    (support.card : ℚ) ≤ ∑ i ∈ support, coeff i * degree i := by
  calc
    _ = ∑ _i ∈ support, (1 : ℚ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      have hp : 0 ≤ degree i := le_trans (by norm_num) (hdegree i hi)
      calc
        (1 : ℚ) ≤ degree i := hdegree i hi
        _ = 1 * degree i := (one_mul _).symm
        _ ≤ coeff i * degree i := mul_le_mul_of_nonneg_right (hcoeff i hi) hp

/-- A signed GST construction needs a separate budget for only one of
its two effective legs. Exact trace matching bounds the other leg. -/
theorem signed_budget_of_one_controlled_leg
    (positiveDegree negativeDegree targetTrace negativeBound : ℚ) (m C : ℕ)
    (hdenominator : m ≤ C) (hnegative : negativeDegree ≤ negativeBound)
    (htrace : positiveDegree - negativeDegree = (m : ℚ) * targetTrace) :
    positiveDegree ≤ negativeBound + (C : ℚ) * |targetTrace| := by
  have hm : (m : ℚ) ≤ (C : ℚ) := by exact_mod_cast hdenominator
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
  have hx : (m : ℚ) * targetTrace ≤ (C : ℚ) * |targetTrace| :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self targetTrace) hm0)
      (mul_le_mul_of_nonneg_right hm (abs_nonneg targetTrace))
  calc
    positiveDegree = negativeDegree + (m : ℚ) * targetTrace := by rw [← htrace]; ring
    _ ≤ _ := add_le_add hnegative hx

/-- Signed classes do not bound the degrees of an arbitrary pair of
effective representatives, even at denominator one. -/
theorem signed_pair_cancels_unbounded_degree (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ N < b ∧ (a : ℚ) - (b : ℚ) = 1 := by
  refine ⟨N + 2, N + 1, Nat.lt_trans (Nat.lt_succ_self N)
    (Nat.lt_succ_self (N + 1)), Nat.lt_succ_self N, ?_⟩
  norm_num [Nat.cast_add]

#print axioms exact_trace_and_budget
#print axioms support_card_le_degree
#print axioms signed_budget_of_one_controlled_leg
#print axioms signed_pair_cancels_unbounded_degree

/-- Quadratic spectral anchor readout. The two signed sheets cancel
linearly but their squared classes preserve the cross term. The linear
map is the actual geometric pushforward only when supplied independently. -/
theorem quadratic_anchor_exact
    {R V : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module ℚ V]
    (ret : R →ₗ[ℚ] V) (alpha anchor : R) (x : V) (m : ℚ)
    (haa : ret (alpha^2) = 0) (hbb : ret (anchor^2) = 0)
    (hab : ret (alpha * anchor) = x) :
    ret ((m • (alpha + anchor))^2 + ((-m) • (alpha + anchor))^2) =
      (4*m^2) • x := by
  have h : (m • (alpha + anchor))^2 + ((-m) • (alpha + anchor))^2 =
      (m^2) • (alpha^2 + alpha^2 +
        (alpha*anchor + alpha*anchor + alpha*anchor + alpha*anchor) +
        anchor^2 + anchor^2) := by
    simp only [Algebra.smul_def, map_pow, map_neg]
    ring
  rw [h]
  simp only [map_smul, map_add, haa, hbb, hab, zero_add, add_zero, smul_add]
  rw [← add_smul, ← add_smul, ← add_smul]
  congr 1
  ring

theorem quadratic_anchor_normalized
    {R V : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module ℚ V]
    (ret : R →ₗ[ℚ] V) (alpha anchor : R) (x : V) (m : ℚ)
    (hm : m ≠ 0)
    (haa : ret (alpha^2) = 0) (hbb : ret (anchor^2) = 0)
    (hab : ret (alpha * anchor) = x) :
    (4*m^2)⁻¹ •
      ret ((m • (alpha + anchor))^2 + ((-m) • (alpha + anchor))^2) = x := by
  rw [quadratic_anchor_exact ret alpha anchor x m haa hbb hab, smul_smul]
  have hne : (4*m^2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm)
  rw [inv_mul_cancel₀ hne, one_smul]

#print axioms quadratic_anchor_exact
#print axioms quadratic_anchor_normalized

end GSTNativeEffectiveChowBudget
