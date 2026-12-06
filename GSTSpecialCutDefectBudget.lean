import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Arithmetic and linear checks for the special-cut source obstruction.
This does not formalize its blowup, weak Lefschetz or local geometry. -/

open scoped BigOperators

namespace GSTSpecialCutDefectBudget

theorem conormal_rank_drop_coefficient (p d : ℚ) :
    ((p + 1) * p / 2 - (p + 1) * d + d^2) -
      (p - 1) * (p + 1 - d) + p * (p - 1) / 2 = (d - 1)^2 := by
  ring

theorem primitive_self_pairing (d v : ℚ) (hd : d ≠ 0) :
    (1 - v) / d - 2 / d + d * (1 / d)^2 = -v / d := by
  field_simp
  ring

theorem cubic_plane_checkpoint :
    ((3 : ℚ) - 1)^2 = 4 ∧
      ((1 - (1 - 3)^3) / 3 : ℚ) - 1 / 3 = 8 / 3 := by
  norm_num

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem inherited_span_cannot_detect (read : V →ₗ[ℚ] ℚ) (known : Set V)
    (h : ∀ z ∈ known, read z = 0) (x : V) (hx : x ∈ Submodule.span ℚ known) :
    read x = 0 := by
  have hb : Submodule.span ℚ known ≤ LinearMap.ker read :=
    Submodule.span_le.mpr fun z hz => LinearMap.mem_ker.mpr (h z hz)
  exact LinearMap.mem_ker.mp (hb hx)

/-- Pairing-generated sources fixed by a reflection cannot produce a
nonzero sign channel. This is the rational linear separation used in
the orthogonal K3 determinant-source theorem. -/
theorem sign_channel_not_in_fixed_span
    (rho : V →ₗ[ℚ] V) (known : Set V)
    (hfixed : ∀ x ∈ known, rho x = x) (z : V)
    (hz : z ≠ 0) (hsign : rho z = -z) :
    z ∉ Submodule.span ℚ known := by
  intro hmem
  have hs : Submodule.span ℚ known ≤ LinearMap.ker (rho - LinearMap.id) := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    change rho x - x = 0
    rw [hfixed x hx, sub_self]
  have hk := LinearMap.mem_ker.mp (hs hmem)
  change rho z - z = 0 at hk
  have heq : z = -z := (sub_eq_zero.mp hk).symm.trans hsign
  have hadd : z + z = 0 := calc
    z + z = -z + z := congrArg (fun w => w + z) heq
    _ = 0 := neg_add_cancel z
  have htwo : (2 : ℚ) • z = 0 := by
    rw [two_smul, hadd]
  apply hz
  calc
    z = (1 / 2 : ℚ) • ((2 : ℚ) • z) := by
      rw [smul_smul]
      norm_num
    _ = 0 := by rw [htwo, smul_zero]

/-- A genuine cycle operator projecting to a line with a nonzero period
extracts a native representative of that line's generator. -/
theorem extract_native_line {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : C →ₗ[ℚ] V) (P : C →ₗ[ℚ] C)
    (proj : V →ₗ[ℚ] V) (period : V →ₗ[ℚ] ℚ)
    (z : V) (hline : ∀ v, ∃ a : ℚ, proj v = a • z)
    (hcomm : ∀ c, cl (P c) = proj (cl c))
    (hperiod : ∀ v, period (proj v) = period v)
    (c : C) (hc : period (cl c) ≠ 0) :
    ∃ witness : C, cl witness = z := by
  obtain ⟨a, ha⟩ := hline (cl c)
  have hne : a ≠ 0 := by
    intro hab
    apply hc
    rw [← hperiod (cl c), ha, hab, zero_smul, map_zero]
  refine ⟨a⁻¹ • P c, ?_⟩
  rw [map_smul, hcomm, ha, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Independent size blocks must pay the triangular length budget. -/
theorem ordered_sizes_lower (a : ℕ → ℕ) (h0 : 1 ≤ a 0)
    (hstep : ∀ i, a i < a (i + 1)) : ∀ i, i + 1 ≤ a i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    have h := hstep i
    omega

theorem triangular_sum_double (d : ℕ) :
    (∑ i ∈ Finset.range d, (i + 1)) * 2 = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    ring

theorem distinct_incidence_length_budget (a : ℕ → ℕ) (d n : ℕ)
    (h0 : 1 ≤ a 0) (hstep : ∀ i, a i < a (i + 1))
    (hn : (∑ i ∈ Finset.range d, a i) ≤ n) :
    d * (d + 1) ≤ 2 * n := by
  have hl : (∑ i ∈ Finset.range d, (i + 1)) ≤ ∑ i ∈ Finset.range d, a i :=
    Finset.sum_le_sum fun i _ => ordered_sizes_lower a h0 hstep i
  calc
    d * (d + 1) = (∑ i ∈ Finset.range d, (i + 1)) * 2 :=
      (triangular_sum_double d).symm
    _ ≤ n * 2 := Nat.mul_le_mul_right 2 (hl.trans hn)
    _ = 2 * n := Nat.mul_comm n 2

theorem picard_one_threshold : (21 : ℕ) * 22 / 2 = 231 := by decide

#print axioms distinct_incidence_length_budget
#print axioms picard_one_threshold

#print axioms sign_channel_not_in_fixed_span
#print axioms extract_native_line

#print axioms conormal_rank_drop_coefficient
#print axioms primitive_self_pairing
#print axioms cubic_plane_checkpoint
#print axioms inherited_span_cannot_detect

end GSTSpecialCutDefectBudget
