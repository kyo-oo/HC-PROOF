import GSTClassicalHodgeAtomicAnnihilator
import GSTClassicalHodgeIntegralSquareLocalization
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Native GST worldtrace return on the unchanged variety

The owner's successive radix windows and finite-support denominator
clearing give an exact source recovery law in the 3-power topology.
The sources may change with the window; no archimedean convergence,
uniform degree, or bounded cycle denominators are required.

The crucial input is that the window witnesses are genuine native
classes (not compact information states). This file proves the
arithmetic return, not the universal geometric supply of such witnesses.
-/

noncomputable section
open scoped BigOperators
namespace GSTNativeWorldtraceSourceReturn

open GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeIntegralSquareLocalization

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]

/-- Decode one integral finite worldtrace address in a genuine rational basis. -/
def decode (b : Module.Basis ι ℚ M) (a : ι → ℤ) : M :=
  ∑ i, (a i : ℚ) • b i

/-- Clearing one fixed detector, rather than the changing sources,
gives an integral worldtrace readout. -/
theorem decoded_integral_readout (b : Module.Basis ι ℚ M)
    (ell : M →ₗ[ℚ] ℚ) (D : ℕ) (c : ι → ℤ)
    (hc : ∀ i, (D : ℚ) * ell (b i) = (c i : ℚ))
    (a : ι → ℤ) :
    ((∑ i, c i * a i : ℤ) : ℚ) = (D : ℚ) * ell (decode b a) := by
  unfold decode
  push_cast
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, smul_eq_mul, ← hc i]
  ring

/-- A fixed nonzero integral charge cannot disappear in every
successive native ternary window. -/
theorem ternary_window_detects (t : ℤ) (ht : t ≠ 0) :
    ¬ ((3 : ℤ) ^ t.natAbs ∣ t) := by
  intro h
  have hn : (0 : ℕ) < t.natAbs := Nat.pos_of_ne_zero
    (fun hz => ht (Int.natAbs_eq_zero.mp hz))
  have hd := Int.natAbs_dvd_natAbs.mpr h
  have hd' : 3 ^ t.natAbs ∣ t.natAbs := by
    simpa [Int.natAbs_pow] using hd
  have hle := Nat.le_of_dvd hn hd'
  exact (not_lt_of_ge hle) (Nat.lt_pow_self (by decide : 1 < (3 : ℕ)))

/-- All actual congruent source returns imply exact membership, even
without a bound on their integer coordinate sizes or cycle degrees. -/
theorem mem_of_native_worldtrace_windows
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M) (a : ι → ℤ)
    (hwindow : ∀ k : ℕ, ∃ d : ι → ℤ,
      decode b (fun i => a i + (3 : ℤ)^k * d i) ∈ U) :
    decode b a ∈ U := by
  classical
  by_contra hnot
  obtain ⟨ell, hkill, hdet⟩ :=
    exists_linearFunctional_separating_submodule U (decode b a) hnot
  obtain ⟨D, hD, c, hc⟩ :=
    finite_rational_clear_denominators (fun i => ell (b i))
  let t : ℤ := ∑ i, c i * a i
  have htc : (t : ℚ) = (D : ℚ) * ell (decode b a) :=
    decoded_integral_readout b ell D c hc a
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have ht : t ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at htc
    exact (mul_ne_zero hDq hdet) htc.symm
  obtain ⟨d, hd⟩ := hwindow t.natAbs
  have hzeroQ :
      ((∑ i, c i * (a i + (3 : ℤ)^t.natAbs * d i) : ℤ) : ℚ) = 0 := by
    rw [decoded_integral_readout b ell D c hc, hkill _ hd, mul_zero]
  have hzero :
      (∑ i, c i * (a i + (3 : ℤ)^t.natAbs * d i) : ℤ) = 0 := by
    exact_mod_cast hzeroQ
  have hsum :
      (∑ i, c i * (a i + (3 : ℤ)^t.natAbs * d i) : ℤ) =
        t + (3 : ℤ)^t.natAbs * (∑ i, c i * d i) := by
    unfold t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum] at hzero
  apply ternary_window_detects t ht
  refine ⟨-(∑ i, c i * d i), ?_⟩
  linarith

/-- Actual rational cycle return, with a single clearing factor for
the target only. cl is the real cycle-class map in the application. -/
theorem actual_source_of_native_worldtrace_windows
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (alpha : M) (D : ℕ) (hD : 0 < D) (a : ι → ℤ)
    (ha : (D : ℚ) • alpha = decode b a)
    (hwindow : ∀ k : ℕ, ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + (3 : ℤ)^k * d i)) :
    ∃ Z : A, cl Z = alpha := by
  have hmem : decode b a ∈ LinearMap.range cl := by
    apply mem_of_native_worldtrace_windows b (LinearMap.range cl) a
    intro k
    obtain ⟨Z, d, hZ⟩ := hwindow k
    exact ⟨d, Z, hZ⟩
  obtain ⟨Z, hZ⟩ := hmem
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  refine ⟨(D : ℚ)⁻¹ • Z, ?_⟩
  rw [map_smul, hZ, ← ha, smul_smul, inv_mul_cancel₀ hDq, one_smul]

/-- One digit source return can be iterated using actual native subtraction.
No new geometric source is requested at a higher modulus: at every
stage the only source request is the same base-three digit law. -/
theorem actual_windows_of_one_digit_source
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hone : ∀ a : ι → ℤ, ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + 3 * d i)) :
    ∀ (k : ℕ) (a : ι → ℤ), ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + (3 : ℤ)^k * d i) := by
  intro k
  induction k with
  | zero =>
    intro a
    refine ⟨0, fun i => -a i, ?_⟩
    simp [decode]
  | succ k ih =>
    intro a
    obtain ⟨Z, r, hZ⟩ := hone a
    obtain ⟨Y, e, hY⟩ := ih r
    refine ⟨Z - (3 : ℚ) • Y, fun i => -e i, ?_⟩
    rw [map_sub, map_smul, hZ, hY]
    unfold decode
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul, ← sub_smul]
    congr 1
    push_cast
    rw [pow_succ]
    ring

/-- The one-digit requests need only the finite original GST digit
alphabet: vectors with coordinates 0, 1, 2. Every integral address
reduces to one of these without changing any actual source cycle. -/
theorem all_addresses_of_ternary_digit_sources
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hdigit : ∀ a : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < 3) →
      ∃ (Z : A) (d : ι → ℤ), cl Z = decode b (fun i => a i + 3 * d i)) :
    ∀ a : ι → ℤ, ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + 3 * d i) := by
  intro a
  let r : ι → ℤ := fun i => a i % 3
  have hr : ∀ i, 0 ≤ r i ∧ r i < 3 := by
    intro i
    dsimp [r]
    omega
  obtain ⟨Z, d, hZ⟩ := hdigit r hr
  refine ⟨Z, fun i => d i - a i / 3, ?_⟩
  rw [hZ]
  apply congrArg (decode b)
  funext i
  dsimp [r]
  omega

/-- The exact native source theorem reduces to ONE ternary digit
alphabet, at every finite Hodge rank. No height, degree or magnitude
bound on the actual witness cycles is needed. -/
theorem actual_source_of_ternary_digit_sources
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hdigit : ∀ a : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < 3) →
      ∃ (Z : A) (d : ι → ℤ), cl Z = decode b (fun i => a i + 3 * d i)) :
    Function.Surjective cl := by
  intro alpha
  obtain ⟨D, hD, a, ha⟩ :=
    finite_rational_clear_denominators (fun i => b.repr alpha i)
  have halpha : (D : ℚ) • alpha = decode b a := by
    unfold decode
    conv_lhs => rw [← b.sum_repr alpha]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul, ha i]
  apply actual_source_of_native_worldtrace_windows cl b alpha D hD a halpha
  intro k
  exact actual_windows_of_one_digit_source cl b
    (all_addresses_of_ternary_digit_sources cl b hdigit) k a

/-- Native digit packets are additive under integral channel weights.
This uses the original finite world support, not a new geometric model. -/
theorem decode_weighted_packets (b : Module.Basis ι ℚ M)
    (a : ι → ℤ) (d : ι → ι → ℤ) :
    decode b (fun i => ∑ j, a j * d j i) =
      ∑ j, (a j : ℚ) • decode b (d j) := by
  unfold decode
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The exact decode rule for a ternary address and one carry packet. -/
theorem decode_ternary_carry (b : Module.Basis ι ℚ M) (a d : ι → ℤ) :
    decode b (fun i => a i + 3 * d i) =
      decode b a + (3 : ℚ) • decode b d := by
  unfold decode
  push_cast
  simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

/-- ONE actual witness for each directed residual unit digit suffices
for all ternary packets. There are only as many witness requests as
independent channels, not 3^n requests and not a target preimage. -/
theorem actual_source_of_unit_digit_sources
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hunit : ∀ j : ι, ∃ (Z : A) (d : ι → ℤ),
      cl Z = b j + (3 : ℚ) • decode b d) :
    Function.Surjective cl := by
  classical
  choose Z d hZ using hunit
  apply actual_source_of_ternary_digit_sources cl b
  intro a _
  refine ⟨∑ j, (a j : ℚ) • Z j, fun i => ∑ j, a j * d j i, ?_⟩
  rw [decode_ternary_carry, decode_weighted_packets, map_sum]
  calc
    (∑ j, cl ((a j : ℚ) • Z j)) =
        ∑ j, (a j : ℚ) • (b j + (3 : ℚ) • decode b (d j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul, hZ j]
    _ = decode b a + (3 : ℚ) • ∑ j, (a j : ℚ) • decode b (d j) := by
      change _ = (∑ j, (a j : ℚ) • b j) + _
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_comm (a j : ℚ) 3]

/-- Work only on the genuine unresolved residual, after the old
algebraic channels have been removed. Every digit witness is an
actual original-source element; the final correction uses the old
native subspace, not any unknown primitive preimage. -/
theorem actual_source_of_residual_unit_digit_sources
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (W : Submodule ℚ M)
    (hW : W ≤ LinearMap.range cl) (b : Module.Basis ι ℚ (M ⧸ W))
    (hunit : ∀ j : ι, ∃ (Z : A) (d : ι → ℤ),
      W.mkQ (cl Z) = b j + (3 : ℚ) • decode b d) :
    Function.Surjective cl := by
  have hsurj : Function.Surjective (W.mkQ.comp cl) := by
    apply actual_source_of_unit_digit_sources (W.mkQ.comp cl) b
    exact hunit
  intro alpha
  obtain ⟨Z, hZ⟩ := hsurj (W.mkQ alpha)
  change W.mkQ (cl Z) = W.mkQ alpha at hZ
  have hdiff : alpha - cl Z ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (alpha - cl Z) = 0
    rw [map_sub, hZ, sub_self]
  obtain ⟨Y, hY⟩ := hW hdiff
  refine ⟨Y + Z, ?_⟩
  rw [map_add, hY, sub_add_cancel]

#print axioms decode_weighted_packets
#print axioms decode_ternary_carry
#print axioms actual_source_of_unit_digit_sources
#print axioms actual_source_of_residual_unit_digit_sources

#print axioms actual_windows_of_one_digit_source
#print axioms all_addresses_of_ternary_digit_sources
#print axioms actual_source_of_ternary_digit_sources

#print axioms decoded_integral_readout
#print axioms ternary_window_detects
#print axioms mem_of_native_worldtrace_windows
#print axioms actual_source_of_native_worldtrace_windows

/-- One fixed nonzero integral charge places an exact ceiling on the
precision of any traced native congruence with zero charge. -/
theorem finite_trace_precision_bound
    (A e t z : ℤ) (k : ℕ)
    (hA : A ≠ 0) (he : e ≠ 0) (ht : t ≠ 0)
    (hzero : A * e * t + (3 : ℤ)^k * z = 0) :
    k ≤ padicValInt 3 A + padicValInt 3 e + padicValInt 3 t := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : (3 : ℤ)^k ∣ A * e * t := by
    refine ⟨-z, ?_⟩
    linarith
  have hne : A * e * t ≠ 0 := mul_ne_zero (mul_ne_zero hA he) ht
  have hk : k ≤ padicValInt 3 (A * e * t) :=
    ((padicValInt_dvd_iff (p := 3) k (A * e * t)).mp hd).resolve_left hne
  simpa only [padicValInt.mul (mul_ne_zero hA he) ht,
    padicValInt.mul hA he] using hk

/-- An actual trace that satisfies a sufficiently precise congruence
must have nonzero charge. Pullback and trace are given additive maps;
their geometric realization is an independent input. -/
theorem native_trace_detects_of_precision
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (pull : M →+ N) (trace : N →+ M) (charge : M →+ ℤ)
    (A e : ℤ) (k : ℕ) (a : M) (z err : N)
    (hA : A ≠ 0) (he : e ≠ 0) (ht : charge a ≠ 0)
    (htrace : trace (pull a) = e • a)
    (hcong : z = A • pull a + ((3 : ℤ)^k) • err)
    (hprec : padicValInt 3 A + padicValInt 3 e + padicValInt 3 (charge a) < k) :
    charge (trace z) ≠ 0 := by
  intro hkill
  have hzero : A * e * charge a + (3 : ℤ)^k * charge (trace err) = 0 := by
    rw [hcong, map_add, map_zsmul, map_zsmul, htrace, map_add,
      map_zsmul, map_zsmul, map_zsmul] at hkill
    simpa only [zsmul_eq_mul, Int.cast_id, mul_assoc] using hkill
  exact (not_le_of_gt hprec)
    (finite_trace_precision_bound A e (charge a) (charge (trace err)) k hA he ht hzero)

#print axioms finite_trace_precision_bound
#print axioms native_trace_detects_of_precision

end GSTNativeWorldtraceSourceReturn
