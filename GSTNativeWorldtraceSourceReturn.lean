import GSTClassicalHodgeAtomicAnnihilator
import GSTClassicalHodgeIntegralSquareLocalization
import Mathlib.Tactic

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

#print axioms decoded_integral_readout
#print axioms ternary_window_detects
#print axioms mem_of_native_worldtrace_windows
#print axioms actual_source_of_native_worldtrace_windows

end GSTNativeWorldtraceSourceReturn
