import GSTNativeWorldtraceSourceReturn

/-!
# Mixed-modulus worldtrace window return

Wave-5 farm discovery (lane B8, Law 2). The radix-3 windows of the
owner's ternary source return are not structural: a native class whose
address is matched modulo EVERY integer modulus m > 1 by some genuine
witness class is already exactly in the native image. The separator
argument runs at the single window m = |t| + 1, where t is the fixed
integral charge of the atomic separator.

The witnesses may change with the modulus; no archimedean convergence,
uniform degree, or bounded cycle denominators are required. As with the
ternary kernel, this file proves the arithmetic return, not the
universal geometric supply of such witnesses.
-/

noncomputable section
open scoped BigOperators

namespace GSTAdelicWindowReturn

open GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeIntegralSquareLocalization
open GSTNativeWorldtraceSourceReturn

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]

/-- A fixed nonzero integral charge cannot be divisible by a modulus
strictly larger than its absolute value. -/
theorem mixed_window_detects (t m : ℤ) (ht : t ≠ 0) (hm : t.natAbs < m.natAbs) :
    ¬ (m ∣ t) := by
  intro h
  have hn : (0 : ℕ) < t.natAbs :=
    Nat.pos_of_ne_zero (fun hz => ht (Int.natAbs_eq_zero.mp hz))
  have hd := Int.natAbs_dvd_natAbs.mpr h
  have hle := Nat.le_of_dvd hn hd
  omega

/-- All native congruent source returns modulo every integer modulus
imply exact membership. One witness per modulus; mixed mechanisms for
different moduli are allowed. -/
theorem mem_of_mixed_worldtrace_windows
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M) (a : ι → ℤ)
    (hwindow : ∀ m : ℤ, 1 < m → ∃ d : ι → ℤ,
      decode b (fun i => a i + m * d i) ∈ U) :
    decode b a ∈ U := by
  classical
  by_contra hnot
  obtain ⟨ell, hkill, hdet⟩ :=
    exists_linearFunctional_separating_submodule U (decode b a) hnot
  obtain ⟨D, hD, c, hc⟩ :=
    finite_rational_clear_denominators (fun i => ell (b i))
  set t : ℤ := ∑ i, c i * a i with htdef
  set m : ℤ := t.natAbs + 1 with hm
  have htc : (t : ℚ) = (D : ℚ) * ell (decode b a) :=
    decoded_integral_readout b ell D c hc a
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have ht : t ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at htc
    exact (mul_ne_zero hDq hdet) htc.symm
  have hpos : (1 : ℤ) < m := by
    have hn : (0 : ℕ) < t.natAbs :=
      Nat.pos_of_ne_zero (fun hz => ht (Int.natAbs_eq_zero.mp hz))
    omega
  obtain ⟨d, hd⟩ := hwindow m hpos
  have hzeroQ :
      ((∑ i, c i * (a i + m * d i) : ℤ) : ℚ) = 0 := by
    rw [decoded_integral_readout b ell D c hc, hkill _ hd, mul_zero]
  have hzero :
      (∑ i, c i * (a i + m * d i) : ℤ) = 0 := by
    exact_mod_cast hzeroQ
  have hsum :
      (∑ i, c i * (a i + m * d i) : ℤ) =
        t + m * (∑ i, c i * d i) := by
    rw [htdef]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum] at hzero
  have hmabs : t.natAbs < m.natAbs := by
    have hnn : (0 : ℤ) ≤ m := by omega
    rw [Int.natAbs_of_nonneg hnn]
    omega
  apply mixed_window_detects t m ht hmabs
  refine ⟨-(∑ i, c i * d i), ?_⟩
  linarith

/-- Actual rational cycle return under every mixed modulus, with a
single clearing factor for the target only. `cl` is the real
cycle-class map in the application. -/
theorem actual_source_of_mixed_windows
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (alpha : M) (D : ℕ) (hD : 0 < D) (a : ι → ℤ)
    (ha : (D : ℚ) • alpha = decode b a)
    (hwindow : ∀ m : ℤ, 1 < m → ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + m * d i)) :
    ∃ Z : A, cl Z = alpha := by
  have hmem : decode b a ∈ LinearMap.range cl := by
    apply mem_of_mixed_worldtrace_windows b (LinearMap.range cl) a
    intro m hm
    obtain ⟨Z, d, hZ⟩ := hwindow m hm
    exact ⟨d, Z, hZ⟩
  obtain ⟨Z, hZ⟩ := hmem
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  refine ⟨(D : ℚ)⁻¹ • Z, ?_⟩
  rw [map_smul, hZ, ← ha, smul_smul, inv_mul_cancel₀ hDq, one_smul]

#print axioms mem_of_mixed_worldtrace_windows
#print axioms actual_source_of_mixed_windows

end GSTAdelicWindowReturn
