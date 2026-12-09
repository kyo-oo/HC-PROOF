import GSTNativeWorldtraceSourceReturn

/-!
# Mixed-modulus worldtrace window return

Wave-5 farm discovery (lane B8, Law 2). The radix-3 windows of the
owner's ternary source return are not structural: a native class whose
address is matched modulo EVERY natural modulus q > 1 by some genuine
witness class is already exactly in the native image. The separator
argument runs at the single window q = |t| + 1, where t is the fixed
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

/-- A fixed nonzero integral charge cannot be divisible by a natural
modulus strictly larger than its absolute value. -/
theorem mixed_window_detects (t : ℤ) (ht : t ≠ 0) (q : ℕ) (hq : t.natAbs < q) :
    ¬ ((q : ℤ) ∣ t) := by
  intro h
  have hn : (0 : ℕ) < t.natAbs :=
    Nat.pos_of_ne_zero (fun hz => ht (Int.natAbs_eq_zero.mp hz))
  have hd : q ∣ t.natAbs := by
    have h2 := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_natCast] at h2
  have hle := Nat.le_of_dvd hn hd
  omega

/-- All native congruent source returns modulo every natural modulus
imply exact membership. One witness per modulus; mixed mechanisms for
different moduli are allowed. -/
theorem mem_of_mixed_worldtrace_windows
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M) (a : ι → ℤ)
    (hwindow : ∀ q : ℕ, 1 < q → ∃ d : ι → ℤ,
      decode b (fun i => a i + (q : ℤ) * d i) ∈ U) :
    decode b a ∈ U := by
  classical
  by_contra hnot
  obtain ⟨ell, hkill, hdet⟩ :=
    exists_linearFunctional_separating_submodule U (decode b a) hnot
  obtain ⟨D, hD, c, hc⟩ :=
    finite_rational_clear_denominators (fun i => ell (b i))
  have htc : ((∑ i, c i * a i : ℤ) : ℚ) = (D : ℚ) * ell (decode b a) :=
    decoded_integral_readout b ell D c hc a
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have ht : (∑ i, c i * a i : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at htc
    exact (mul_ne_zero hDq hdet) htc.symm
  have hn : (0 : ℕ) < (∑ i, c i * a i : ℤ).natAbs :=
    Nat.pos_of_ne_zero (fun hz => ht (Int.natAbs_eq_zero.mp hz))
  obtain ⟨d, hd⟩ := hwindow ((∑ i, c i * a i : ℤ).natAbs + 1) (by omega)
  have hzeroQ :
      ((∑ i, c i * (a i + (((∑ i, c i * a i : ℤ).natAbs + 1 : ℕ) : ℤ) * d i) : ℤ) : ℚ) = 0 := by
    rw [decoded_integral_readout b ell D c hc, hkill _ hd, mul_zero]
  have hzero :
      (∑ i, c i * (a i + (((∑ i, c i * a i : ℤ).natAbs + 1 : ℕ) : ℤ) * d i) : ℤ) = 0 := by
    exact_mod_cast hzeroQ
  have hsum :
      (∑ i, c i * (a i + (((∑ i, c i * a i : ℤ).natAbs + 1 : ℕ) : ℤ) * d i) : ℤ) =
        (∑ i, c i * a i : ℤ) +
          (((∑ i, c i * a i : ℤ).natAbs + 1 : ℕ) : ℤ) * (∑ i, c i * d i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum] at hzero
  apply mixed_window_detects _ ht ((∑ i, c i * a i : ℤ).natAbs + 1) (by omega)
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
    (hwindow : ∀ q : ℕ, 1 < q → ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + (q : ℤ) * d i)) :
    ∃ Z : A, cl Z = alpha := by
  have hmem : decode b a ∈ LinearMap.range cl := by
    apply mem_of_mixed_worldtrace_windows b (LinearMap.range cl) a
    intro q hq
    obtain ⟨Z, d, hZ⟩ := hwindow q hq
    exact ⟨d, Z, hZ⟩
  obtain ⟨Z, hZ⟩ := hmem
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  refine ⟨(D : ℚ)⁻¹ • Z, ?_⟩
  rw [map_smul, hZ, ← ha, smul_smul, inv_mul_cancel₀ hDq, one_smul]

#print axioms mem_of_mixed_worldtrace_windows
#print axioms actual_source_of_mixed_windows

end GSTAdelicWindowReturn
