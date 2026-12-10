import GSTAdelicWindowReturn

/-!
# The ℓ¹-widened adelic window return (Law 8)

Wave-7 farm module (lane 7-b). The mixed-modulus window return of
`GSTAdelicWindowReturn` demands witnesses exactly on the windows
`decode (a + q·d) ∈ U`. This module proves the ℓ¹-widened law: a native
class whose address is matched modulo every natural modulus q > 1 by
some witness class within ℓ¹-distance `1/q` of the window is already
exactly in the native image.

The tolerance schedule is sharp: a constant tolerance is vacuous (the
wave-6 two-method receipt `frontA_l1_demo` exhibits a class off the
native image whose every window has a constant-ℓ¹ witness), and the
vanishing schedule `1/q` is exactly right.

The separator fires at the window `q := t.natAbs + |c j| + 1`, where
`t` is the fixed integral charge of the atomic separator and `j` is
the argmax of `|ℓ (b j)|`: the Hölder chain of the ℓ¹ tolerance
(`GSTHilbertToleranceL1`) bounds the transported charge by
`|c j| / q < 1` while the divisibility law `mixed_window_detects`
forbids the integer charge from vanishing. No archimedean convergence,
uniform degree, or bounded denominators are required; this is an
arithmetic return law, not a geometric supply law.
-/

noncomputable section
open scoped BigOperators

namespace GSTL1AdelicWindow

open GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeIntegralSquareLocalization
open GSTNativeWorldtraceSourceReturn
open GSTAdelicWindowReturn

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]

theorem one_le_abs_of_ne_zero (z : ℤ) (hz : z ≠ 0) : (1 : ℤ) ≤ |z| := by
  rcases lt_or_ge z 0 with h | h
  · rw [abs_of_neg h]
    omega
  · rw [abs_of_nonneg h]
    omega

/-- One ℓ¹-approximate window witness per natural modulus implies exact
membership. The witnesses may miss every window by any vanishing
ℓ¹-amount; the moduli may vary the witnesses; mixed mechanisms for
different moduli are allowed. -/
theorem mem_of_approximate_mixed_windows
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M) (a : ι → ℤ)
    (hwindow : ∀ q : ℕ, 1 < q → ∃ d : ι → ℤ, ∃ v ∈ U,
      ∑ i, |b.repr (v - decode b (fun i => a i + (q : ℤ) * d i)) i| < (1:ℚ)/(q:ℚ)) :
    decode b a ∈ U := by
  classical
  by_contra hnot
  obtain ⟨ell, hkill, hdet⟩ :=
    exists_linearFunctional_separating_submodule U (decode b a) hnot
  obtain ⟨D, hD, c, hc⟩ :=
    finite_rational_clear_denominators (fun i => ell (b i))
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have htc : ((∑ i, c i * a i : ℤ) : ℚ) = (D : ℚ) * ell (decode b a) :=
    decoded_integral_readout b ell D c hc a
  have ht : (∑ i, c i * a i : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at htc
    exact (mul_ne_zero hDq hdet) htc.symm
  have hn : (0 : ℕ) < (∑ i, c i * a i : ℤ).natAbs :=
    Nat.pos_of_ne_zero (fun hz => ht (Int.natAbs_eq_zero.mp hz))
  have hne' : ∃ i, ell (b i) ≠ 0 := by
    by_contra! hh
    apply hdet
    rw [← b.sum_repr (decode b a), map_sum]
    simp [hh]
  obtain ⟨i0, hi0⟩ := hne'
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : ι => |ell (b j)|) ⟨i0, Finset.mem_univ i0⟩
  have hj : 0 < |ell (b j)| :=
    (abs_pos.mpr hi0).trans_le (hmax i0 (Finset.mem_univ _))
  set q := (∑ i, c i * a i : ℤ).natAbs + (c j).natAbs + 1 with hqdef
  have hq1 : 1 < q := by omega
  have hq2 : (∑ i, c i * a i : ℤ).natAbs < q := by omega
  have hq3 : (c j).natAbs < q := by omega
  have hqpos : (0:ℚ) < (q:ℚ) := by
    have : (0:ℕ) < q := by omega
    exact_mod_cast this
  obtain ⟨d, v, hv, hclose⟩ := hwindow q hq1
  have hzeroL : ell v = 0 := hkill v hv
  have hread : ((∑ i, c i * (a i + (q:ℤ) * d i) : ℤ) : ℚ)
      = (D : ℚ) * ell (decode b (fun i => a i + (q : ℤ) * d i)) :=
    decoded_integral_readout b ell D c hc _
  have hsum : (∑ i, c i * (a i + (q : ℤ) * d i) : ℤ) =
      (∑ i, c i * a i : ℤ) + (q : ℤ) * (∑ i, c i * d i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hDz : (D : ℚ) * ell (v - decode b (fun i => a i + (q : ℤ) * d i))
      = -((∑ i, c i * (a i + (q : ℤ) * d i) : ℤ) : ℚ) := by
    rw [map_sub, mul_sub, hzeroL, mul_zero, zero_sub, ← hread]
  have habsD : |((∑ i, c i * (a i + (q : ℤ) * d i) : ℤ) : ℚ)|
      = (D : ℚ) * |ell (v - decode b (fun i => a i + (q : ℤ) * d i))| := by
    rw [← abs_of_pos hDpos, ← abs_mul, hDz, abs_neg]
  have hsumz : ell (v - decode b (fun i => a i + (q : ℤ) * d i))
      = ∑ k, b.repr (v - decode b (fun i => a i + (q : ℤ) * d i)) k * ell (b k) := by
    have he := congrArg ell
      (b.sum_repr (v - decode b (fun i => a i + (q : ℤ) * d i)))
    rw [map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    exact he.symm
  have hterm (k : ι) :
      |b.repr (v - decode b (fun i => a i + (q : ℤ) * d i)) k * ell (b k)|
        ≤ |b.repr (v - decode b (fun i => a i + (q : ℤ) * d i)) k| * |ell (b j)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ _)) (abs_nonneg _)
  have hle : ∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k * ell (b k)|
      ≤ ∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k| * |ell (b j)| :=
    Finset.sum_le_sum (fun k _ => hterm k)
  have hfac : ∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k| * |ell (b j)|
      = (∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k|) * |ell (b j)| := by
    rw [Finset.sum_mul]
  have habsH := Finset.abs_sum_le_sum_abs
    (fun k => b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k * ell (b k)) Finset.univ
  rw [← hsumz] at habsH
  have hchain : |ell (v - decode b (fun i => a i + (q : ℤ) * d i))|
      ≤ (∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k|) * |ell (b j)| :=
    habsH.trans (hle.trans (le_of_eq hfac))
  have hlt : (∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k|)
      * |ell (b j)|
      < |ell (b j)| * ((1:ℚ)/(q:ℚ)) := by
    have h1 := mul_lt_mul_of_pos_right hclose hj
    exact h1.trans_eq (mul_comm _ _)
  have hccj : (D : ℚ) * |ell (b j)| = |((c j : ℤ) : ℚ)| := by
    rw [← abs_of_pos hDpos, ← abs_mul, hc j]
  have hcjlt : |((c j : ℤ) : ℚ)| < (q:ℚ) := by
    have h1 : (c j : ℤ) < (q:ℤ) := by omega
    have h2 : -((q:ℤ)) < (c j : ℤ) := by omega
    rw [abs_lt]
    constructor
    · exact_mod_cast h2
    · exact_mod_cast h1
  have hfinal : |((∑ i, c i * (a i + (q : ℤ) * d i) : ℤ) : ℚ)| < (1:ℚ) := by
    have s1 : (D : ℚ) * |ell (v - decode b (fun i => a i + (q:ℤ) * d i))|
        ≤ (D : ℚ) * ((∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k|)
          * |ell (b j)|) :=
      mul_le_mul_of_nonneg_left hchain hDpos.le
    have s2 : (D : ℚ) * ((∑ k, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) k|)
          * |ell (b j)|)
        < (D : ℚ) * (|ell (b j)| * ((1:ℚ)/(q:ℚ))) :=
      mul_lt_mul_of_pos_left hlt hDpos
    have s3 : (D : ℚ) * (|ell (b j)| * ((1:ℚ)/(q:ℚ)))
        = |((c j : ℤ) : ℚ)| * ((1:ℚ)/(q:ℚ)) := by
      rw [← mul_assoc, hccj]
    have s4 : |((c j : ℤ) : ℚ)| * ((1:ℚ)/(q:ℚ)) < (1:ℚ) := by
      rw [mul_one_div]
      exact (div_lt_one hqpos).mpr hcjlt
    rw [habsD]
    linarith [s1, s2, s3, s4]
  have hint : (∑ i, c i * (a i + (q : ℤ) * d i) : ℤ) ≠ 0 := by
    intro hz
    rw [hsum] at hz
    apply mixed_window_detects _ ht q hq2
    refine ⟨-(∑ i, c i * d i), ?_⟩
    have h8 : (∑ i, c i * a i : ℤ) = -((q:ℤ) * (∑ i, c i * d i)) := by linarith
    rw [h8]
    ring
  have h9 : (1:ℚ) ≤ |((∑ i, c i * (a i + (q : ℤ) * d i) : ℤ) : ℚ)| := by
    have h10 : (1:ℤ) ≤ |(∑ i, c i * (a i + (q : ℤ) * d i : ℤ) : ℤ)| :=
      one_le_abs_of_ne_zero _ hint
    have h11 : (1:ℚ) ≤
        ((|(∑ i, c i * (a i + (q : ℤ) * d i : ℤ) : ℤ)| : ℤ) : ℚ) := by
      exact_mod_cast h10
    rwa [Int.cast_abs] at h11
  linarith [hfinal, h9]

/-- Actual rational cycle return under every mixed modulus with an
ℓ¹-approximate window witness per modulus, with a single clearing
factor for the target only. `cl` is the real cycle-class map in the
application. -/
theorem actual_source_of_approximate_mixed_windows
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (alpha : M) (D : ℕ) (hD : 0 < D) (a : ι → ℤ)
    (ha : (D : ℚ) • alpha = decode b a)
    (hwindow : ∀ q : ℕ, 1 < q → ∃ (Z : A) (d : ι → ℤ),
      ∑ i, |b.repr (cl Z - decode b (fun i => a i + (q:ℤ) * d i)) i| < (1:ℚ)/(q:ℚ)) :
    ∃ Z : A, cl Z = alpha := by
  have hmem : decode b a ∈ LinearMap.range cl := by
    apply mem_of_approximate_mixed_windows b (LinearMap.range cl) a
    intro q hq
    obtain ⟨Z, d, hZ⟩ := hwindow q hq
    exact ⟨d, cl Z, ⟨Z, rfl⟩, hZ⟩
  obtain ⟨Z, hZ⟩ := hmem
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  refine ⟨(D : ℚ)⁻¹ • Z, ?_⟩
  rw [map_smul, hZ, ← ha, smul_smul, inv_mul_cancel₀ hDq, one_smul]

#print axioms mem_of_approximate_mixed_windows
#print axioms actual_source_of_approximate_mixed_windows

end GSTL1AdelicWindow
