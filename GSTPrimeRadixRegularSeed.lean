import GSTHodgeNativeWorldtraceOrbit

/-!
# Prime-radix regular seed: the base-free cyclic certificate condition

Wave-7 farm module (lane 7-d; Law 9's committable half). The wave-5
mod-3 regular-seed law (`GSTMod3RegularSeed`) is one fiber of a
prime-parameterized family: for every prime radix `p`, a single
digit-regular seed replaces all mod-p unit-digit witnesses, provided the
strict word's operator transports the integral address lattice and the
address frame of the first `n` orbit elements is invertible modulo `p`.

The arithmetic core is the p-adic twin of the owner's ternary source
return (`GSTNativeWorldtraceSourceReturn`): the p-power window law, the
one-digit iteration, the finite p-digit alphabet reduction, and the
unit-digit surjection - each a direct twin of the CI-green ternary proof
with `3` generalized to `p` (primality enters only through the
Bézout solve of the frame determinant; the return chain needs only
`1 < p`).

Law 9 context (wave-6 discovery lane): the bad radix set of any
integral fold divides its characteristic discriminant - the good
radices are cofinite, and the frozen fold itself is dead at radices 2
and 5 and alive at 3, 7, 11, 13 (the regular-seed density is the
p-fiber of a prime-parameterized family). Radix choice is now part of
the seed search; the mixed-modulus window discipline of Law 2/Law 8
already permits the radix to vary with the modulus.
-/

noncomputable section
open scoped BigOperators
open scoped Classical

open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTNativeWorldtraceSourceReturn
open GSTNativeWorldtraceCurvature
open GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeIntegralSquareLocalization

namespace GSTPrimeRadixRegularSeed

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]

/-! ## The p-adic source-return twin chain (needs only `1 < p`) -/

/-- A fixed nonzero integral charge cannot be divisible by a p-power
modulus strictly larger than its absolute value. -/
theorem p_window_detects (t : ℤ) (ht : t ≠ 0) (p : ℕ) (hp : 1 < p) :
    ¬ ((p : ℤ) ^ t.natAbs ∣ t) := by
  intro h
  have hn : (0 : ℕ) < t.natAbs :=
    Nat.pos_of_ne_zero (fun hz => ht (Int.natAbs_eq_zero.mp hz))
  have hd := Int.natAbs_dvd_natAbs.mpr h
  have hd' : p ^ t.natAbs ∣ t.natAbs := by
    simpa [Int.natAbs_pow] using hd
  have hle := Nat.le_of_dvd hn hd'
  exact (not_lt_of_ge hle) (Nat.lt_pow_self hp)

/-- All native congruent source returns modulo every p-power window
imply exact membership. One witness per window; the sources may change
with the window. -/
theorem mem_of_native_p_windows (p : ℕ) (hp : 1 < p)
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M) (a : ι → ℤ)
    (hwindow : ∀ k : ℕ, ∃ d : ι → ℤ,
      decode b (fun i => a i + (p : ℤ)^k * d i) ∈ U) :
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
      ((∑ i, c i * (a i + (p : ℤ)^t.natAbs * d i) : ℤ) : ℚ) = 0 := by
    rw [decoded_integral_readout b ell D c hc, hkill _ hd, mul_zero]
  have hzero :
      (∑ i, c i * (a i + (p : ℤ)^t.natAbs * d i) : ℤ) = 0 := by
    exact_mod_cast hzeroQ
  have hsum :
      (∑ i, c i * (a i + (p : ℤ)^t.natAbs * d i) : ℤ) =
        t + (p : ℤ)^t.natAbs * (∑ i, c i * d i) := by
    unfold t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum] at hzero
  apply p_window_detects t ht p hp
  refine ⟨-(∑ i, c i * d i), ?_⟩
  linarith

/-- Actual rational cycle return under every p-power window, with a
single clearing factor for the target only. -/
theorem actual_source_of_native_p_windows {A : Type*} [AddCommGroup A] [Module ℚ A]
    (p : ℕ) (hp : 1 < p)
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (alpha : M) (D : ℕ) (hD : 0 < D) (a : ι → ℤ)
    (ha : (D : ℚ) • alpha = decode b a)
    (hwindow : ∀ k : ℕ, ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + (p : ℤ)^k * d i)) :
    ∃ Z : A, cl Z = alpha := by
  have hmem : decode b a ∈ LinearMap.range cl := by
    apply mem_of_native_p_windows p hp b (LinearMap.range cl) a
    intro k
    obtain ⟨Z, d, hZ⟩ := hwindow k
    exact ⟨d, Z, hZ⟩
  obtain ⟨Z, hZ⟩ := hmem
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  refine ⟨(D : ℚ)⁻¹ • Z, ?_⟩
  rw [map_smul, hZ, ← ha, smul_smul, inv_mul_cancel₀ hDq, one_smul]

/-- One p-digit source return can be iterated using actual native
subtraction; no new geometric source is requested at a higher window. -/
theorem actual_windows_of_one_digit_source {A : Type*} [AddCommGroup A] [Module ℚ A]
    (p : ℕ) (hp : 1 < p)
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hone : ∀ a : ι → ℤ, ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + (p : ℤ) * d i)) :
    ∀ (k : ℕ) (a : ι → ℤ), ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + (p : ℤ)^k * d i) := by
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
    refine ⟨Z - (p : ℚ) • Y, fun i => -e i, ?_⟩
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

/-- The one-digit requests need only the finite p-digit alphabet:
vectors with coordinates `0, …, p-1`. -/
theorem all_addresses_of_p_digit_sources {A : Type*} [AddCommGroup A] [Module ℚ A]
    (p : ℕ) (hp : 1 < p)
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hdigit : ∀ a : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < p) →
      ∃ (Z : A) (d : ι → ℤ), cl Z = decode b (fun i => a i + (p : ℤ) * d i)) :
    ∀ a : ι → ℤ, ∃ (Z : A) (d : ι → ℤ),
      cl Z = decode b (fun i => a i + (p : ℤ) * d i) := by
  have h0p : (0 : ℕ) < p := by omega
  have hpz : ((p : ℤ)) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h0p)
  have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast h0p
  intro a
  let r : ι → ℤ := fun i => a i % (p : ℤ)
  have hr : ∀ i, 0 ≤ r i ∧ r i < p := by
    intro i
    dsimp [r]
    exact ⟨Int.emod_nonneg _ hpz, by
      have := Int.emod_lt_of_pos (a i) hppos
      exact_mod_cast this⟩
  obtain ⟨Z, d, hZ⟩ := hdigit r hr
  refine ⟨Z, fun i => d i - a i / (p : ℤ), ?_⟩
  rw [hZ]
  apply congrArg (decode b)
  funext i
  dsimp [r]
  have h1 := Int.emod_add_ediv_mul (a i) ((p : ℤ))
  linarith

/-- The exact native source theorem reduces to ONE p-digit alphabet,
at every finite Hodge rank. -/
theorem actual_source_of_p_digit_sources {A : Type*} [AddCommGroup A] [Module ℚ A]
    (p : ℕ) (hp : 1 < p)
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hdigit : ∀ a : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < p) →
      ∃ (Z : A) (d : ι → ℤ), cl Z = decode b (fun i => a i + (p : ℤ) * d i)) :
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
  apply actual_source_of_native_p_windows p hp cl b alpha D hD a halpha
  intro k
  exact actual_windows_of_one_digit_source p hp cl b
    (all_addresses_of_p_digit_sources p hp cl b hdigit) k a

/-- Native digit packets are additive under integral channel weights. -/
theorem decode_weighted_packets (b : Module.Basis ι ℚ M)
    (a : ι → ℤ) (d : ι → ι → ℤ) :
    decode b (fun i => ∑ j, a j * d j i) =
      ∑ j, (a j : ℚ) • decode b (d j) := by
  unfold decode
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The exact decode rule for a p-adic address and one carry packet. -/
theorem decode_p_carry (p : ℕ) (b : Module.Basis ι ℚ M) (a d : ι → ℤ) :
    decode b (fun i => a i + (p : ℤ) * d i) =
      decode b a + (p : ℚ) • decode b d := by
  unfold decode
  push_cast
  simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

/-- ONE actual witness for each directed residual unit digit suffices
for all p-adic packets. -/
theorem actual_source_of_p_unit_digit_sources {A : Type*} [AddCommGroup A] [Module ℚ A]
    (p : ℕ) (hp : 1 < p)
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (hunit : ∀ j : ι, ∃ (Z : A) (d : ι → ℤ),
      cl Z = b j + (p : ℚ) • decode b d) :
    Function.Surjective cl := by
  classical
  choose Z d hZ using hunit
  apply actual_source_of_p_digit_sources p hp cl b
  intro a _
  refine ⟨∑ j, (a j : ℚ) • Z j, fun i => ∑ j, a j * d j i, ?_⟩
  rw [decode_p_carry p, decode_weighted_packets, map_sum]
  calc
    (∑ j, cl ((a j : ℚ) • Z j)) =
        ∑ j, (a j : ℚ) • (b j + (p : ℚ) • decode b (d j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul, hZ j]
    _ = decode b a + (p : ℚ) • ∑ j, (a j : ℚ) • decode b (d j) := by
      change _ = (∑ j, (a j : ℚ) • b j) + _
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_comm (a j : ℚ) (p : ℚ)]

/-! ## The prime landing (p-adic twin of the green mod-3 landing) -/

theorem cyclic_of_native_worldtrace_p_unit_orbit
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {r : ℕ}
    (p : ℕ) (hp : 1 < p)
    (C : RealizedCorrespondenceKrylovCertificate V H r)
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H r))
    (hunit : ∀ j : ι, ∃ y ∈ Submodule.span ℚ (Set.range C.hodgeOrbit),
      ∃ d : ι → ℤ, y = b j + (p : ℚ) • decode b d) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have hs : Function.Surjective U.subtype := by
    apply actual_source_of_p_unit_digit_sources p hp U.subtype b
    intro j
    obtain ⟨y, hy, d, hd⟩ := hunit j
    exact ⟨⟨y, hy⟩, d, hd⟩
  apply top_unique
  intro x hx
  obtain ⟨u, hu⟩ := hs x
  change (u : ClassicalHodgeFiber V H r) = x at hu
  exact hu ▸ u.property

/-! ## The mod-p frame solve (primality enters here) -/

theorem one_le_abs_of_ne_zero (z : ℤ) (hz : z ≠ 0) : (1 : ℤ) ≤ |z| := by
  rcases lt_or_ge z 0 with h | h
  · rw [abs_of_neg h]
    omega
  · rw [abs_of_nonneg h]
    omega

/-- An integer frame with invertible-mod-p determinant reaches every
unit vector modulo p by an integral combination. -/
theorem exists_modp_unit_solve {n : ℕ} (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℤ)
    (hdet : F.det % (p : ℤ) ≠ 0) (j : Fin n) :
    ∃ c d : Fin n → ℤ,
      ∀ i, (∑ k, F i k * c k) = (if i = j then 1 else 0) + (p : ℤ) * d i := by
  classical
  have hp : (1 : ℕ) < p := (Fact.out (p := Nat.Prime p)).one_lt
  have h0p : (0 : ℕ) < p := by omega
  have hpz : ((p : ℤ)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt h0p)
  have hppos : (0 : ℤ) < (p : ℤ) := by
    exact_mod_cast h0p
  have hrpos : 0 < F.det % (p : ℤ) := by
    have h1 : (0 : ℤ) ≤ F.det % (p : ℤ) := Int.emod_nonneg _ hpz
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exact absurd h.symm hdet
  have hrlt : F.det % (p : ℤ) < (p : ℤ) :=
    Int.emod_lt_of_pos _ hppos
  have hg1 : (Int.gcd (F.det % (p : ℤ)) (p : ℤ) : ℤ) ∣ (F.det % (p : ℤ)) :=
    Int.gcd_dvd_left _ _
  have hg2 : (Int.gcd (F.det % (p : ℤ)) (p : ℤ) : ℤ) ∣ (p : ℤ) :=
    Int.gcd_dvd_right _ _
  have hgne : Int.gcd (F.det % (p : ℤ)) (p : ℤ) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := hg1
    rw [h, Int.natCast_zero, zero_mul] at hk
    exact hdet hk
  have hgp : Int.gcd (F.det % (p : ℤ)) (p : ℤ) ∣ p := by
    have h := Int.natAbs_dvd_natAbs.mpr hg2
    rwa [Int.natAbs_natCast, Int.natAbs_natCast] at h
  have hgpp : Int.gcd (F.det % (p : ℤ)) (p : ℤ) = 1 ∨
      Int.gcd (F.det % (p : ℤ)) (p : ℤ) = p := by
    have hprime := Nat.prime_def_lt'.mp (Fact.out (p := Nat.Prime p))
    by_cases h1 : Int.gcd (F.det % (p : ℤ)) (p : ℤ) = 1
    · exact Or.inl h1
    · have h3 : (2 : ℕ) ≤ Int.gcd (F.det % (p : ℤ)) (p : ℤ) := by
        rcases Nat.eq_zero_or_pos (Int.gcd (F.det % (p:ℤ)) (p:ℤ)) with h0 | h0
        · exact absurd h0 hgne
        · omega
      have h4 : ¬ (Int.gcd (F.det % (p : ℤ)) (p : ℤ) < p) :=
        fun hlt => hprime.2 _ h3 hlt hgp
      have h5 : Int.gcd (F.det % (p : ℤ)) (p : ℤ) ≤ p :=
        Nat.le_of_dvd h0p hgp
      exact Or.inr (by omega)
  have hgcd1 : Int.gcd (F.det % (p : ℤ)) (p : ℤ) = 1 := by
    rcases hgpp with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨k, hk⟩ := hg1
      rw [h1] at hk
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hk
        exact hrpos.ne hk.symm
      have habs : |F.det % (p : ℤ)| = (p : ℤ) * |k| := by
        rw [hk, abs_mul, abs_of_pos hppos]
      have hcon : (p : ℤ) ≤ |F.det % (p : ℤ)| := by
        calc (p : ℤ) = (p : ℤ) * 1 := (mul_one _).symm
          _ ≤ (p : ℤ) * |k| := mul_le_mul_of_nonneg_right (one_le_abs_of_ne_zero k hk0) hppos.le
          _ = |F.det % (p : ℤ)| := habs.symm
      rw [abs_of_pos hrpos] at hcon
      omega
  have hbez : ((Int.gcd (F.det % (p : ℤ)) (p : ℤ) : ℕ) : ℤ)
      = (F.det % (p : ℤ)) * Int.gcdA (F.det % (p : ℤ)) (p : ℤ)
        + (p : ℤ) * Int.gcdB (F.det % (p : ℤ)) (p : ℤ) :=
    Int.gcd_eq_gcd_ab _ _
  rw [hgcd1] at hbez
  have hbez' : (1 : ℤ) = (F.det % (p : ℤ)) * Int.gcdA (F.det % (p : ℤ)) (p : ℤ)
      + (p : ℤ) * Int.gcdB (F.det % (p : ℤ)) (p : ℤ) := by
    exact_mod_cast hbez
  have hu1 : ∃ t s : ℤ, t * F.det = 1 + (p : ℤ) * s := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (p : ℤ) * k₀ + F.det % (p : ℤ) = F.det :=
      ⟨F.det / (p : ℤ), by
        have h := Int.emod_add_ediv_mul F.det ((p : ℤ))
        linarith⟩
    refine ⟨Int.gcdA (F.det % (p : ℤ)) (p : ℤ),
      Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * k₀
        - Int.gcdB (F.det % (p : ℤ)) (p : ℤ), ?_⟩
    have h1 : Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * (F.det % (p : ℤ))
        = 1 - (p : ℤ) * Int.gcdB (F.det % (p : ℤ)) (p : ℤ) := by linarith [hbez']
    calc Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * F.det
        = Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * ((p : ℤ) * k₀ + F.det % (p : ℤ)) := by
          rw [← hk₀]
      _ = Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * (p : ℤ) * k₀
          + Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * (F.det % (p : ℤ)) := by ring
      _ = Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * (p : ℤ) * k₀
          + (1 - (p : ℤ) * Int.gcdB (F.det % (p : ℤ)) (p : ℤ)) := by rw [h1]
      _ = 1 + (p : ℤ) * (Int.gcdA (F.det % (p : ℤ)) (p : ℤ) * k₀
          - Int.gcdB (F.det % (p : ℤ)) (p : ℤ)) := by ring
  obtain ⟨t, s, hts⟩ := hu1
  have hadj : ∀ (i k : Fin n), (∑ x, F i x * F.adjugate x k)
      = (if i = k then F.det else 0) := by
    intro i k
    have h1 : (F * F.adjugate) i k = (if i = k then F.det else 0) := by
      rw [Matrix.mul_adjugate]
      simp [Matrix.one_apply]
    simpa [Matrix.mul_apply] using h1
  refine ⟨fun k => t * F.adjugate k j, fun i => s * (if i = j then 1 else 0), ?_⟩
  intro i
  have hsum : (∑ k, F i k * (t * F.adjugate k j))
      = t * F.det * (if i = j then 1 else 0) := by
    have hstep : ∀ k : Fin n, F i k * (t * F.adjugate k j)
        = t * (F i k * F.adjugate k j) := by
      intro k; ring
    rw [Finset.sum_congr rfl (fun k _ => hstep k), ← Finset.mul_sum, hadj i j]
    split_ifs <;> ring
  rw [hsum, hts]
  by_cases h : i = j
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

/-! ## The rational-linear extension of the address decode map -/

/-- The rational-linear extension of the integral address decode map. -/
def decodeQ (b : Module.Basis ι ℚ M) (v : ι → ℚ) : M := ∑ i, v i • b i

theorem decode_eq_decodeQ (b : Module.Basis ι ℚ M) (a : ι → ℤ) :
    decode b a = decodeQ b (fun i => (a i : ℚ)) := by
  rfl

theorem cast_int_sum (g : ι → ℤ) :
    ((∑ k, g k : ℤ) : ℚ) = ∑ k, (g k : ℚ) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Int.cast_add, ih]

theorem decodeQ_indicator [DecidableEq ι] (b : Module.Basis ι ℚ M) (j : ι) :
    decodeQ b (fun i => if i = j then 1 else 0) = b j := by
  classical
  unfold decodeQ
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      (if i = j then (1 : ℚ) else 0) • b i = if i = j then b i else 0 := by
    intro i _
    by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp

theorem decode_indicator [DecidableEq ι] (b : Module.Basis ι ℚ M) (j : ι) :
    decode b (fun i => if i = j then 1 else 0) = b j := by
  classical
  unfold decode
  dsimp only
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      (Int.cast (if i = j then (1 : ℤ) else 0) : ℚ) • b i = if i = j then b i else 0 := by
    intro i _
    by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp

theorem decode_p_smul (p : ℕ) (b : Module.Basis ι ℚ M) (d : ι → ℤ) :
    decode b (fun i => (p : ℤ) * d i) = (p : ℚ) • decode b d := by
  unfold decode
  push_cast
  simp only [smul_smul, Finset.smul_sum]

/-- Solving the address frame with integral coefficients produces, inside
the rational span of the columns, a vector with any prescribed unit-digit
residual. -/
theorem decodeQ_frame_sum {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (F : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    decodeQ b (fun i => ∑ k, (F i k : ℚ) * (c k : ℚ))
      = ∑ k, (c k : ℚ) • decodeQ b (fun i => (F i k : ℚ)) := by
  classical
  unfold decodeQ
  have hL : ∀ i : Fin n, (∑ k, (F i k : ℚ) * (c k : ℚ)) • b i
      = ∑ k, ((F i k : ℚ) * (c k : ℚ)) • b i := by
    intro i
    rw [← Finset.sum_smul]
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_comm]

/-! ## The main law -/

/-- One digit-regular seed at a prime radix. If the word's operator
transports the integral address lattice (`PreservesCarry`), the first
`n` orbit elements have integral addresses whose frame `F` is
invertible modulo `p`, then the certificate is Krylov-cyclic: the whole
mod-p unit-digit witness request is discharged by a single residue
condition on the seed's orbit frame. The mod-3 law is the `p = 3`
fiber; the bad radix set divides the frame discriminant. -/
theorem cyclic_of_modp_regular_frame
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {r : ℕ}
    (p : ℕ) [Fact (Nat.Prime p)]
    (C : RealizedCorrespondenceKrylovCertificate V H r)
    {n : ℕ} (b : Module.Basis (Fin n) ℚ (ClassicalHodgeFiber V H r))
    (hT : PreservesCarry b C.hodgeOperator)
    (F : Matrix (Fin n) (Fin n) ℤ)
    (hF : ∀ k : Fin n, C.hodgeOrbit k.val = decode b (fun i => F i k))
    (hreg : F.det % (p : ℤ) ≠ 0) :
    C.IsKrylovCyclic := by
  have hp : (1 : ℕ) < p := (Fact.out (p := Nat.Prime p)).one_lt
  apply cyclic_of_native_worldtrace_p_unit_orbit p hp C b
  intro j
  obtain ⟨c, d, hcd⟩ := exists_modp_unit_solve p F hreg j
  refine ⟨decodeQ b (fun i => ∑ k, (F i k : ℚ) * (c k : ℚ)), ?_, d, ?_⟩
  · rw [decodeQ_frame_sum b F c]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← decode_eq_decodeQ b, ← hF k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.val, rfl⟩)
  · have h1 : decodeQ b (fun i => ∑ k, (F i k : ℚ) * (c k : ℚ))
        = decodeQ b (fun i => ((∑ k, F i k * c k : ℤ) : ℚ)) := by
      refine congrArg (decodeQ b) ?_
      funext i
      rw [cast_int_sum]
      push_cast
      try exact Finset.sum_congr rfl fun k _ => by ring
    have hv : (fun i => (∑ k, F i k * c k : ℤ))
        = fun i => (if i = j then 1 else 0) + (p : ℤ) * d i :=
      funext fun i => hcd i
    rw [h1, ← decode_eq_decodeQ b, hv,
      decode_add b (fun i => if i = j then 1 else 0) (fun i => (p : ℤ) * d i),
      decode_indicator b j, decode_p_smul p b d]

#print axioms p_window_detects
#print axioms mem_of_native_p_windows
#print axioms actual_source_of_native_p_windows
#print axioms actual_windows_of_one_digit_source
#print axioms all_addresses_of_p_digit_sources
#print axioms actual_source_of_p_digit_sources
#print axioms decode_p_carry
#print axioms actual_source_of_p_unit_digit_sources
#print axioms cyclic_of_native_worldtrace_p_unit_orbit
#print axioms exists_modp_unit_solve
#print axioms cyclic_of_modp_regular_frame

end GSTPrimeRadixRegularSeed
