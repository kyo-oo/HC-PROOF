import Mathlib

/-!
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W13)

# The excess coefficient law `2 ^ p - 2 = ∑_{1 ≤ j < p} C (p, j)`

Abstract ARITHMETIC content of DOT's "single product phase"
(`research/proof-assembly/gst-auto-runs/2027-01-01-0923-ist.md:38-41`; repeated at
`2027-01-01-0953-ist.md:50` and `2027-01-01-1023-ist.md:27`):  `Q (J₁ J₂) = −(2^p − 2) q ([Z])`.

Two banks of `p` rows cut through a SUPPLIED prime `Z`.  In `(E₁ + E₂)^p` the pure terms
`a = 0`, `a = p` push to multiples of `H^p` (blind) and each mixed term `1 ≤ a ≤ p - 1`
pushes to `±[Z]`; the reading of the product is the reading of `[Z]` times the binomial
excess `∑_{a=1}^{p-1} C (p, a) = 2^p - 2`.  This file proves the coefficient law over ℕ and ℤ,
its positivity for `p ≥ 2`, and the reading law for a detector `q : F →ₗ[ℚ] ℚ`.

Nothing here is geometry: which `Z` exists on a given `X`, whether it is q-visible, and the
derivative-rank / incidence conditions of `0953-ist.md` §5 are NOT formalised.
-/

/-- Binomial theorem at `1 + 1`: `∑_{j ≤ p} C (p, j) = 2 ^ p`, by induction and Pascal's rule. -/
theorem binomial_sum_two_pow (p : ℕ) : ∑ j ∈ Finset.range (p + 1), p.choose j = 2 ^ p := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    have hA : (∑ i ∈ Finset.range p, p.choose i) + 1 = 2 ^ p := by
      have h : (∑ i ∈ Finset.range p, p.choose i) + p.choose p = 2 ^ p :=
        (Finset.sum_range_succ p.choose p).symm.trans ih
      rw [Nat.choose_self] at h
      exact h
    have hB : (∑ i ∈ Finset.range p, p.choose (i + 1)) + 1 = 2 ^ p := by
      have h : (∑ i ∈ Finset.range p, p.choose (i + 1)) + p.choose 0 = 2 ^ p :=
        (Finset.sum_range_succ' p.choose p).symm.trans ih
      rw [Nat.choose_zero_right] at h
      exact h
    have hP : ∑ i ∈ Finset.range p, (p + 1).choose (i + 1)
        = ∑ i ∈ Finset.range p, (p.choose i + p.choose (i + 1)) :=
      Finset.sum_congr rfl (fun i _ => Nat.choose_succ_succ p i)
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hP, Finset.sum_add_distrib,
      Nat.choose_zero_right, Nat.choose_self, Nat.pow_succ]
    omega

/-- `range (p + 1) = {0} ∪ {p} ∪ {1, …, p - 1}` when `1 ≤ p` (pure set algebra). -/
theorem range_eq_insert_Ico {p : ℕ} (hp : 1 ≤ p) :
    Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
  ext j
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
  omega

/-- **The excess coefficient law (ℕ).**  `2 ^ p` is the two pure terms plus the excess. -/
theorem two_pow_sub_two {p : ℕ} (hp : 1 ≤ p) :
    2 ^ p = 2 + ∑ j ∈ Finset.Ico 1 p, p.choose j := by
  have h0 : 0 ∉ insert p (Finset.Ico 1 p) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have h1 : p ∉ Finset.Ico 1 p := by
    simp only [Finset.mem_Ico]
    omega
  have h : 2 ^ p = p.choose 0 + (p.choose p + ∑ j ∈ Finset.Ico 1 p, p.choose j) := by
    calc 2 ^ p = ∑ j ∈ Finset.range (p + 1), p.choose j := (binomial_sum_two_pow p).symm
      _ = ∑ j ∈ insert 0 (insert p (Finset.Ico 1 p)), p.choose j := by
          rw [range_eq_insert_Ico hp]
      _ = p.choose 0 + ∑ j ∈ insert p (Finset.Ico 1 p), p.choose j :=
          Finset.sum_insert h0
      _ = p.choose 0 + (p.choose p + ∑ j ∈ Finset.Ico 1 p, p.choose j) := by
          rw [Finset.sum_insert h1]
  rw [Nat.choose_zero_right, Nat.choose_self] at h
  omega

/-- The same law with the natural subtraction written out. -/
theorem excess_sum {p : ℕ} (hp : 1 ≤ p) : 2 ^ p - 2 = ∑ j ∈ Finset.Ico 1 p, p.choose j := by
  have h := two_pow_sub_two hp
  omega

/-- **The excess coefficient law (ℤ).** -/
theorem excess_coeff {p : ℕ} (hp : 1 ≤ p) :
    (2 : ℤ) ^ p - 2 = ∑ j ∈ Finset.Ico 1 p, (p.choose j : ℤ) := by
  have h2 : 2 ≤ 2 ^ p := by
    have h := two_pow_sub_two hp
    omega
  calc (2 : ℤ) ^ p - 2 = ((2 : ℕ) : ℤ) ^ p - ((2 : ℕ) : ℤ) := rfl
    _ = ((2 ^ p : ℕ) : ℤ) - ((2 : ℕ) : ℤ) := by rw [Nat.cast_pow 2 p]
    _ = ((2 ^ p - 2 : ℕ) : ℤ) := (Nat.cast_sub h2).symm
    _ = ((∑ j ∈ Finset.Ico 1 p, p.choose j : ℕ) : ℤ) :=
        congrArg (Nat.cast : ℕ → ℤ) (excess_sum hp)
    _ = ∑ j ∈ Finset.Ico 1 p, (p.choose j : ℤ) := by rw [Nat.cast_sum]

/-- **Positivity.**  The excess contains the term `j = 1`, which is `p`; so `2^p - 2 ≥ p ≥ 2`. -/
theorem excess_coeff_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 2 ^ p - 2 := by
  have hmem : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr (by omega)
  have hle : p.choose 1 ≤ ∑ j ∈ Finset.Ico 1 p, p.choose j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (p.choose j)) hmem
  rw [Nat.choose_one_right] at hle
  have h := excess_sum (show 1 ≤ p by omega)
  omega

/-- **The reading law.**  A detector reads the `n`-fold of a class as `n` times its reading. -/
theorem reading_of_excess {F : Type*} [AddCommGroup F] [Module ℚ F]
    (q : F →ₗ[ℚ] ℚ) (v : F) (p : ℕ) :
    q ((2 ^ p - 2 : ℕ) • v) = ((2 ^ p - 2 : ℕ) : ℚ) * q v := by
  simp only [map_nsmul, nsmul_eq_mul]

/-- The excess reading of a visible class is visible: the reading is multiplied by `2^p - 2 > 0`. -/
theorem reading_of_excess_ne_zero {F : Type*} [AddCommGroup F] [Module ℚ F]
    (q : F →ₗ[ℚ] ℚ) (v : F) {p : ℕ} (hp : 2 ≤ p) (hv : q v ≠ 0) :
    q ((2 ^ p - 2 : ℕ) • v) ≠ 0 := by
  have hpos : 0 < 2 ^ p - 2 := excess_coeff_pos hp
  rw [reading_of_excess q v p]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hv

/-- **Visibility is exactly preserved** (for `p ≥ 2`): no class becomes visible through the
excess, and none is lost. -/
theorem reading_visibility_iff {F : Type*} [AddCommGroup F] [Module ℚ F]
    (q : F →ₗ[ℚ] ℚ) (v : F) {p : ℕ} (hp : 2 ≤ p) :
    q ((2 ^ p - 2 : ℕ) • v) ≠ 0 ↔ q v ≠ 0 := by
  constructor
  · intro h hv
    exact h (by rw [reading_of_excess q v p, hv, mul_zero])
  · intro hv
    exact reading_of_excess_ne_zero q v hp hv

/-- DOT's sign: the product phase reads `-(2^p - 2)` times the reading of `[Z]`; visibility is
preserved because the coefficient is nonzero (only the sign, not the magnitude, is in play). -/
theorem reading_of_neg_excess_ne_zero {F : Type*} [AddCommGroup F] [Module ℚ F]
    (q : F →ₗ[ℚ] ℚ) (v : F) {p : ℕ} (hp : 2 ≤ p) (hv : q v ≠ 0) :
    q ((-((2 ^ p - 2 : ℕ) : ℤ)) • v) ≠ 0 := by
  have hpos : 0 < 2 ^ p - 2 := excess_coeff_pos hp
  have hneg : (((-((2 ^ p - 2 : ℕ) : ℤ)) : ℚ)) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact neg_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))
  rw [map_zsmul, zsmul_eq_mul]
  refine' mul_ne_zero ?_ ?_
  · first | exact hv | exact hneg
  · first | exact hv | exact hneg

#print axioms binomial_sum_two_pow
#print axioms range_eq_insert_Ico
#print axioms two_pow_sub_two
#print axioms excess_sum
#print axioms excess_coeff
#print axioms excess_coeff_pos
#print axioms reading_of_excess
#print axioms reading_of_excess_ne_zero
#print axioms reading_visibility_iff
#print axioms reading_of_neg_excess_ne_zero
