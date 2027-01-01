/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W11)
B.11 — expected codimension and nonempty support: the arithmetic core.

Abstract content of two DOT statements (Mathlib only, no repo imports):
  research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md §4
  "Coefficient-space necessary codimension for correlated target-bearing bank":
    reducible coefficient codim >= p * binom(e+p-1, p-1), e = floor((d-1)/2).
  research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md §7
  "Correction to 0923 generic obstruction": for r = p+1 pairs with e_i <= d/2,
    each binomial ratio >= (d+p)/(d/2+p) >= 7/4,
    product >= (7/4)^p > p+1 for p >= 2, d >= 6p.

ONLY the arithmetic is proved here:
  (a) ratio_ge_seven_quarters   (d+p)/(floor(d/2)+p) >= 7/4   when 6p <= d, p >= 1
  (b) four_pow_mul_lt_seven_pow 4^p (p+1) < 7^p              when p >= 2
      seven_quarters_pow_gt     (7/4)^p > p+1               when p >= 2
  (c) binom_ratio_mono          e <= e'  =>  (d+p)/(e'+p) <= (d+p)/(e+p)
      binom_ratio_ge_seven_quarters
  (d) two_le_binom              2 <= binom(e+p-1, p-1)      when e >= 1, p >= 2
      support_codim_gt_p        p   <  p * binom(e+p-1, p-1)
The geometric incidence count (marked incidence, fibre dimension, Hilbert-series
coefficient comparison) is NOT formalised. Nothing here is a statement about the
existence of a target-bearing bank on a given X; it is a necessary condition on
coefficient families only.

NOT COMPILED: no Lean toolchain exists in the sandbox (campaign law).
-/
import Mathlib

open scoped BigOperators

namespace GLMS37W11

/-! ### (a) The ratio (d+p)/(d/2+p) is at least 7/4 when 6p <= d -/

/-- `d / 2` is Euclidean division. Using the floor makes the denominator smaller,
hence this is the stronger form of `(d+p)/(d/2+p) >= 7/4`. -/
theorem ratio_ge_seven_quarters (d p : ℕ) (hd : 6 * p ≤ d) (hp : 1 ≤ p) :
    (7 : ℚ) / 4 ≤ ((d + p : ℕ) : ℚ) / (((d / 2 + p : ℕ)) : ℚ) := by
  have he : 3 * p ≤ d / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2 (by omega)
  have hde : d / 2 * 2 ≤ d := Nat.div_mul_le_self d 2
  have hpos : (0 : ℚ) < ((d / 2 + p : ℕ) : ℚ) := Nat.cast_lt.mpr (by omega : 0 < d / 2 + p)
  refine' (div_le_div_iff₀ ?_ ?_).2 ?_
  · norm_num
  · exact hpos
  · have hN : 7 * (d / 2 + p) ≤ (d + p) * 4 := by omega
    have hQ : ((7 * (d / 2 + p) : ℕ) : ℚ) ≤ (((d + p) * 4 : ℕ) : ℚ) :=
      Nat.cast_le.mpr hN
    push_cast at hQ ⊢
    linarith

/-! ### (b) (7/4)^p > p+1 for p >= 2 -/

/-- Induction step in ℕ: `4^p * n < 7^p` gives `4^(p+1) * (n+1) < 7^(p+1)` when `2 <= n`. -/
theorem four_pow_mul_lt_seven_pow_step (p n : ℕ) (hn : 2 ≤ n) (h : 4 ^ p * n < 7 ^ p) :
    4 ^ (p + 1) * (n + 1) < 7 ^ (p + 1) := by
  have h1 : 4 * (n + 1) ≤ 7 * n := by omega
  have h2 : 4 ^ p * (4 * (n + 1)) ≤ 4 ^ p * (7 * n) := Nat.mul_le_mul_left _ h1
  have h3 : 7 * (4 ^ p * n) < 7 * 7 ^ p := Nat.mul_lt_mul_of_pos_left h (by omega)
  calc
    4 ^ (p + 1) * (n + 1) = 4 ^ p * (4 * (n + 1)) := by ring
    _ ≤ 4 ^ p * (7 * n) := h2
    _ = 7 * (4 ^ p * n) := by ring
    _ < 7 * 7 ^ p := h3
    _ = 7 ^ (p + 1) := by ring

/-- Integer form of `(7/4)^p > p+1`, by induction from the base `p = 2` (`16*3 < 49`). -/
theorem four_pow_mul_lt_seven_pow (p : ℕ) (hp : 2 ≤ p) : 4 ^ p * (p + 1) < 7 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ q hq ih => exact four_pow_mul_lt_seven_pow_step q (q + 1) (by omega) ih

/-- `(7/4)^p > p+1` for `p >= 2`. -/
theorem seven_quarters_pow_gt (p : ℕ) (hp : 2 ≤ p) :
    ((p + 1 : ℕ) : ℚ) < ((7 : ℚ) / 4) ^ p := by
  rw [div_pow]
  refine' (lt_div_iff₀ ?_).2 ?_
  · positivity
  · have hQ : ((4 ^ p * (p + 1) : ℕ) : ℚ) < ((7 ^ p : ℕ) : ℚ) :=
      Nat.cast_lt.mpr (four_pow_mul_lt_seven_pow p hp)
    push_cast at hQ ⊢
    linarith

/-- Product form: `p` ratios each at least `7/4` have product at least `(7/4)^p`. -/
theorem seven_quarters_pow_le_prod (f : ℕ → ℚ) :
    ∀ p : ℕ, (∀ i, i < p → (7 : ℚ) / 4 ≤ f i) →
      ((7 : ℚ) / 4) ^ p ≤ ∏ i ∈ Finset.range p, f i := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    intro h
    have hnn : (0 : ℚ) ≤ ∏ i ∈ Finset.range p, f i :=
      Finset.prod_nonneg
        (fun i hi => le_trans (by positivity : (0 : ℚ) ≤ 7 / 4)
          (h i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    rw [Finset.prod_range_succ, pow_succ]
    exact ((mul_le_mul_of_nonneg_right (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
        (by positivity : (0 : ℚ) ≤ 7 / 4)).trans
      (mul_le_mul_of_nonneg_left (h p (Nat.lt_succ_self p)) hnn))

/-- The product of `p` ratios each at least `7/4` exceeds `p+1` (DOT: "product > p+1"). -/
theorem prod_gt_of_ratio (f : ℕ → ℚ) (p : ℕ) (hp : 2 ≤ p) (h : ∀ i, i < p → (7 : ℚ) / 4 ≤ f i) :
    ((p + 1 : ℕ) : ℚ) < ∏ i ∈ Finset.range p, f i :=
  (seven_quarters_pow_gt p hp).trans_le (seven_quarters_pow_le_prod f p h)

/-! ### (c) Monotonicity in e: a smaller e gives a larger ratio -/

/-- For fixed `d`, `p > 0`, `e ↦ (d+p)/(e+p)` is antitone. -/
theorem binom_ratio_mono (d p e e' : ℕ) (h : e ≤ e') (hp : 0 < p) :
    ((d + p : ℕ) : ℚ) / ((e' + p : ℕ) : ℚ) ≤ ((d + p : ℕ) : ℚ) / ((e + p : ℕ) : ℚ) := by
  refine' (div_le_div_iff₀ ?_ ?_).2 ?_
  · exact Nat.cast_lt.mpr (by omega : 0 < e' + p)
  · exact Nat.cast_lt.mpr (by omega : 0 < e + p)
  · have hN : (((d + p) * (e + p) : ℕ) : ℚ) ≤ (((d + p) * (e' + p) : ℕ) : ℚ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left (d + p) (Nat.add_le_add_right h p))
    push_cast at hN ⊢
    exact hN

/-- Every ratio `(d+p)/(e+p)` with `2e <= d` (i.e. `e <= d/2`) is at least `7/4`. -/
theorem binom_ratio_ge_seven_quarters (d p e : ℕ) (hd : 6 * p ≤ d) (hp : 1 ≤ p)
    (he : 2 * e ≤ d) : (7 : ℚ) / 4 ≤ ((d + p : ℕ) : ℚ) / ((e + p : ℕ) : ℚ) :=
  (ratio_ge_seven_quarters d p hd hp).trans
    (binom_ratio_mono d p e (d / 2) ((Nat.le_div_iff_mul_le (by omega : 0 < 2)).2 (by omega))
      (by omega))

/-! ### (d) binom(e+p-1, p-1) >= 2, hence the necessary codimension exceeds p -/

/-- `binom(e+p-1, p-1) >= 2` for `e >= 1`, `p >= 2`. (At `p = 1` it is `binom(e,0) = 1`.) -/
theorem two_le_binom (e p : ℕ) (he : 1 ≤ e) (hp : 2 ≤ p) : 2 ≤ (e + p - 1).choose (p - 1) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hN : 1 + f + (2 + q) - 1 = f + q + 1 + 1 := by omega
  have hK : 2 + q - 1 = q + 1 := by omega
  rw [hN, hK, Nat.choose_succ_succ]
  have h1 := Nat.choose_pos (show q ≤ f + q + 1 by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ f + q + 1 by omega)
  exact Nat.add_le_add h1 h2

/-- The necessary codimension `p * binom(e+p-1, p-1)` exceeds `p` when `e >= 1`, `p >= 2`. -/
theorem support_codim_gt_p (e p : ℕ) (he : 1 ≤ e) (hp : 2 ≤ p) :
    p < p * (e + p - 1).choose (p - 1) := by
  have h := two_le_binom e p he hp
  calc
    p = p * 1 := (Nat.mul_one p).symm
    _ < p * 2 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ ≤ p * (e + p - 1).choose (p - 1) := Nat.mul_le_mul_left _ h

/-- `e = floor((d-1)/2) >= 1` as soon as `d >= 3`. -/
theorem e_floor_ge_one (d : ℕ) (hd : 3 ≤ d) : 1 ≤ (d - 1) / 2 :=
  (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2 (by omega)

end GLMS37W11

#print axioms GLMS37W11.ratio_ge_seven_quarters
#print axioms GLMS37W11.four_pow_mul_lt_seven_pow_step
#print axioms GLMS37W11.four_pow_mul_lt_seven_pow
#print axioms GLMS37W11.seven_quarters_pow_gt
#print axioms GLMS37W11.seven_quarters_pow_le_prod
#print axioms GLMS37W11.prod_gt_of_ratio
#print axioms GLMS37W11.binom_ratio_mono
#print axioms GLMS37W11.binom_ratio_ge_seven_quarters
#print axioms GLMS37W11.two_le_binom
#print axioms GLMS37W11.support_codim_gt_p
#print axioms GLMS37W11.e_floor_ge_one
