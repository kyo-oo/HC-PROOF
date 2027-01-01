/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W14)
GLMS37W14.lean — ONE-SHOT DECODING for superincreasing weights (Boss's task B.14, abstract form).

Self-contained: `import Mathlib` only (Mathlib v4.33.0-rc2), no repository import.
Written in a sandbox WITHOUT a Lean toolchain: this file has never been compiled.
Label: ABSTRACT-LEAN-UNCHECKED. No placeholders, no new axiom.

Abstract content (DOT, research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md §2, last
paragraph): the SAME-SUPPORT symbolic mutation `J(m)` reads
`Q(J(m)) − Q(I) = − Σ_i m_i^(p−c) q([W_i])` for a SUPPLIED bank `W_1,…,W_n` with independent
symbolic powers `m_i`; "cardinal superincreasing integer weights single shot". The abstract law:

* `Superincreasing w`      — every weight exceeds TWICE the sum of all smaller weights (the
                             factor 2 makes decoding work for DIFFERENCES of two patterns).
* `decode_zero_range`      — a signed reading `Σ ε_i w_i = 0` with digits `|ε_i| ≤ 2` has all
                             digits zero (induction from the LARGEST index: the top weight
                             dominates the sum of the rest).
* `decode_zero_fin`        — (a) the same for `Fin n`-indexed weights.
* `decode_injective_fin`   — (b) two patterns `ε, ε' ∈ {−1,0,1}^n` with equal reading coincide.
* `one_shot`               — (c) the reading map is injective on the mutation cube: ONE reading
                             determines WHICH components were mutated.
* `pow_superincreasing`    — (d) the geometric weights `m^(i+1)` are superincreasing for `m ≥ 3`.
-/
import Mathlib

namespace GLMS37W14

/-- Superincreasing weights: each weight exceeds twice the sum of all smaller weights. -/
def Superincreasing (w : ℕ → ℕ) : Prop := ∀ i, 2 * ∑ j ∈ Finset.range i, w j < w i

/-- Core decoding law; induction on `n`, i.e. from the largest index downwards. -/
theorem decode_zero_range (w : ℕ → ℕ) (ε : ℕ → ℤ) (hε : ∀ i, |ε i| ≤ 2) :
    ∀ n, (∀ i, i < n → 2 * ∑ j ∈ Finset.range i, w j < w i) →
      (∑ i ∈ Finset.range n, ε i * w i) = 0 → ∀ i < n, ε i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro hw h i hi
    rw [Finset.sum_range_succ] at h
    change (∑ j ∈ Finset.range n, ε j * w j) + ε n * (w n : ℤ) = 0 at h
    -- the top weight dominates the sum of the rest
    have hbound : |∑ j ∈ Finset.range n, ε j * w j| < (w n : ℤ) := by
      calc |∑ j ∈ Finset.range n, ε j * w j|
          ≤ ∑ j ∈ Finset.range n, |ε j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range n, 2 * (w j : ℤ) := by
          refine' Finset.sum_le_sum fun j _ => _
          calc |ε j * (w j : ℤ)| = |ε j| * |(w j : ℤ)| := abs_mul _ _
            _ ≤ |ε j| * (w j : ℤ) :=
                mul_le_mul_of_nonneg_left (abs_of_nonneg (Nat.cast_nonneg (w j))).le (abs_nonneg _)
            _ ≤ 2 * (w j : ℤ) := mul_le_mul_of_nonneg_right (hε j) (by positivity)
        _ = 2 * ∑ j ∈ Finset.range n, (w j : ℤ) := by rw [Finset.mul_sum]
        _ < (w n : ℤ) := by exact_mod_cast hw n (Nat.lt_succ_self n)
    -- hence the top digit vanishes
    have hzn : ε n = 0 := by
      by_contra hne
      have h1 : ε n * (w n : ℤ) = -(∑ j ∈ Finset.range n, ε j * w j) := by linarith
      have h2 : |ε n| * (w n : ℤ) ≤ |ε n * (w n : ℤ)| :=
        le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)) (abs_mul _ _).symm.le
      rw [h1, abs_neg] at h2
      have h3 : (1 : ℤ) ≤ |ε n| := by have hpos := abs_pos.mpr hne; linarith
      have h4 : (1 : ℤ) * (w n : ℤ) ≤ |ε n| * (w n : ℤ) :=
        mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℤ) ≤ (w n : ℕ))
      rw [one_mul] at h4
      linarith
    rw [hzn] at h
    simp only [zero_mul, add_zero] at h
    -- `i` is the top index itself, or it lies below `n` and the induction hypothesis applies
    by_cases hin : i = n
    · rw [hin]
      exact hzn
    · exact ih (fun k hk => hw k (by omega)) h i (by omega)

/-! ### The `Fin n` form -/

/-- Pull a `Fin n`-indexed family back to a `ℕ`-indexed one (zero off `range n`). -/
def pull {α : Type*} [Zero α] (n : ℕ) (f : Fin n → α) : ℕ → α :=
  fun k => if h : k < n then f ⟨k, h⟩ else 0

/-- Superincreasing weights indexed by `Fin n` (the form stated in the task). -/
def SuperincreasingFin {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, 2 * ∑ j ∈ Finset.univ.filter (· < i), w j < w i

/-- Transport: a sum over the indices below `i` is a sum over `range i.val`. -/
theorem sum_filter_val {n : ℕ} (W : ℕ → ℕ) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (· < i), W j.val) = ∑ k ∈ Finset.range i.val, W k := by
  apply Finset.sum_bij (fun j _ => j.val)
  · intro j hj
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)
  · intro j _ l _ h
    exact Fin.val_injective h
  · intro k hk
    exact ⟨⟨k, Nat.lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩, rfl⟩
  · intro j _
    rfl

theorem sum_fin_eq_sum_range_pull {n : ℕ} (ε : Fin n → ℤ) (w : Fin n → ℕ) :
    (∑ i, ε i * w i) = ∑ k ∈ Finset.range n, pull n ε k * pull n w k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine' Finset.sum_congr rfl fun i _ => _
  show ε i * w i = pull n ε i.val * pull n w i.val
  rw [show pull n ε i.val = ε i from dif_pos i.isLt,
    show pull n w i.val = w i from dif_pos i.isLt]

/-- A `Fin n`-indexed superincreasing family pulls back to a superincreasing family on `range n`. -/
theorem superincreasing_pull {n : ℕ} (w : Fin n → ℕ) (hw : SuperincreasingFin w) {i : ℕ}
    (hi : i < n) : 2 * ∑ k ∈ Finset.range i, pull n w k < pull n w i := by
  have h1 : (∑ k ∈ Finset.range i, pull n w k)
      = ∑ j ∈ Finset.univ.filter (· < (⟨i, hi⟩ : Fin n)), w j := by
    calc (∑ k ∈ Finset.range i, pull n w k)
        = ∑ j ∈ Finset.univ.filter (· < (⟨i, hi⟩ : Fin n)), pull n w j.val :=
          (sum_filter_val (pull n w) ⟨i, hi⟩).symm
      _ = _ := Finset.sum_congr rfl (fun j _ => dif_pos j.isLt)
  rw [h1, show pull n w i = w ⟨i, hi⟩ from dif_pos hi]
  exact hw ⟨i, hi⟩

/-- An `ℕ`-indexed superincreasing family restricts to a `Fin n`-indexed one. -/
theorem superincreasing_fin_of_range {n : ℕ} (W : ℕ → ℕ) (hW : Superincreasing W) :
    SuperincreasingFin (fun i : Fin n => W i.val) := by
  intro i
  rw [sum_filter_val W i]
  exact hW i.val

/-- (a) For `Fin n`: a vanishing signed reading with digits `|ε i| ≤ 2` is the zero pattern. -/
theorem decode_zero_fin {n : ℕ} (w : Fin n → ℕ) (hw : SuperincreasingFin w) (ε : Fin n → ℤ)
    (hε : ∀ i, |ε i| ≤ 2) (h : (∑ i, ε i * w i) = 0) : ∀ i, ε i = 0 := by
  have hb : ∀ k, |pull n ε k| ≤ 2 := by
    intro k
    by_cases hk : k < n
    · simp only [pull, dif_pos hk]
      exact hε _
    · simp only [pull, dif_neg hk, abs_zero]
      norm_num
  have h' : (∑ k ∈ Finset.range n, pull n ε k * pull n w k) = 0 := by
    rw [← sum_fin_eq_sum_range_pull]
    exact h
  intro i
  have hz := decode_zero_range (pull n w) (pull n ε) hb n
    (fun i hi => superincreasing_pull w hw hi) h' i.val
    i.isLt
  rw [show pull n ε i.val = ε i from dif_pos i.isLt] at hz
  exact hz

/-- (b) Two mutation patterns with digits in `{−1,0,1}` and the same reading coincide. -/
theorem decode_injective_fin {n : ℕ} (w : Fin n → ℕ) (hw : SuperincreasingFin w)
    (ε ε' : Fin n → ℤ) (hε : ∀ i, |ε i| ≤ 1) (hε' : ∀ i, |ε' i| ≤ 1)
    (h : (∑ i, ε i * w i) = ∑ i, ε' i * w i) : ε = ε' := by
  have hd : (∑ i, (ε i - ε' i) * w i) = 0 := by
    calc (∑ i, (ε i - ε' i) * w i) = ∑ i, (ε i * w i - ε' i * w i) :=
          Finset.sum_congr rfl (fun i _ => sub_mul _ _ _)
      _ = _ := by rw [Finset.sum_sub_distrib, sub_eq_zero.mpr h]
  have hb : ∀ i, |ε i - ε' i| ≤ 2 := by
    intro i
    calc |ε i - ε' i| = |ε i + -ε' i| := by rw [sub_eq_add_neg]
      _ ≤ |ε i| + |-ε' i| := abs_add_le _ _
      _ = |ε i| + |ε' i| := by rw [abs_neg]
      _ ≤ 2 := by linarith [hε i, hε' i]
  have hz := decode_zero_fin w hw (fun i => ε i - ε' i) hb hd
  funext i
  exact sub_eq_zero.mp (hz i)

/-- (c) ONE SHOT: on the mutation cube `{ε | ∀ i, |ε i| ≤ 1}` the signed reading
`ε ↦ Σ ε_i w_i` is injective. A single reading with superincreasing weights therefore
determines which components were mutated (DOT: "cardinal superincreasing integer weights
single shot"). -/
theorem one_shot {n : ℕ} (w : Fin n → ℕ) (hw : SuperincreasingFin w) :
    Function.Injective (fun ε : {ε : Fin n → ℤ // ∀ i, |ε i| ≤ 1} => ∑ i, ε.1 i * w i) := by
  intro ε ε' h
  apply Subtype.ext
  exact decode_injective_fin w hw ε.1 ε'.1 ε.2 ε'.2 h

/-- (d) The geometric weights `m^(i+1)` are superincreasing as soon as `m ≥ 3`. -/
theorem pow_superincreasing (m : ℕ) (hm : 3 ≤ m) : Superincreasing (fun i : ℕ => m ^ (i + 1)) := by
  intro i
  show 2 * ∑ j ∈ Finset.range i, m ^ (j + 1) < m ^ (i + 1)
  induction i with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, zero_add, Nat.pow_one]
    omega
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.pow_succ m (i + 1)]
    calc 2 * (∑ j ∈ Finset.range i, m ^ (j + 1)) + 2 * m ^ (i + 1)
        < m ^ (i + 1) + 2 * m ^ (i + 1) := add_lt_add_right ih _
      _ = m ^ (i + 1) * 3 := by ring
      _ ≤ m ^ (i + 1) * m := Nat.mul_le_mul_left _ hm

theorem pow_superincreasing_fin (n m : ℕ) (hm : 3 ≤ m) :
    SuperincreasingFin (fun i : Fin n => m ^ (i.val + 1)) :=
  superincreasing_fin_of_range _ (pow_superincreasing m hm)

#print axioms decode_zero_range
#print axioms sum_filter_val
#print axioms sum_fin_eq_sum_range_pull
#print axioms superincreasing_pull
#print axioms superincreasing_fin_of_range
#print axioms decode_zero_fin
#print axioms decode_injective_fin
#print axioms one_shot
#print axioms pow_superincreasing
#print axioms pow_superincreasing_fin

end GLMS37W14
