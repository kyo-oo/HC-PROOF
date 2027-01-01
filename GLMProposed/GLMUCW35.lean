/-
GLM-PROPOSED (Lean, unchecked) — universal-GST campaign, item E.35: "Formalize the strongest new
bank lemma" (GLM worker 35, 2027-01-01).

Mathlib-only (`import Mathlib`, pinned Mathlib v4.33.0-rc2), no repository import, written in a
sandbox WITHOUT a Lean toolchain (never compiled).  No placeholders, no added assumptions, no
trusted evaluation, no heartbeat overrides.  Namespace `GLMUC35`, names disjoint from GLMS37W14/16/35.

Visibility bookkeeping of the exceptional push as pure arithmetic on abstract reads (W06 §3 L1-L2,
W14 §3/§5, W16 §3/§4); NOT geometry.  `v i = q (cl [W_i])`, `base = q (cl Z_I)`, `d = p - c ≥ 1`,
`m i` = symbolic exponent at atom `i`; the pushed cycle reads `base - ∑ i, v i * (m i) ^ d`.
 (1) `pushRead`;  (2) `decode`, `visible_iff`;  (3) `pushRead_ne_zero_of_dominant`,
 `pushRead_ne_zero_of_step`, `pushRead_ne_zero_superincreasing_last`;  (4) `single_pattern_killed`,
 `all_steps_eq_one_iff`, `schedule_failure_set`, `schedule_detects(_set)`;  (5) `dichotomy`.
NOT proved (geometry, OPEN): that a pushed cycle has this read; the law `m ^ d`; a visible atom.
-/
import Mathlib

open scoped BigOperators

namespace GLMUC35

variable {N : ℕ}
/-- (1) Abstract detector read of the pushed cycle (W06 §c, W16 §a, W14 §3). -/
def pushRead (base : ℚ) (v : Fin N → ℚ) (d : ℕ) (m : Fin N → ℕ) : ℚ :=
  base - ∑ i, v i * (m i : ℚ) ^ d
/-- The all-ones pattern (`1 ∈ Λ` in W14 §6). -/
def one : Fin N → ℕ := fun _ => 1
/-- The one-coordinate step at `i`: weight `2` at `i`, `1` elsewhere (DOT's `2_i`, `N+1` phases). -/
def two (i : Fin N) : Fin N → ℕ := Function.update one i 2
theorem one_apply (j : Fin N) : one j = 1 := rfl

/-! ### (2) Decoding: the one-coordinate step and the `N+1` phases (W14 §c C1, W06 L1) -/
/-- Forward form of `Finset.sum_erase_add`: split off the `i`-th term of a sum. -/
theorem sum_split (f : Fin N → ℚ) (i : Fin N) :
    ∑ j, f j = (∑ j ∈ Finset.univ.erase i, f j) + f i :=
  (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)).symm
/-- A one-coordinate update touches the `i`-th term of the read-sum only (W14 §3). -/
theorem sum_update (v : Fin N → ℚ) (d : ℕ) (m : Fin N → ℕ) (i : Fin N) (k : ℕ) :
    ∑ j, v j * ((Function.update m i k j : ℕ) : ℚ) ^ d
      = v i * ((k : ℕ) : ℚ) ^ d + ∑ j ∈ Finset.univ.erase i, v j * ((m j : ℕ) : ℚ) ^ d := by
  have hrest : ∑ j ∈ Finset.univ.erase i, v j * ((Function.update m i k j : ℕ) : ℚ) ^ d
      = ∑ j ∈ Finset.univ.erase i, v j * ((m j : ℕ) : ℚ) ^ d :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [sum_split, Function.update_self, hrest]
/-- (2) A one-coordinate step moves the read by `-v i * (k ^ d - (m i) ^ d)` and nothing else. -/
theorem pushRead_sub_update (base : ℚ) (v : Fin N → ℚ) (d : ℕ) (m : Fin N → ℕ) (i : Fin N) (k : ℕ) :
    pushRead base v d (Function.update m i k) - pushRead base v d m
      = -(v i * (((k : ℕ) : ℚ) ^ d - ((m i : ℕ) : ℚ) ^ d)) := by
  simp only [pushRead, sum_update, sum_split]
  ring
theorem pushRead_one (base : ℚ) (v : Fin N → ℚ) (d : ℕ) :
    pushRead base v d one = base - ∑ i, v i := by
  simp only [pushRead, one_apply, Nat.cast_one, one_pow, mul_one]
/-- `2 ^ d - 1 ≠ 0` for `d ≥ 1` (H2 of W14 §5). -/
theorem two_pow_sub_one_ne_zero {d : ℕ} (hd : 0 < d) : (2 : ℚ) ^ d - 1 ≠ 0 := by
  have h1 : (1 : ℚ) < (2 : ℚ) ^ d := one_lt_pow₀ (by norm_num) hd.ne'
  intro h0
  linarith
/-- The step `two i` moves the read by `-v i (2 ^ d - 1)`; the baseline cancels. -/
theorem pushRead_two_sub_one (base : ℚ) (v : Fin N → ℚ) (d : ℕ) (i : Fin N) :
    pushRead base v d (two i) - pushRead base v d one = -(v i * ((2 : ℚ) ^ d - 1)) := by
  show pushRead base v d (Function.update one i 2) - pushRead base v d one = _
  rw [pushRead_sub_update base v d one i 2, one_apply]
  simp
/-- (2) DECODING (W06 L1, W14 §c C1): `v i` is recovered from the two reads `two i`, `one`. -/
theorem decode {d : ℕ} (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ) (i : Fin N) :
    -(pushRead base v d (two i) - pushRead base v d one) / ((2 : ℚ) ^ d - 1) = v i := by
  rw [pushRead_two_sub_one, neg_neg, div_eq_iff (two_pow_sub_one_ne_zero hd)]
/-- (2) Corollary: some atom is visible iff some one-coordinate step moves the read. -/
theorem visible_iff {d : ℕ} (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ) :
    (∃ i, v i ≠ 0) ↔ ∃ i, pushRead base v d (two i) ≠ pushRead base v d one := by
  constructor
  · rintro ⟨i, hv⟩
    exact ⟨i, fun heq => hv (by rw [← decode hd base v i, heq, sub_self, neg_zero, zero_div])⟩
  · rintro ⟨i, hne⟩
    refine ⟨i, fun hv => hne ?_⟩
    have h := pushRead_two_sub_one base v d i
    rw [hv, zero_mul, neg_zero, sub_eq_zero] at h
    exact h

/-! ### (3) Dominance: the triangle inequality (W06 L2, corrected by W14 §5) -/
/-- (3) Abstract dominance: if `|v i₀| (m i₀) ^ d` exceeds `|base|` plus the absolute terms of all
other indices, the read is nonzero. -/
theorem pushRead_ne_zero_of_dominant (base : ℚ) (v : Fin N → ℚ) (d : ℕ) (m : Fin N → ℕ) (i₀ : Fin N)
    (h : |base| + ∑ j ∈ Finset.univ.erase i₀, |v j| * ((m j : ℕ) : ℚ) ^ d
        < |v i₀| * ((m i₀ : ℕ) : ℚ) ^ d) :
    pushRead base v d m ≠ 0 := by
  intro h0
  simp only [pushRead] at h0
  rw [sum_split (fun j => v j * ((m j : ℕ) : ℚ) ^ d) i₀] at h0
  have hkey : v i₀ * ((m i₀ : ℕ) : ℚ) ^ d
      = base - ∑ j ∈ Finset.univ.erase i₀, v j * ((m j : ℕ) : ℚ) ^ d := by linarith
  have habs : |∑ j ∈ Finset.univ.erase i₀, v j * ((m j : ℕ) : ℚ) ^ d|
      ≤ ∑ j ∈ Finset.univ.erase i₀, |v j| * ((m j : ℕ) : ℚ) ^ d := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (m j)) d)]
  have htri : |base - ∑ j ∈ Finset.univ.erase i₀, v j * ((m j : ℕ) : ℚ) ^ d|
      ≤ |base| + |∑ j ∈ Finset.univ.erase i₀, v j * ((m j : ℕ) : ℚ) ^ d| :=
    simpa only [abs_neg, sub_eq_add_neg] using
      abs_add_le base (-(∑ j ∈ Finset.univ.erase i₀, v j * ((m j : ℕ) : ℚ) ^ d))
  have hi₀ : |v i₀ * ((m i₀ : ℕ) : ℚ) ^ d| = |v i₀| * ((m i₀ : ℕ) : ℚ) ^ d := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (m i₀)) d)]
  rw [hkey, hi₀] at htri
  linarith
/-- (3) GENERAL `i₀`: a single-coordinate step of size `M` at ANY index makes the read nonzero as
soon as `M ^ d |v i₀| > |base| + ∑_j |v j|`.  (The INCREASING pattern `M ^ (i+1)` fails for `i₀`
below the last index: `N = 2, d = 1, v = (1, -1/2), base = 0, i₀ = 0, M = 2` obeys the hypothesis
and reads `0`; for that pattern see the last-index lemma.) -/
theorem pushRead_ne_zero_of_step (base : ℚ) (v : Fin N → ℚ) (d : ℕ) (i₀ : Fin N) (M : ℕ)
    (h : |base| + ∑ j, |v j| < ((M : ℕ) : ℚ) ^ d * |v i₀|) :
    pushRead base v d (Function.update one i₀ M) ≠ 0 := by
  apply pushRead_ne_zero_of_dominant base v d _ i₀
  have hle : ∑ j ∈ Finset.univ.erase i₀, |v j| ≤ ∑ j, |v j| := by
    rw [sum_split (fun j => |v j|) i₀]
    linarith [abs_nonneg (v i₀)]
  have hsum : ∑ j ∈ Finset.univ.erase i₀, |v j| * ((Function.update one i₀ M j : ℕ) : ℚ) ^ d
      = ∑ j ∈ Finset.univ.erase i₀, |v j| := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, one_apply, Nat.cast_one, one_pow, mul_one]
  rw [hsum, Function.update_self, mul_comm ((M : ℕ) : ℚ) ^ d |v i₀|]
  linarith
/-- (3) SUPERINCREASING PATTERN (W06 L2, W14 C2) at the LAST index: `m i = M ^ (i+1)` is read
nonzero as soon as `M ≥ 1` and `M ^ d |v (last n)| > |base| + ∑_j |v j|`. -/
theorem pushRead_ne_zero_superincreasing_last {n : ℕ} (base : ℚ) (v : Fin (n + 1) → ℚ) (d : ℕ)
    (M : ℕ) (hM : 1 ≤ M)
    (h : |base| + ∑ j, |v j| < ((M : ℕ) : ℚ) ^ d * |v (Fin.last n)|) :
    pushRead base v d (fun i => M ^ ((i : ℕ) + 1)) ≠ 0 := by
  have hM1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hT1 : (1 : ℚ) ≤ ((M : ℕ) : ℚ) ^ d := one_le_pow₀ hM1
  have hTn1 : (1 : ℚ) ≤ (((M : ℕ) : ℚ) ^ d) ^ n := one_le_pow₀ hT1
  have hTn0 : (0 : ℚ) < (((M : ℕ) : ℚ) ^ d) ^ n := lt_of_lt_of_le zero_lt_one hTn1
  have hcast : ∀ j : Fin (n + 1),
      ((M ^ ((j : ℕ) + 1) : ℕ) : ℚ) ^ d = (((M : ℕ) : ℚ) ^ d) ^ ((j : ℕ) + 1) := by
    intro j
    rw [Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm ((j : ℕ) + 1) d]
  apply pushRead_ne_zero_of_dominant base v d (fun i => M ^ ((i : ℕ) + 1)) (Fin.last n)
  simp only [hcast, Fin.val_last]
  have hle1 : ∑ j ∈ Finset.univ.erase (Fin.last n), |v j| * (((M : ℕ) : ℚ) ^ d) ^ ((j : ℕ) + 1)
      ≤ (((M : ℕ) : ℚ) ^ d) ^ n * ∑ j ∈ Finset.univ.erase (Fin.last n), |v j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : (j : ℕ) < n + 1 := j.isLt
    have hjne : (j : ℕ) ≠ n := fun e =>
      (Finset.mem_erase.mp hj).1 (Fin.val_injective (by rw [Fin.val_last]; exact e))
    rw [mul_comm (|v j|) (((M : ℕ) : ℚ) ^ d) ^ ((j : ℕ) + 1)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT1 (by omega)) (abs_nonneg (v j))
  have hle2 : ∑ j ∈ Finset.univ.erase (Fin.last n), |v j| ≤ ∑ j, |v j| := by
    rw [sum_split (fun j => |v j|) (Fin.last n)]
    linarith [abs_nonneg (v (Fin.last n))]
  have hleS : (((M : ℕ) : ℚ) ^ d) ^ n * ∑ j ∈ Finset.univ.erase (Fin.last n), |v j|
      ≤ (((M : ℕ) : ℚ) ^ d) ^ n * ∑ j, |v j| :=
    mul_le_mul_of_nonneg_left hle2 hTn0.le
  have hbase : |base| ≤ (((M : ℕ) : ℚ) ^ d) ^ n * |base| := by
    rw [← mul_one (|base|)]
    exact mul_le_mul_of_nonneg_right hTn1 (abs_nonneg base)
  have hlast : (((M : ℕ) : ℚ) ^ d) ^ n * (((M : ℕ) : ℚ) ^ d * |v (Fin.last n)|)
      = |v (Fin.last n)| * (((M : ℕ) : ℚ) ^ d) ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hmul := mul_lt_mul_of_pos_left h hTn0
  rw [add_mul, hlast] at hmul
  linarith

/-! ### (4) A single fixed pattern never suffices; the fixed schedule of `N+1` patterns does -/
/-- A one-index read: `c` placed at `i` alone reads `c * w i`. -/
theorem sum_single (w : Fin N → ℚ) (i : Fin N) (c : ℚ) :
    ∑ j, (if j = i then c else 0) * w j = c * w i := by
  refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_ ?_).trans ?_
  · intro j _ hj
    rw [if_neg hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h
  · rw [if_pos rfl]
/-- (4) The explicit two-index killer of a fixed pattern `m*`, supported on `{i₁, i₂}`:
`v i₁ = (m* i₂) ^ d`, `v i₂ = -(m* i₁) ^ d`, hence `∑ v j (m* j) ^ d = 0` (W16 §4.2 CM1). -/
def killer (m* : Fin N → ℕ) (d : ℕ) (i₁ i₂ : Fin N) : Fin N → ℚ :=
  fun j => (if j = i₁ then 1 else 0) * ((m* i₂ : ℕ) : ℚ) ^ d
         + (if j = i₂ then 1 else 0) * (-((m* i₁ : ℕ) : ℚ) ^ d)
/-- (4) The killer reads zero on its own pattern at `base = 0` (no hypothesis on `m*`, `d`). -/
theorem killer_read (m* : Fin N → ℕ) (d : ℕ) (i₁ i₂ : Fin N) :
    pushRead 0 (killer m* d i₁ i₂) d m* = 0 := by
  simp only [pushRead, zero_sub, neg_eq_zero, killer]
  have hterm : ∀ j : Fin N,
      ((if j = i₁ then 1 else 0) * ((m* i₂ : ℕ) : ℚ) ^ d
          + (if j = i₂ then 1 else 0) * (-((m* i₁ : ℕ) : ℚ) ^ d)) * ((m* j : ℕ) : ℚ) ^ d
      = (if j = i₁ then ((m* i₂ : ℕ) : ℚ) ^ d else 0) * ((m* j : ℕ) : ℚ) ^ d
        + (if j = i₂ then -((m* i₁ : ℕ) : ℚ) ^ d else 0) * ((m* j : ℕ) : ℚ) ^ d := by
    intro j
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, sum_single, sum_single]
  ring
/-- (4) The killer is nonzero as soon as `i₂ ≠ i₁` and `(m* i₁) ^ d ≠ 0`. -/
theorem killer_ne_zero (m* : Fin N → ℕ) (d : ℕ) (i₁ i₂ : Fin N) (h : i₂ ≠ i₁)
    (h₁ : ((m* i₁ : ℕ) : ℚ) ^ d ≠ 0) : killer m* d i₁ i₂ ≠ 0 := by
  intro heq
  have hv := congrFun heq i₂
  rw [Pi.zero_apply] at hv
  simp only [killer, if_neg h, if_pos (rfl : i₂ = i₂), zero_mul, add_zero, one_mul, neg_eq_zero] at hv
  exact h₁ hv
/-- (4) SINGLE FIXED PATTERN NEVER SUFFICES (W16 §4.2 CM1): for `N ≥ 2`, `d ≥ 1` and EVERY fixed
pattern `m*` there is a NONZERO visibility `v`, supported on two indices, that `m*` reads as `0`
at `base = 0`; the failure set of one pattern is a hyperplane through `0`, not `{0}`. -/
theorem single_pattern_killed (hN : 2 ≤ N) {d : ℕ} (hd : 0 < d) (m* : Fin N → ℕ) :
    ∃ v : Fin N → ℚ, v ≠ 0 ∧ pushRead 0 v d m* = 0 := by
  by_cases hex : ∃ i₀ : Fin N, m* i₀ ≠ 0
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨i₀, h₀⟩ := hex
    revert h₀
    refine Fin.lastCases (fun h₀ => ?_) (fun i h₀ => ?_) i₀
    · have hpow : ((m* (Fin.last n) : ℕ) : ℚ) ^ d ≠ 0 :=
        pow_ne_zero d (Nat.cast_ne_zero.mpr h₀)
      have hn : 0 < n := by omega
      exact ⟨killer m* d (Fin.last n) (Fin.castSucc ⟨0, hn⟩),
        killer_ne_zero m* d _ _ (Fin.castSucc_ne_last ⟨0, hn⟩) hpow, killer_read m* d _ _⟩
    · have hpow : ((m* (Fin.castSucc i) : ℕ) : ℚ) ^ d ≠ 0 :=
        pow_ne_zero d (Nat.cast_ne_zero.mpr h₀)
      exact ⟨killer m* d (Fin.castSucc i) (Fin.last n),
        killer_ne_zero m* d _ _ (Ne.symm (Fin.castSucc_ne_last i)) hpow, killer_read m* d _ _⟩
  · push_neg at hex
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro hz
      have hv := congrFun hz ⟨0, by omega⟩
      simp at hv
    · simp only [pushRead, hex, Nat.cast_zero, zero_pow hd, mul_zero, Finset.sum_const_zero,
        sub_zero]
/-- (4) FIXED SCHEDULE (W16 §c S5): the `N+1` reads `one, two 0, …, two (N-1)` all agree iff the
bank is blind. -/
theorem all_steps_eq_one_iff {d : ℕ} (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ) :
    (∀ i, pushRead base v d (two i) = pushRead base v d one) ↔ v = 0 := by
  constructor
  · intro h
    funext i
    rw [Pi.zero_apply]
    have hdi := decode hd base v i
    rw [h i, sub_self, neg_zero, zero_div] at hdi
    exact hdi.symm
  · intro hv i
    rw [hv]
    simp [pushRead]
/-- (4) Hence the failure set of the schedule is exactly `{(base, v) = (0, 0)}`. -/
theorem schedule_failure_set (base : ℚ) (v : Fin N → ℚ) (d : ℕ) :
    pushRead base v d one = 0 ∧ v = 0 ↔ base = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [pushRead_one, h2] at h1
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [pushRead_one, h2]; simp [h1], h2⟩
/-- (4) Conclusion: the `N+1` fixed patterns `one`, `two i` jointly detect every nonzero
`(base, v)`; `(base, v) ≠ (0, 0)` is written `¬ (base = 0 ∧ v = 0)`. -/
theorem schedule_detects {d : ℕ} (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ)
    (h : ¬ (base = 0 ∧ v = 0)) :
    ∃ m : Fin N → ℕ, (m = one ∨ ∃ i, m = two i) ∧ pushRead base v d m ≠ 0 := by
  by_contra hc
  push_neg at hc
  have h1 : pushRead base v d one = 0 := hc one (Or.inl rfl)
  have hv : v = 0 := (all_steps_eq_one_iff hd base v).mp
    fun i => by rw [hc (two i) (Or.inr ⟨i, rfl⟩), h1]
  rw [pushRead_one, hv] at h1
  simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero] at h1
  exact h ⟨h1, hv⟩
/-- (4) The same conclusion with the schedule as the set `{one} ∪ {two i | i}`. -/
theorem schedule_detects_set {d : ℕ} (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ)
    (h : ¬ (base = 0 ∧ v = 0)) :
    ∃ m ∈ ({one} ∪ Set.range two : Set (Fin N → ℕ)), pushRead base v d m ≠ 0 := by
  obtain ⟨m, hm, hne⟩ := schedule_detects hd base v h
  refine ⟨m, ?_, hne⟩
  rcases hm with hm | ⟨i, hm⟩
  · rw [hm]; exact Set.mem_union_left _ (Set.mem_singleton one)
  · rw [hm]; exact Set.mem_union_right _ (Set.mem_range.2 ⟨i, rfl⟩)

/-! ### (5) The dichotomy (W16 §b D2) -/
/-- (5) DICHOTOMY: some exponent pattern gives a nonzero read iff the baseline or some bank atom
is visible (forward: a blind baseline and blind bank read `0` under every pattern, W16 S3;
backward: the fixed schedule).  Needs `d ≥ 1`. -/
theorem dichotomy {d : ℕ} (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ) :
    (∃ m : Fin N → ℕ, pushRead base v d m ≠ 0) ↔ (base ≠ 0 ∨ ∃ i, v i ≠ 0) := by
  constructor
  · rintro ⟨m, hm⟩
    by_contra hc
    push_neg at hc
    obtain ⟨hb, hv⟩ := hc
    apply hm
    simp [pushRead, hb, funext fun i => (hv i).trans (Pi.zero_apply i).symm]
  · intro h
    obtain ⟨m, _, hm⟩ := schedule_detects hd base v (by
      rintro ⟨hb, hv⟩
      rcases h with hb' | h
      · exact hb' hb
      · obtain ⟨i, hi⟩ := h
        exact hi ((congrFun hv i).trans (Pi.zero_apply i).symm))
    exact ⟨m, hm⟩

#print axioms one_apply
#print axioms sum_split
#print axioms sum_update
#print axioms pushRead_sub_update
#print axioms pushRead_one
#print axioms two_pow_sub_one_ne_zero
#print axioms pushRead_two_sub_one
#print axioms decode
#print axioms visible_iff
#print axioms pushRead_ne_zero_of_dominant
#print axioms pushRead_ne_zero_of_step
#print axioms pushRead_ne_zero_superincreasing_last
#print axioms sum_single
#print axioms killer_read
#print axioms killer_ne_zero
#print axioms single_pattern_killed
#print axioms all_steps_eq_one_iff
#print axioms schedule_failure_set
#print axioms schedule_detects
#print axioms schedule_detects_set
#print axioms dichotomy

end GLMUC35
