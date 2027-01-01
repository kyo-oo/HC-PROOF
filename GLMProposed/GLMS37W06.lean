import Mathlib

/-!
# GLM (Session 037, W06) — the elementary weight law of DOT's same-support conormal rank jump

GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W06).

Abstract content of `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md`, §2 (lines 23–28):
the signed coefficient `coeff_W (E_J^p - E_I^p) = (-1)^(p-1) * w_{p,c,l}` with
`w_{p,c,l} = ∑_{j=0}^{l-1} binom (p-c+l) j`, and the special cases DOT lists there.

Only the elementary part is formalised: `w n l := ∑_{j < l} n.choose j`, so `w_{p,c,l} = w (p-c+l) l`;
the weight is a positive integer (`w_pos`), satisfies `w n (l+1) = w n l + n.choose l` (`w_succ`),
`w n 1 = 1` (`w_one`), is strictly increasing in `l` while `l ≤ n` (`w_strict_mono_of_lt`),
`w (p-c+c) c = ∑_{j<c} p.choose j` (`w_top`) and `w 3 2 = 4` (DOT's `3EF² + F³` example);
the sign alternates (`neg_one_pow_succ`), `(-1)^(p-1) = (-1)^(p+1)` for `p ≥ 1` (`sign_shift`), and
the product of DOT's two signs is `-1`: `(-1)^p * (-1)^(p-1) = -1` (`sign_compose`).  The weights of the
symbolic navigation law `m ^ (p - c)` are positive (`nav_weight_pos`).

NOT formalised: the geometric identity itself (pushforward of exceptional powers on a blow-up),
which is DOT's paper-level result.  Nothing here is a statement of the owner.  Mathlib is the only
dependency.  No Lean toolchain was available to the author: the file has never been compiled.
-/

namespace GLMS37W06

/-- The weight `w n l = ∑_{j < l} (n.choose j)`.  DOT's `w_{p,c,l}` is `w (p - c + l) l`. -/
def w (n l : ℕ) : ℕ := ∑ j ∈ Finset.range l, n.choose j

/-- (a) The weight is positive as soon as `l ≥ 1`: the term `j = 0` is `n.choose 0 = 1`. -/
theorem w_pos (n l : ℕ) (hl : 1 ≤ l) : 0 < w n l := by
  have h0 : (0 : ℕ) ∈ Finset.range l := by
    rw [Finset.mem_range]
    omega
  have h1 : n.choose 0 ≤ w n l := by
    simp only [w]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (n.choose j)) h0
  rw [Nat.choose_zero_right] at h1
  omega

/-- (b) Recursion in `l`: the new term is `j = l`, i.e. `n.choose l`. -/
theorem w_succ (n l : ℕ) : w n (l + 1) = w n l + n.choose l := by
  simp only [w, Finset.sum_range_succ]

/-- (c) DOT's first special case: `l = 1` gives weight `1`. -/
theorem w_one (n : ℕ) : w n 1 = 1 := by
  simp only [w, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right]

/-- (d) Strict monotonicity in `l` while `l ≤ n`: the added binomial coefficient is positive. -/
theorem w_strict_mono_of_lt (n l : ℕ) (hl : l ≤ n) : w n l < w n (l + 1) := by
  rw [w_succ]
  have h : 0 < n.choose l := Nat.choose_pos hl
  omega

/-- DOT's second special case: `l = c` gives `∑_{j < c} (p.choose j)`. -/
theorem w_top (p c : ℕ) (hc : c ≤ p) : w (p - c + c) c = ∑ j ∈ Finset.range c, p.choose j := by
  simp only [w, Nat.sub_add_cancel hc]

/-- DOT's example `p = 3, c = 2, l = 2`: `3EF² + F³` pushes forward to `+4[W]`; the weight is `4`. -/
theorem w_example_p3_c2_l2 : w (3 - 2 + 2) 2 = 4 := by
  show w (3 - 2 + 2) (1 + 1) = 4
  rw [w_succ, w_one, Nat.choose_one_right]
  omega

/-- (e) The sign alternation: `(-1)^(p+1) = -(-1)^p`. -/
theorem neg_one_pow_succ (p : ℕ) : (-1 : ℤ) ^ (p + 1) = -((-1 : ℤ) ^ p) := by
  rw [pow_succ, mul_neg, one_mul]

/-- DOT writes the sign as `(-1)^(p-1)`; for `p ≥ 1` it equals `(-1)^(p+1)`. -/
theorem sign_shift (p : ℕ) (hp : 1 ≤ p) : (-1 : ℤ) ^ (p - 1) = (-1 : ℤ) ^ (p + 1) := by
  have h : (-1 : ℤ) ^ p = -((-1 : ℤ) ^ (p - 1)) := by
    rw [← neg_one_pow_succ (p - 1), Nat.sub_add_cancel hp]
  rw [neg_one_pow_succ, h, neg_neg]

/-- The square of the sign: `(-1)^p * (-1)^p = 1` for every `p`. -/
theorem neg_one_pow_mul_self (p : ℕ) : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, mul_neg, mul_one, neg_mul_neg, ih]

/-- Composing DOT's two signs: `Q(I) = (-1)^p q(π_* E_I^p)` (line 19) times the coefficient
`(-1)^(p-1) w` (line 24) gives the sign `-1` of `Q(J) - Q(I) = -w q([W])` (line 28). -/
theorem sign_compose (p : ℕ) (hp : 1 ≤ p) : (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p - 1) = -1 := by
  have h : (-1 : ℤ) ^ p = -((-1 : ℤ) ^ (p - 1)) := by
    rw [← neg_one_pow_succ (p - 1), Nat.sub_add_cancel hp]
  have h' : (-1 : ℤ) ^ (p - 1) = -((-1 : ℤ) ^ p) := by
    rw [h, neg_neg]
  rw [h', mul_neg, neg_one_pow_mul_self]

/-- The symbolic navigation law carries the weights `m ^ (p - c)`, positive integers for `m ≥ 1`. -/
theorem nav_weight_pos {m k : ℕ} (hm : 1 ≤ m) : 0 < m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      exact Nat.mul_pos ih (by omega)

#print axioms w_pos
#print axioms w_succ
#print axioms w_one
#print axioms w_strict_mono_of_lt
#print axioms w_top
#print axioms w_example_p3_c2_l2
#print axioms neg_one_pow_succ
#print axioms sign_shift
#print axioms neg_one_pow_mul_self
#print axioms sign_compose
#print axioms nav_weight_pos

end GLMS37W06
