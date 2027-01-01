# R3c repairs — Mathlib-only round 3c (session 037, CI run 53111561950 / commit 77b6767c)

Worker R3c. Six files, Mathlib-only (`import Mathlib` only), no toolchain in the sandbox, so every
edit is conservative and checked against owner-file idioms that already compile on CI. No git
writes; no other file touched. Source of truth: `work/ci-logs/run7/<module>/full.log` (every
error line read; the digest counts include linter warnings, see per-file notes).

11 edits in total: 10 on error lines, 2 of them also removing the `unusedSimpArgs` warning on the
same line, plus 1 warning-only edit. No statement of any theorem changed (names, hypotheses,
conclusions, all `#print axioms` lines and header comments untouched). No `sorry`, `admit`,
`native_decide`, `axiom`, `opaque`, `set_option`.

## 1. GLMProposed/GLMS37W16.lean — log: 2 errors + 1 warning (digest says 3) → fixed

- 29:19 `ring` left `… = x 0 * y 1 * RingHom.id ℚ c - x 1 * y 0 * RingHom.id ℚ c` after
  `simp only [Pi.smul_apply, smul_eq_mul]`: the scalar on the right of the inner `map_smul'` comes
  from the structure field's own `SMul` instance, which `smul_eq_mul` leaves as `RingHom.id ℚ c`.
  Fix: `simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]` (exact owner idiom,
  `GSTNativeWeightedOverlapCore.lean:20`). `ring` then closes `x 0 * c * y 1 - c * x 1 * y 0 =
  x 0 * y 1 * c - x 1 * y 0 * c`. `B` stays the structure instance from round 2.
- 136:27 `Module (?m.63 Z) F` stuck: in `have hex : ∃ Z ∈ A, B α (LinearMap.id Z) ≠ 0` the type
  is elaborated before the value, so `LinearMap.id`'s ring is a metavariable.
  Fix: type ascription `(LinearMap.id : F →ₗ[ℚ] F) Z` (definitionally `Z`, so
  `pairing_visibility_is_weaker.1` still fits; `h LinearMap.id hex` on the next line is
  unchanged, there `LinearMap.id` is pinned by `h`'s argument type).
- 115:43 (warning) unused binder `Z` → `fun _ hZ => proj_blind hZ`.
- Statements adjusted: none.

## 2. GLMProposed/GLMS37W13.lean — log: 3 errors + 1 warning (digest says 4) → fixed

- 29:49 `(Finset.sum_range_succ p.choose p).trans ih` chained the wrong way round:
  `sum_range_succ : ∑ i ∈ range (p+1), p.choose i = (∑ i ∈ range p, p.choose i) + p.choose p`,
  and `ih : ∑ j ∈ range (p+1), p.choose j = 2 ^ p`. Fix: `.symm.trans ih` (same shape as the
  already-compiling `sum_range_succ'` line 34).
- 130:68 `omega` cannot prove `2 ^ p - 2 ≠ 0` (nonlinear atom `2 ^ p`). Fix: the positivity
  `hpos : 0 < 2 ^ p - 2` already in context, via `Nat.ne_of_gt hpos` (owner idiom
  `GSTIntegralCycleBirth.lean:35`).
- 130:25 cascade of the previous one (`-?m.93 ≠ 0` vs the whnf'd `Int.neg` match on the
  expected type). The term-mode chain `Int.cast_ne_zero.mpr (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr
  …))` is replaced by the tactic form
  `rw [Int.cast_neg, Int.cast_natCast]; exact neg_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))`,
  which first turns `(↑(-(↑n : ℤ)) : ℚ) ≠ 0` into `-(↑n : ℚ) ≠ 0` so every instance is fixed by
  the goal. (`Nat.cast_eq_zero` deliberately not used: 0 hits in owner files.)
- 102:38 (warning) `mul_comm` unused in `simp only [map_nsmul, nsmul_eq_mul, mul_comm]` → removed.
- Statements adjusted: none.

## 3. GLMProposed/GLMS37W11.lean — log: 2 errors → fixed

- 116:15 `Nat.cast_le.mpr` with the target ring undetermined (`CharZero ?m.98`). Fix: the `have`
  gets its type explicitly: `have hN : (((d + p) * (e + p) : ℕ) : ℚ) ≤ (((d + p) * (e' + p) : ℕ) : ℚ)
  := Nat.cast_le.mpr (Nat.mul_le_mul_left (d + p) (Nat.add_le_add_right h p))`; the following
  `push_cast at hN ⊢; exact hN` is unchanged.
- 138:2 `omega` saw two different atoms `(f+q+1).choose (q+1)` (from `h2`) and `(f+q+1).choose
  q.succ` (from the goal after `rw [Nat.choose_succ_succ]`). Fix: `exact Nat.add_le_add h1 h2`
  (`h1 h2 : 0 < …` are `1 ≤ …` definitionally, giving `1 + 1 ≤ …`, i.e. `2 ≤ …`; `exact` closes the
  `q + 1`/`q.succ` gap up to definitional equality). Owner hit: `GSTChamberRankInequality.lean:276`.
- Statements adjusted: none.

## 4. GLMProposed/GLMS37W14.lean — log: 1 error → fixed

- 185:43 in `pow_superincreasing`, `add_lt_add_right ih _ : ?c + A < ?c + B` (this Mathlib adds
  the constant on the left), but the calc step needs `A + 2B < B + 2B`. Fix: the step is proved by
  `by omega` (atoms `A = ∑ j ∈ range i, m ^ (j+1)`, `B = m ^ (i+1)`; linear from `ih : 2A < B`).
  Rest of the calc (`by ring`, `Nat.mul_le_mul_left _ hm`) unchanged.
- Statements adjusted: none.

## 5. GLMProposed/GLMS37W22.lean — log: 1 error (two unsolved goals) + 1 warning (digest says 2) → fixed

- 77:83 `mulVec_readingMatrix`: after the simp, both `fin_cases` goals read
  `Matrix.vecHead g * q x + Matrix.vecHead (Matrix.vecTail g) * q y = g 0 * q x + g 1 * q y`
  (and the `q (A ·)` twin). `vecHead g`/`vecHead (vecTail g)` are `g 0`/`g 1` by definition.
  Fix: `simp [...] <;> rfl`. The `Matrix.mulVec` form of the statement is kept.
- 80:46 (warning) `Fin.sum_univ_two` unused → removed from the simp list.
- `isUnit_iff_ne_zero`: not in the run-7 log for this file; nothing changed there.
- Statements adjusted: none.

## 6. GLMProposed/GLMS37W20.lean — log: 1 error + 1 warning (digest says 2) → fixed

- 106:18 `B.map_add'`: goal `(x 0 + y 0) • z 0 = x 0 • z 0 + y 0 • z 0`; the simp list had
  `smul_add` (wrong direction). Fix: `add_smul` in its place (`simp only [LinearMap.smul_apply,
  LinearMap.add_apply, Pi.add_apply, proj_zero_apply, add_smul]`). This also removes the 108:89
  `smul_add` unused warning. `map_smul'` (109-112) had no error in run 7 and is untouched.
- Statements adjusted: none.

## Verification

- `grep -nE "sorry|admit|native_decide|axiom|opaque"` on the six files: hits only in header
  comments ("no new axiom", W14 line 7, W20 line 10) and in the mandatory `#print axioms` lines.
- Identifiers introduced, each with compiling owner-file hits: `RingHom.id_apply`,
  `Finset.sum_range_succ` (`.symm`), `Nat.ne_of_gt`, `Int.cast_neg`, `Int.cast_natCast`,
  `neg_ne_zero`, `Nat.cast_ne_zero`, `Nat.cast_le` (type-pinned), `Nat.add_le_add`, `add_smul`,
  `rfl`. No new identifier without a repo hit (`Nat.cast_eq_zero`, `Nat.add_pos_pos`, `.ne'`,
  `Matrix.vecHead` were avoided for that reason; `rfl` needs none).
- UNFIXED: nothing. Residual risk (no local Lean): the two edits that are new script rather than
  name swaps are W13's `rw [Int.cast_neg, Int.cast_natCast]` step and W22's `<;> rfl`; both are
  deterministic on the goal text printed in the run-7 log.
