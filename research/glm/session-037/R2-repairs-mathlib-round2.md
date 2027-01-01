# R2 repairs — Mathlib-only round 2 (session 037, CI run 53108040899 / commit 136ef5b9)

Worker R2. Five files, Mathlib-only, no toolchain in sandbox (every edit is conservative and
checked against owner-file idioms that compile on CI). No git writes. 15 edits in total.

Note on the brief: run 6's `full.log` for W16 contains no parse error at line 99 (that was an
earlier revision). All 18 W16 errors are elaboration errors cascading from one root cause.

## 1. GLMProposed/GLMS37W16.lean — 18 errors → fixed

Errors at 25:29, 25:35, 25:41, 25:47, 28:10, 31:16, 38:11, 38:29, 39:13, 39:25, 39:39, 39:51,
43:12, 50:0, 51:61, 55:7, 138:27.

- Root cause (16 of 18): `LinearMap.mk (fun x => LinearMap.mk (fun y => …) …)` — Lean does not
  push the expected type into `mk`'s explicit `toFun` argument, so `x`, `y` received metavariable
  types ("Function expected at x … type ?m.30"), which broke `intro`, the two `show`s, `B_apply`'s
  `rfl` (50:0, 51:61) and `pushed_pairing_hit_does_not_pay` (138:27).
  Fix: `B` rebuilt as a structure instance `where toFun x := { toFun := fun y : F => …, map_add' := …,
  map_smul' := … } / map_add' := … / map_smul' := …` with explicit `fun x : F` / `fun y : F`
  binders. Identical function `x 0 * y 1 - x 1 * y 0`, identical proof scripts. `B_apply … := rfl`
  unchanged (constructor/projection reduction).
- 55:7 `Unknown constant Matrix.cons` → `vec_one` now `simp only [Matrix.cons_val_one,
  Matrix.cons_val_zero]` (owner idiom, `GSTCMDegreeDKrylovDischarge.lean:276`).
- Statements adjusted: none.

## 2. GLMProposed/GLMS37W14.lean — 7 error lines (digest count 8, incl. the `zero_le` warning) → fixed

- 61:14 `neg_abs` unknown → `abs_neg` (owner hit `GSTNPrimitiveGeometricSurgery.lean:288`).
- 69:59 GENUINE PROOF GAP, not a name issue: `Nat.lt_succ_of_lt hi : i < (n+1).succ` can never
  give the `i < n` that `ih` needs. Added a case split after `simp only [zero_mul, add_zero] at h`:
  `by_cases hin : i = n` → `rw [hin]; exact hzn`; else `ih (fun k hk => hw k (by omega)) h i (by omega)`.
- 90:59 `Nat.lt_of_lt_of_le … i.isLt` (`<` given, `≤` expected) → `Nat.lt_trans (Finset.mem_range.mp hk) i.isLt`.
- 130:4 goal `0 ≤ 2` left by `simp only […, zero_le]` (and `zero_le` flagged unused) →
  `simp only [pull, dif_neg hk, abs_zero]` then `norm_num`.
- 135:58 `superincreasing_pull w hw` has `{i}` implicit so it became `?m < n → …` →
  `(fun i hi => superincreasing_pull w hw hi)`.
- 151:29 `abs_add` unknown → `abs_add_le _ _` (owner hit `GSTNativeActualProbeExit.lean:14`).
- 181:29 `Nat.mul_le_mul_right _ hm : 3 * _ ≤ m * _` (wrong side) → `Nat.mul_le_mul_left _ hm :
  _ * 3 ≤ _ * m` (owner hit `GSTOwnerOriginalGeometrySubspace.lean:503`).
- Statements adjusted: none.

## 3. GLMProposed/GLMS37W27.lean — 7 errors → fixed

- 73:21 `ℤ × ℤ ⧸ contactSetoid` needs `HasQuotient ℤ (Setoid (ℤ × ℤ))`, which has no instance →
  `Quotient contactSetoid` (owner idiom: `abbrev CausalWorld := Quotient (causalSetoid G)`).
  Statement adjusted (notation only, same type): `def contactMap : ℤ × ℤ ⧸ contactSetoid → ℤ`
  → `def contactMap : Quotient contactSetoid → ℤ`. The header comment (line 21) still says
  `ℤ × ℤ ⧸ contactSetoid`; it is a comment and was left untouched.
- 77 `Quotient.lift_mk …` → `rfl` (definitional; removes any dependence on that lemma's signature).
- 118:6 `LinearMap.map_sum` unknown → `map_sum` (owner idiom `rw [map_sum]`, 3 hits). 117:72 was the
  resulting unsolved goal.
- 81:8 / 85:4 / 83:2 / 159:14 (sorryAx, "tactic never executed", unknown `contactMap_mk`) were
  consequences of 73; the `induction … using Quotient.inductionOn with | h x =>` script is unchanged
  and matches `GSTGraphV2CausalComponents.lean:76-90`.

## 4. GLMProposed/GLMS37W26.lean — 2 errors → fixed

- 58:6 `Submodule.eq_top_iff` unknown → `Submodule.eq_top_iff'` (owner idiom, applied to the same
  `span ℚ (Set.range …) = ⊤` shape at `GSTVandermondeDisconnectedSupply.lean:260`). 56:55 was the
  resulting unsolved goal.
- 62 (proactive, lines 60-66 had never compiled): `Submodule.coe_injective` has 0 repo hits and is
  not the element-coercion lemma → `apply Subtype.ext` (owner idiom, `GSTProductRadixGraphOrbit.lean:46`).
  `Submodule.mem_span_range_iff_exists_fun ℚ` kept (code hit `GSTNCohomologyBettiEngine.lean:595`).
- Statements adjusted: none.

## 5. GLMProposed/GLMS37W28.lean — 2 errors → fixed

- 117:24 "typeclass instance problem is stuck (i : ℕ) → Module ?m (?φ i)": the `binop%` elaborator
  elaborates the left operand of `LinearMap.proj 0 + LinearMap.proj 1` without the expected type, so
  `LinearMap.proj 0`'s `ι` defaulted to `ℕ`. Fix: ascribe the operand —
  `(LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) + LinearMap.proj 1`. Statement unchanged.
- 60:2 `push_neg` deprecation is a warning, not an error; left as is (minimal edit).
- Statements adjusted: none.

## Verification

- `grep -nE "sorry|admit|native_decide|axiom|opaque|set_option maxHeartbeats"` on the five files:
  only comment hits (W14 header "no new axiom", W26 prose "admits an anti-restriction"). 0 in code.
- `#print axioms` lines preserved: W16 20, W14 10, W27 12, W26 9, W28 12 (unchanged counts).
- Every introduced identifier has owner-file hits: `abs_neg`, `abs_add_le`, `Nat.mul_le_mul_left`,
  `Nat.lt_trans`, `Submodule.eq_top_iff'`, `Subtype.ext`, `map_sum`, `Matrix.cons_val_one`,
  `Pi.add_apply`, `Pi.smul_apply`, `by_cases`, `norm_num`, `omega`, `LinearMap.ext`, `where` on a `→ₗ` type.
- Removed names with 0 repo hits: `LinearMap.mk`, `Matrix.cons`, `Submodule.eq_top_iff`,
  `Submodule.coe_injective`, `LinearMap.map_sum`, `abs_add`, `neg_abs`.

## Unfixed

None. Residual risk (no local Lean): script parts that had never executed in CI and are now
reachable for the first time — W27's nested `Quotient.inductionOn`, W28's four `simp`/`fin_cases`
bullets, W26 lines 63-66, and the `show` lines inside `B` — are unchanged from the author's script
and follow owner-file idioms, but could not be compiled here.
