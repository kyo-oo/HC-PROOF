# R3b repairs — session 037, CI run 53111561950 (commit 77b6767c)

Scope: the four Mathlib-only GLM files below. No Lean toolchain in the sandbox; every edit is
conservative and mirrors shapes that already compile in owner files. No theorem name, hypothesis
or conclusion changed; all `#print axioms` lines and header comments kept; `import Mathlib` only.
The "error counts" in the task brief include linter warnings; the real error counts are
W27: 1, W33: 4, W32: 2, W23: 1 (read from `work/ci-logs/run7/<module>/full.log`).

## 1. GLMProposed/GLMS37W27.lean — 1 real error (+ 8 warning lines caused by it)

Errors found:
- 76:36 `Ambiguous term contactMap ⟦x⟧` — Mathlib's scoped shift-object notation `X ⟦n⟧` competes
  with the `⟦x⟧` = `Quotient.mk _ x` notation. This sorry'd `contactMap_mk` and propagated
  `sorryAx` into `contact_injective_on_classes` ("declaration uses sorry" at 80:8 plus the
  "does nothing"/"never executed" linter lines at 86–89 are downstream artefacts of that).

Fixes applied:
- 76: `contactMap ⟦x⟧` -> `contactMap (Quotient.mk contactSetoid x)` (added a doc comment explaining why).
- Nested `induction u/v using Quotient.inductionOn with | h x => … | h y => …` script in
  `contact_injective_on_classes` left unchanged: identical shape to owner file
  `GSTGraphV2CausalComponents.lean:77-100` (nested quotient inductions with hypotheses depending
  on the quotient variables), which compiles on CI. `Quotient contactSetoid` kept.

Statement adjusted: notation only — old `contactMap ⟦x⟧ = x.1 - x.2`,
new `contactMap (Quotient.mk contactSetoid x) = x.1 - x.2` (same term, proof still `rfl`).

UNFIXED: nothing.

## 2. GLMProposed/GLMS37W33.lean — 4 real errors (+ 1 style warning)

Errors found:
- 77:29 `Unknown constant Set.mem_image.mp` (77:13 "rcases failed" is its consequence).
- 83:12 `Unknown constant Set.mem_image.mpr`. In this Mathlib `Set.mem_image` takes `f s y`
  explicitly, so the dotted-constant form does not resolve.
- 97:8 `rw [hyx]` finds no `y` in the goal `x ∈ Submodule.span ℚ (Set.range v)` (`hyx : y = x`).

Fixes applied:
- 77: `Set.mem_image.mp hy` -> `(Set.mem_image _ _ _).mp hy` (form used in the pinned Mathlib
  sources, `research/pin/mathlib-51e6992/tmp.lean:1087`).
- 83: `Set.mem_image.mpr ⟨…⟩` -> `(Set.mem_image _ _ _).mpr ⟨…⟩`.
- 97: `rw [hyx]` -> `rw [hyx] at hy` (now `hy : x ∈ span`, closed by the existing `exact hy`).

Statement adjusted: none.
Not touched (already compiled, no errors in the log): `span_coe_eq_top_iff`'s other steps, the
`show` lines of `zeroCert`, `orbit_succ`'s `simp only [orbit, pow_succ', Module.End.mul_apply]`.

UNFIXED: nothing. Left the `haveI` style-linter warning at 57:2 (it is a warning, and `haveI`
is needed so the `Subsingleton M` instance is picked up by `cyclic_of_trivial_fiber`).

## 3. GLMProposed/GLMS37W32.lean — 2 real errors (+ 1 unused-variable warning)

Errors found:
- 145:27 (the `by` block of `blind_detector_unique`): unsolved goal
  `t * q' α * q α = q' α * (0 + t * q α)` after `field_simp [hqα]` — `field_simp` clears the
  denominator but no longer closes the ring identity.
- 193:18 parse error `(a, b : ℚ × ℚ)` — a type ascription cannot be attached to a tuple literal.
  This sorry'd the whole of `witness_cyclic`, so lines 194–197 were never checked either.

Fixes applied:
- 152: `field_simp [hqα]` -> `field_simp [hqα] <;> ring` (owner shape: `GSTNativeIrrationalLeafDegree.lean:85-86`).
- 193: `(a, b : ℚ × ℚ)` -> `((a, b) : ℚ × ℚ)`.
- 194–195: `rw [Prod.ext_iff]; constructor <;> simp [witnessSeed] <;> ring` (unverified;
  `Prod.ext_iff` occurs nowhere in the repo) replaced by two component facts `h₁`, `h₂` proved via
  `show a = a * (1 : ℚ) + (b - a) * 0` / `show b = a * (1 : ℚ) + (b - a) * 1` + `ring`, combined
  with `exact Prod.ext h₁ h₂` (the two-goal `Prod.ext` shape is used in
  `GSTAllDegreeHodgeStarCMFold.lean:112` and `GSTCardinalMixedRankCapacity.lean:68`).

Statement adjusted: none — `hab` still states `((a, b) : ℚ × ℚ) = a • witnessSeed + (b - a) • (0, 1)`.

Residual risk (not an error in the log): lines 182–189 of `witness_cyclic` (`simpa [iterT, …]`)
sat behind the parse error and are compile-unverified; they look right, and the `simp [iterT]`
unfolding they rely on is already exercised by the compiled `iter_comm`.

UNFIXED: nothing. Warning 59:5 (`hα` unused in `no_read_at_zero_record`) left — the hypothesis
is part of the statement.

## 4. GLMProposed/GLMS37W23.lean — 1 real error (+ 2 unused-variable warnings)

Errors found:
- 91:29 `Submodule.span_le.mp hs _ h1` — the `_` is taken as the membership argument (the element
  binder of `Set.Subset` is auto-instantiated), so the result `? ∈ ↑K` is applied to `h1`.

Fixes applied:
- 91: `Submodule.span_le.mp hs _ h1` -> `Submodule.span_le.mp hs h1` (element inferred from `h1`).

Statement adjusted: none.
`Submodule.span_induction` usage (lines 140–161) was NOT the problem: `invariant_of_commute_of_hit`
compiles with no `sorryAx`; untouched. Warnings 55:5 (`hx`), 118:21 (`hlic`) left (hypotheses are
part of the statements).

UNFIXED: nothing.

## Verification

- `grep -nE "sorry|admit|native_decide|axiom|opaque|set_option maxHeartbeats"` over the four files:
  only prose hits in header comments (W33:8, W23:8); 0 hits in code. `#print axioms` counts kept
  (W27: 12, W33: 20, W32: 17, W23: 13).
- Identifiers introduced, with repo evidence (owner files compile on CI):
  `Quotient.mk` with explicit setoid (`fsb.lean:705` uses `Quotient.mk _` as a function);
  `(Set.mem_image _ _ _).mp` (`research/pin/mathlib-51e6992/tmp.lean:1087`);
  `Prod.ext` with two goals (`GSTAllDegreeHodgeStarCMFold.lean:112`);
  `field_simp <;> ring` (`GSTNativeIrrationalLeafDegree.lean:85-86`);
  `Submodule.span_le.mp` (`Submodule.span_le.mpr` used in `GSTClassicalHodgeGeometricCycleClassPointRigidity.lean:175`).
- Files edited (only these four): `GLMProposed/GLMS37W27.lean`, `GLMProposed/GLMS37W33.lean`,
  `GLMProposed/GLMS37W32.lean`, `GLMProposed/GLMS37W23.lean`. No git writes, no other files touched.
