# RB repairs — session 038 (run 53129263400, commit 814c4d7e)

Files edited: `GLMProposed/GLMS38W09.lean`, `GLMProposed/GLMS38W3.lean`. No toolchain locally: all repairs are UNCHECKED (LEAN-UNCHECKED), CI must confirm.
No statement meaning changed; no sorry/admit/native_decide/axiom/opaque/maxHeartbeats; all `#print axioms` kept.
New Mathlib identifiers introduced: `Fin.sum_univ_three`, `smul_assoc`, `mul_smul` — each occurs in owner (non-GLMProposed) repo .lean files (grep counts 8 / 5 / 206).

## GLMS38W09.lean

| line | error | cause | fix |
|---|---|---|---|
| 51:23, 54:25, 58:12, 72:57, 132:43, 134:51, 137:51 | typeclass stuck `Fin 2 → Module ?m ℚ` | `LinearMap.proj j` has an implicit ring `R`; with no expected type it stays a metavariable | type ascription `(LinearMap.proj j : E →ₗ[ℚ] ℚ)` in `probe_read_B`, `probe_read_B_H`, `h_ne_zero`, `unit_apply`, `smulRight_h_B_ne_zero`, `probeWord_B`, `probeWord_H_ne_zero` |
| 62:13, 60:33, 65:14, 66:14, 74:14, 78:51, 77:70, 140:14, 141:14, 142:14 | unknown identifier / unsolved goals | cascade from the stuck-instance declarations | resolved by the ascriptions (nothing else changed) |
| 96:4, 99:4 | type mismatch | after `rw [sum_unit_basis]` the goal is `∑ i, T (e k) i • e i = T (e k)`, i.e. exactly `decomp'`; `.symm` was wrong | `exact decomp' (T (e 0))`, `exact decomp' (T (e 1))` |
| 113:17 | `rw [map_smul]` finds no `?f (?c • ?x)` | `rw` after `conv … rw` fails to match `map_smul` (the term is visibly present); the chain conv/rw is fragile | `hx` proved by the W3-style calc: `rw [decomp' x]` then `simp only [map_sum, map_smul]` |
| 114:34 | type mismatch | `decomp' w : ∑ … = w`, needed the other direction | no longer needed (restructured) |
| 117:23 | `rw [Finset.smul_sum]` finds no `?m • ∑ …` | same conv/rw fragility; moreover the final `simp only [smul_smul, …]` could not close the termwise goal (`(x j • r (e j)) • (w i • e i)` vs `(r (e j) * w i) • (x j • e i)`) | `rank_one_formula` rewritten as a plain `calc` with no `conv` and no `Finset.sum_comm`: expand `w` first (outer `i`), then `r x` (inner `j`), so both sides have the same index order; termwise step by `smul_eq_mul`, `← smul_assoc`, AC `simp only [mul_comm, mul_left_comm, mul_assoc]`, `mul_smul` |
| 156:35, 157:35, 158:35, 159:36 | unsolved `∑ i, ![…] i * ![…] i = c` | `norm_num` does not unfold `∑ i : Fin 3` | added `Fin.sum_univ_three` to the four `norm_num` calls (`readR_Z1`, `readR_Z2`, `readQ_Z1`, `readQ_Z2`) |

Left untouched (compiled on CI modulo the cascades): basis `rfl` facts, `decomp`, `decomp'`, `apply_decomp`, `sum_unit_apply`, `sum_unit_basis`, `rank_one_is_combination`, `coordRead_apply`.

## GLMS38W3.lean

| line | error | cause | fix |
|---|---|---|---|
| 61:45 | unsolved `∑ x₁, r x • (b.repr y) x₁ • b x₁ = ∑ j, (b.repr y) j • r x • b j` | `simp only [Finset.smul_sum, mul_smul, mul_comm]`: after `smul_sum` no `*` is present, so `mul_smul`/`mul_comm` are unused (linter said so); the two smuls `r x • (c • b j)` vs `c • (r x • b j)` are never swapped | `simp only [Finset.smul_sum, ← mul_smul, mul_comm]`: `← mul_smul` turns both into `(r x * c) • b j` / `(c * r x) • b j`, then `mul_comm` |

## UNFIXED
None left open; everything above is unverified until CI (no Lean in sandbox).
