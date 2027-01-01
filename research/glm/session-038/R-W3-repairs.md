# R-W3 repairs — GLMProposed/GLMS38W3.lean (session 038)

Status: LEAN-UNCHECKED locally (no toolchain in sandbox). Every edit was checked only against
the run 53125468338 log and by grep of repo `.lean` files. Needs a CI pass.

Note: the brief named the file `GLMProposed/GLMS38W03.lean`; the file that failed (and the only
one edited) is `GLMProposed/GLMS38W3.lean`. No other file was touched. No git writes.

The log has 7 error lines (the brief said 8), at 4 direct sites (22, 28, 32, 34) plus the
`Basis` site at 39, which caused the knock-on errors at 42 and 63.

## Per error: cause -> fix

| Line (old) | Cause | Fix |
|---|---|---|
| 22:50 | `hzero : ¬ ∃ i, r (cl (z i)) ≠ 0` was applied to `i` as if it were `∀ i`. | Added `push_neg at hzero` (gives `∀ i, r (cl (z i)) = 0`); `hzero i` is now well-typed. |
| 23 (not in log, hidden by the line-22 error) | `hle ⟨y, rfl⟩` relies on the anonymous constructor unfolding `∈ LinearMap.range`. | Replaced by `hle (LinearMap.mem_range_self cl y)`. |
| 32:71 | Side goal `r (w b) • 0 = 0`; `zero_smul` is the wrong direction (hence the "unused" warning). | `zero_smul` -> `smul_zero`. |
| 34:6 | After `Finset.sum_eq_single_of_mem` the right side is `(r (w j) • fun j_1 => …) j`, so no `if` is exposed to `if_pos rfl`. | Added `Pi.smul_apply` before `if_pos rfl`. |
| 28:85 | Goal `∑ i, F eᵢ * r (w i) = ∑ i, r (w i) * F eᵢ`; statement has `F eᵢ * r (w i)`, the rewrite yields the other order. | Added `mul_comm` to the final `simp only`. Statement untouched. |
| 39:67 | `Basis` is unknown in Mathlib v4.33.0-rc2; the name is `Module.Basis` (120 repo files use it). | `Basis (Fin k) ℚ E` -> `Module.Basis (Fin k) ℚ E`; `Basis.coord_apply` -> `Module.Basis.coord_apply`. Same constant, statement content unchanged. |
| 42:25, 63:14 | Consequences of the line-39 failure. | Gone once the statement elaborates. |

## Latent proof defects in W3-C (not reached by CI), fixed

These were found by reading; the CI never got there because the statement failed.

1. `hx`: `rw [← b.sum_repr x, map_sum]` rewrites every `x`, including the one inside `b.repr x i`
   on the right side, leaving `b.repr (∑ …) i` unsolved. Replaced by a two-step `calc`.
2. `key`: the original script rewrote `y` everywhere (also inside `b.repr y j`), never pushed the
   outer sum through the point application `(∑ j, G j) x` (needs `LinearMap.sum_apply`), and used
   `smul_smul`/`Finset.sum_smul` in the wrong direction. Rewritten as: `step1` (each inner sum at
   `x` equals `r x • b j`) plus a four-step `calc`. The statement of `key` is unchanged.
3. The closing `Submodule.sum_mem`/`smul_mem` argument was kept as is.

## Identifier check (all occur in repo `.lean` files other than this one)

push_neg 70, LinearMap.mem_ker.mpr 29, LinearMap.mem_range_self 18, smul_zero 84, if_pos 213,
if_neg 207, Pi.smul_apply 78, Finset.sum_apply 52, Finset.sum_eq_single_of_mem 12, map_sum 264,
map_smul 476, smul_eq_mul 254, mul_comm 219, Module.Basis 120, b.sum_repr 18, b.coord 50,
Module.Basis.coord_apply 5, LinearMap.sum_apply 45, LinearMap.smul_apply 83,
LinearMap.smulRight_apply 21, Finset.sum_smul 34, Finset.sum_congr 277, mul_smul 218,
Finset.smul_sum 49, LinearMap.ext 108, Submodule.sum_mem 111, Submodule.smul_mem 103.

No sorry/admit/native_decide/axiom/opaque/maxHeartbeats. The three `#print axioms` lines are kept.

## UNFIXED / residual risk

Nothing is knowingly left unfixed. Residual risks, all uncheckable without a compile:

- W3-C proof is new and uncompiled; the most fragile steps are the two `simp only` lines in
  `step1` and the third `calc` step (relying on `mul_smul` + `mul_comm` normalising both sides).
- W3-A/W3-B fixes are small and follow directly from the logged goals; lower risk.
- If `mul_comm` inside `simp only` proves unstable, the fallback is an explicit per-term
  `Finset.sum_congr` with `mul_comm` applied to named arguments.
