# RB2 repairs — session 038, run 53132184924 (cee8cfc6)

LEAN-UNCHECKED: written without a toolchain. Files touched: `GLMProposed/GLMS38W09.lean`,
`GLMProposed/GLMJanW11.lean` (proof lines only; every statement unchanged, no formula theorem deleted).
`#print axioms` lines kept. New identifiers: `smul_smul`, `mul_comm`, `mul_left_comm`, `mul_assoc`,
`rfl`, `simp`, `first` — all `smul_*`/`mul_*` names already occur in repo .lean files.

## GLMS38W09 (13 errors → 3 causes)

1. **122:23 + 122:16** (`rank_one_formula`, step 4 of the calc): `smul_eq_mul x j (r (e j))` and the
   same two-argument use on line 124. In this Mathlib `smul_eq_mul` takes ONE explicit argument, so the
   second argument was applied as a function ("Function expected"), the `rw` failed, the goal
   `(x j • r (e j)) • w i • e i = (x j * r (e j)) • w i • e i` stayed open, and (error recovery) the
   rest of the calc was never checked. Fix: the whole step is now
   `simp only [smul_eq_mul, smul_smul, mul_comm, mul_left_comm, mul_assoc]` (signature-agnostic; the
   same normalisation the pre-683465a1 version used). Statement of the FORMULA kept.
2. **139:95** (`probeWord_B`): after `rw [smulRight_apply, probe_read_B]` the goal `-1 • h = -1 • h`
   is not closed by `rw`'s reducible-transparency `rfl` — the two sides are printed alike but are not
   syntactically identical (different elaboration of `-1`/`SMul` instance path on the two sides).
   Fix: appended `first | rfl | simp` (defeq closure first, normalisation second).
3. **163–166** (`readR_Z1/Z2`, `readQ_Z1/Z2`): `norm_num` evaluates `![…] 0` and `![…] 1` (simp
   lemmas) but not `![…] 2`; after cancelling the evaluated terms it left `![2,2,2] 2 = 0 ∨ …`
   (a `mul_eq_zero` disjunction). Fix: `rw [readR/readQ, coordRead_apply, Fin.sum_univ_three]`, then
   the index-2 facts by definitional equality (`show Z1 2 = 0 from rfl`, `show Z2 2 = 1 from rfl`,
   `show (![2,2,2] : Fin 3 → ℚ) 2 = 2 from rfl`, `show (![1,0,-1] : Fin 3 → ℚ) 2 = -1 from rfl`),
   then `norm_num [Z1]` / `norm_num [Z2]` for the rest.
   Residual risk: the four `rfl`s depend on kernel reduction of `Vector.cons` at a literal `Fin 3`
   index; if CI rejects them, replace each by `Matrix.cons_val_succ`-style lemmas or `decide`.

`matrix_units_generate`, `rank_one_is_combination`, `sum_unit_basis`, `sum_unit_apply` already compiled
(axioms clean in run14) and were not touched.

## GLMJanW11 (1 error)

- **180:38** (`coprime_of_jet_contrast_pow`): the local `have hQ : Q ^ m ≤ Q` shadowed the hypothesis
  `hQ : f ∈ Q ^ m`, so `hQ hQ` was ill-typed. Fix: local renamed `hQle` (two proof lines). Statements
  untouched (verified with `git diff`).

## Not verified
No Lean toolchain in the sandbox: none of this was compiled. `git diff` for the two files shows only
proof lines changed.
