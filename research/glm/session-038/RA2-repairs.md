# RA2 repairs — session 038, W01 + W06 (run 53132184924, commit cee8cfc6)

STATUS: **LEAN-UNCHECKED** (no toolchain in this sandbox; every fix is by reading the CI
goal states). Needs CI. Files edited: `GLMProposed/GLMS38W01.lean`, `GLMProposed/GLMS38W06.lean` only.

## Root cause (both files)

`structure Deliverable … : Type*` — field `W : RealizedCorrespondenceWord V H p` lives in
`Type 1` (log: "universe level 2") but a structure declared with `Type*` gets a FRESH universe
`u`, which Lean cannot see is ≥ 1 ("not less than or equal to … `u_1 + 1`"). The structure
never existed, so every reference to `Deliverable`, `Deliverable.onRange`, `h.B`, `h.r`, `h.W`,
`h.hc`, `h.hrB` failed downstream.

DECISION APPLIED (both files): structure dropped. Plain definitions with explicit quantifiers:

* `PointIdentity V H p r c W : Prop` — the point identity of ONE read and ONE word.
* `DeliverableFor V H p B c r W : Prop` — `r (cl B) ≠ 0 ∧ PointIdentity V H p r c W` (BOSS's order:
  fix `B`, `c`, then one read and one word).
* `DeliverableHolds V H p : Prop` — `∀ B c, cl B ≠ 0 → cl c ≠ 0 → cl c ∈ Hodge → ∃ r W, DeliverableFor …`
  (the typed target, same content as the old `Nonempty (Deliverable …)`).

## GLMS38W01 — 6 errors

| # | Log | Error | Cause | Fix |
|---|-----|-------|-------|-----|
| 1 | 46:2 | Invalid universe level for field `W` | root cause | structure removed; `PointIdentity` / `DeliverableFor` / `DeliverableHolds` defs |
| 2 | 55:12 | Unknown identifier `Deliverable` | cascade of #1 | `DeliverableHolds` is now the quantifier proposition |
| 3 | 134:21 | Function expected at `Deliverable` | cascade of #1 | `onRange` → `theorem on_range (r c W) (hpoint : PointIdentity V H p r c W) (Z)`, same statement, term proof `realizedWord_point_identity_extends r c W hpoint Z` |
| 4 | 142:38 | Function expected at `Deliverable` | cascade of #1 | `cohomologyOutput_ne_zero` now takes explicit `B c r W` + `h : DeliverableFor V H p B c r W` (see deviation) |
| 5 | 143:74 | unsolved goals `… ≠ 0` | cascade: `h : sorry` made `rw [h.onRange h.B]` fail | proof body kept, `h.hrB` → `h.1`, `h.onRange h.B` → `on_range r c W h.2 B`, `h.hc` → explicit `hc` |
| 6 | 158:14 | Unknown constant `Deliverable.onRange` | cascade of #1 | `#print axioms on_range`, `#print axioms cohomologyOutput_ne_zero` |

`point_identity_extends`, `realizedWord_point_identity_extends`, `pointCycles_span`,
`points_span_top` are unchanged (they were green in the log). `#print axioms` kept for all 6 theorems.

## GLMS38W06 — 8 errors

| # | Log | Error | Cause | Fix |
|---|-----|-------|-------|-----|
| 1 | 103:68 | `rw [LinearMap.smul_apply]` did not find `(a • f) x` | instance mismatch between the goal's `•` (elaborated by `change`) and the lemma pattern — real error, made `word_eval_of_letters` and `pointIdentityToWord_of_letters` depend on `sorryAx` | `change` now states the cons goal with the scalar applied AFTER the operator (`q a • (op (cl pt x))`, definitionally equal to `(q a • op) (cl pt x)` by `rfl`, which `change` verifies); `LinearMap.smul_apply` removed from the `rw` list (now `operatorPair_cohomology, ha, ih x, List.sum_cons`) |
| 2 | 166:2 | Invalid universe level for field `W` | root cause | same three defs as W01 |
| 3 | 175:12 | Unknown identifier `Deliverable` | cascade | `DeliverableHolds` quantifier proposition |
| 4 | 191:10 | Function expected at `Deliverable` | cascade | assembly theorem: `theorem exists_deliverable_of_pointIdentityToWord (hP : PointIdentityToWord V H p) : DeliverableHolds V H p` (same content: for all `B c` with the three hypotheses); proof `intro B c hB hc hcHodge; obtain ⟨r, hr⟩ := exists_read_of_ne_zero hB; obtain ⟨W, hW⟩ := hP r c hcHodge; exact ⟨r, W, hr, hW⟩` |
| 5 | 260:21 | Function expected at `Deliverable` | cascade | `on_range (r c W) (hpoint) (Z)` via W06's own `point_identity_extends` |
| 6 | 266:38 | Function expected at `Deliverable` | cascade | `cohomologyOutput_ne_zero (B c r W) (hc) (h)` as in W01 |
| 7 | 267:74 | unsolved goals | cascade (`h : sorry`) | proof body kept with `h.1` / `h.2` / explicit `hc` |
| 8 | 290:14 | Unknown constant `GLMS38W06.Deliverable.onRange` | cascade | `#print axioms GLMS38W06.on_range`, `…cohomologyOutput_ne_zero` |

`#print axioms` kept for all 12 theorems. The header comment was updated (it named `Deliverable`).

## Deviation from the brief (needs attention)

The brief sketched `cohomologyOutput_ne_zero (B c r W) (h : DeliverableFor V H p B c r W) : … (cl B) ≠ 0`.
That statement is **false as written**: take `c = 0`, `W = []`, any `r` with `r (cl B) ≠ 0` —
`DeliverableFor` holds (the point identity reads `0 = 0`) but the output is `0`. The old structure
carried the field `hc : cl c ≠ 0`, and the old proof used `h.hc`. To keep the SAME mathematical
content the theorem keeps `hc` as an explicit hypothesis:
`cohomologyOutput_ne_zero (B c r W) (hc : H.cycleClass p c ≠ 0) (h : DeliverableFor V H p B c r W)`.
`DeliverableHolds` already supplies `cl c ≠ 0` for every delivered pair, so nothing is lost.

## Compliance

* No `sorry` / `admit` / `native_decide` / `axiom` / `opaque` / `set_option maxHeartbeats` (grep).
* No new Mathlib identifiers were introduced: `LinearMap.smul_apply` was REMOVED; all remaining
  tactic-lemma names (`smul_smul`, `inv_mul_cancel₀`, `one_smul`, `smul_zero`, `List.map_cons`,
  `List.sum_cons`, `operatorPair_cohomology`) were already in the files.
* `Submodule.mem_top` does not occur in either file; every "Function expected at" error was the
  `Deliverable` cascade, none was a `mem_top` issue.
* No git writes, no sub-agents, no other files touched.

## Residual risk for CI

Only item W06-1 (`change` with the scalar applied after the operator) is a non-trivial new
defeq check; it is the equation `LinearMap.smul_apply` proves by `rfl`. Everything else is
renamed hypotheses of proofs whose tactic scripts were already present.
