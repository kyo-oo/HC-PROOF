# R8-R02 — REPAIR RECEIPT — GSTFundamentalClassAboveWeightZero.lean

File: `/home/z/my-project/hc-repo/GSTFundamentalClassAboveWeightZero.lean` (1160 lines
after repair). RE-APPLIED verbatim after the sandbox rollback (repo re-cloned fresh at
0e53bfd; every edit below re-executed identically from the R8-R02 transcript).
Kernel error source: `strike-drops/CI-0e53bfd-VERDICT/GSTFundamentalClassAboveWeightZero.errors.txt`
(run 323 @ 0e53bfd, 26 errors). All 26 errors map to 5 root-cause classes below;
11 of the 26 were pure cascades of the other 15.

Laws verified (post-rollback re-run): ZERO `sorry`/`admit`/`native_decide`/`axiom`
in code (raw grep: only the honesty-ledger docstring :114-115, the `#print axioms`
receipt block :1075-1120, and the footer expectation :1158 — all prose/receipts,
corpus-standard); ZERO rc2-dead names (`Finset.singleton`,
`Ideal.eq_top_of_one_mem`, `AlgHom.toAlgHom`, `Eq.elim`, `MvPolynomial.funext`,
`Prime.not_isUnit`, `Fin.is_lt`, `Nat.le.elim` — all grep-empty). Statements
frozen in content: every edit is a parse repair, a parenthesization restoring
the already-intended statement, or the forced instance binder that the
dependency signatures demand (below).

## Root causes and fixes (dependency order)

### RC1 — Missing `[NeZero M]` instance binders (errors 205:22, 214:27, 215:22,
### 234:8, 241:27, 459:33, 551:9, 604:18 — 8 errors)

`finiteLineWorld (M : ℕ) [NeZero M]` (`GSTFiniteLineOverBase.lean:331`) demands the
instance, but 7 declarations mentioned `finiteLineWorld M` / its dependent types
without carrying the binder. Every downstream consumer already carries `[NeZero M]`,
so the binder was added in place (no hypothesis content added — NeZero M is implied
by every caller's context; no call-site text changes needed, instance resolution
picks it up). Seven sites:

* `lineComponentPoint` (now :204) — was 205:22.
* `lineClosedPointOnComponent` (now :213) — was 214:27/215:22.
* `lineIndexOfGeneric_lineComponentPoint` (now :222) — forced by the new
  `lineComponentPoint` signature.
* `lineClosedPointOnComponent_component` (now :230) — was 234:8 (the isDefEq
  TIMEOUT was the poisoned-binder elaboration of the anonymous Subtype
  constructor; with clean instances the proof term
  `lineClosedPointAt_component M (lineIndexOfGeneric M η)`
  (`GSTFiniteLinePointAlgebra.lean:1392-1395`) matches by pure delta/iota of the
  def body).
* `lineIndexOfGeneric_lineClosedPointOnComponent` (now :240) — was 241:27.
* `lineIndexOfGeneric_injective` (now :457) — was 459:33.
* `LineWorldPointBound` (now :550) — was 551:9. Its old poisoned saved body is
  also why `hbound x.1` at 604:18 reported "Function expected": the recovered
  error-body was not a pi type. With the clean def, `hbound x.1` unfolds
  (delta) to the `∀ x : (finiteLineWorld M).X, …` pi and applies; the rest of
  that branch (`rw [x.2]`, `ENat.natCast_le_natCast`, `omega`) is the twin of the
  CI-green finite-point/twelve-point branches (:670-673, :720-723).

### RC2 — `|>.2` pipe-projection parse trap (errors 385:34, 399:34 — parse kills)

`X.response (fun _ => ()) 1 |>.2 (Finsupp.single …)` parses as
`X.response … 1 |> (.2 (Finsupp.single …))` — the pipe swallows the next line's
application, and the theorem's `=` lands where `:=` belongs. Repaired by
parenthesized projection, restoring the intended statement verbatim
(`response` returns `(Sigma →ₗ A) × (Sigma →ₗ A)`, `GSTPersistentDFoldCore.lean:184-190`;
`.2` is the produced-cycle lattice, applied to the packet):

* `componentBirth_response_one` (now :384-385).
* `componentBirth_response_ne_zero` (now :398-399).

### RC3 — Unparenthesized `.2 (packet)` argument mis-elaboration
### (errors 413:8, 431:8)

`honestCycleClassOne M V A hspace ω ((P.response … 1).2 (Finsupp.single …))` was
intended (the LinearMap `.2` APPLIED to the packet FIRST, then fed to the class
map), but the source fed `.2` itself as the class-map argument, leaving the
packet as an over-application (the exact application-type-mismatch reported).
Added the parentheses around `((…response … 1).2 (Finsupp.single η 1))`:

* `componentBirth_responseClass_one` (now :412-414) — proof
  `rw [response_one_birth]; exact componentBirthClass …` now matches syntactically.
* `componentBirth_responseClass_apply` (now :430-432) — the `rfl` receipt now
  reduces: `responseClass = cl.comp (…response … 1).2`
  (`GSTPersistentDFoldCore.lean:228-230`), so LHS ≡ RHS by delta/iota/beta.

### RC4 — `simpa` blowup at the RationalSingularCohomology seam
### (errors 807:4, 810:4)

`fundamentalClassTransport`'s `map_add'`/`map_smul'` used
`simpa [map_add/map_smul] using (…).map_add …`. The simp pass unfolds into the
homology-of-cochains types behind `RationalSingularCohomology A' n`
(`abbrev`, `GSTGeometricRealizationStage2F.lean:96-99`) and starved the final
isDefEq, reporting the `RationalSingularCohomology A' (2*p)` vs
`singularCohomologyOf A'.space (2*p)` type-arg as a mismatch (the same defeq
succeeded at the `toFun` field — `singularCohomologyOf_eq` is `rfl` at
`GSTSingularCohomologyMaps.lean:79-80`). Shield-II repair — show-bridges for the
defeq mismatch, zero simp:

* `map_add'` (now :805-810): `show cohomologySpaceCastLinear h (cl (Z + W)) = …`,
  then `rw [LinearMap.map_add cl Z W]`, then
  `exact (cohomologySpaceCastLinear h).map_add (cl Z) (cl W)`.
* `map_smul'` (now :811-816): `show cohomologySpaceCastLinear h (cl (q • Z)) =
  q • …` (bridging the field's `RingHom.id ℚ q` by iota), then
  `rw [LinearMap.map_smul cl q Z]`, then
  `exact (cohomologySpaceCastLinear h).map_smul q (cl Z)`.

### RC5 — Stale trailing `rfl` after an auto-closing `rw` (error 1013:2)

In `lineWorldInterface_weight_one_born`, `rw [h1]` rewrites the record's
weight-`1` slot to the honest map and the goal sides become syntactically
identical, so `rw`'s own `rfl` pass closes it; the extra `rfl` was "No goals to
be solved". Deleted the trailing `rfl` (now :1014-1018).

### Cascade errors (all resolved by the root fixes above)

* 318:70 (`componentBirthClass` "unsolved goals" with a `sorry` metavariable in
  the displayed goal): the poisoned `lineClosedPointOnComponent` broke the
  atom-rewrite chain; with clean defs, `rw [componentBirthProgram_birth,
  honestCycleClassOne_atom … (lineClosedPointOnComponent M η),
  lineIndexOfGeneric_lineClosedPointOnComponent]` fires at all three links
  (atom: `GSTFiniteLineHonestHodgeData.lean:170-178`) and auto-`rfl` closes.
* 1023/1024/1032/1033/1037 "Unknown identifier" + 1076/1077/1085/1086/1090
  "Unknown constant" (`#check`/`#print axioms` of
  `lineClosedPointOnComponent_component`,
  `lineIndexOfGeneric_lineClosedPointOnComponent`, `componentBirth_response_one`,
  `componentBirth_response_ne_zero`, `lineIndexOfGeneric_injective`):
  the referenced declarations now elaborate and exist.

## New Mathlib names used by the repairs — pins

* `LinearMap.map_add (f : M₁ →ₗ[R] M₂) (x y : M₁) : f (x + y) = f x + f y` —
  pinned by the run-323 CI verdict itself (errors.txt:81-87 displays
  `LinearMap.map_add (cohomologySpaceCastLinear h) (cl Z) (cl W)` with exactly
  this type at the campaign pin 51e6992) and by CI-green corpus usage
  `GSTQuadricMiddlePairPart2.lean:196,218`
  (`rw [LinearMap.map_add, LinearMap.map_smul]`);
  corpus cites Mathlib `Algebra/Module/LinearMap/Defs.lean` (near :331).
* `LinearMap.map_smul (f : M₁ →ₗ[R] M₂) (c : R) (x : M₁) : f (c • x) = c • f x` —
  pinned by the run-323 CI verdict (errors.txt:89-96 displays
  `LinearMap.map_smul (cohomologySpaceCastLinear h) q (cl Z)`) and by
  CI-green corpus usage `GSTUniversalClosureHodgeSubsumption.lean:168`
  (`LinearMap.map_smul T c₁ v`); corpus cites
  `Algebra/Module/LinearMap/Defs.lean:336`
  (`GSTTwelvePointFoldWord.lean:1184`). NOTE: the on-disk pin cache
  `research/pin/mathlib-51e6992/` does not yet carry a `LinearMap/Defs.lean`
  extract (it is an on-demand F2 cache per its README); the CI-error display
  (the compiler at the exact pin resolving both names, arities and types) is
  the strongest pin available; recommend fetching the extract next wave.
* No other new external names: `ENat.natCast_le_natCast`, `Subtype.ext`,
  `map_zero`, `codimensionPointCycle_ne_zero`, `response_eval`,
  `Finsupp.linearCombination_single` are pre-existing in-file usages that were
  already CI-green in run 323.

## Statement-freeze accounting

No theorem's mathematical content changed. The only signature-level changes are
the seven `[NeZero M]` instance binders (RC1) — forced: without them the
statements cannot elaborate at all (`finiteLineWorld` demands the instance),
they add no hypothesis (every caller context already provides NeZero M, several
of the very theorems fixed already carried it for their other arguments), and
no downstream file consumes these constants (checked: all call sites are
in-file or `#check` receipts). RC2/RC3 restore the statements' intended parse
(the broken text did not elaborate at all); RC4/RC5 are proof-term repairs only.

## Residual risks (CI is the arbiter — no lake/lean toolchain exists in this sandbox)

1. RC4's show-bridges force the `RationalSingularCohomology A' (2*p) ≡
   singularCohomologyOf A'.space (2*p)` isDefEq once per field; the identical
   check already succeeded at the `toFun` field in run 323 (no error at :804),
   so it is expected to be green; if CI still flags it, the fallback is to
   route the field proofs through `singularCohomologyOf_eq`
   (`GSTSingularCohomologyMaps.lean:79-80`, `rfl`) as an explicit cast step.
2. `rw [h1]` in `lineWorldInterface_weight_one_born` closes by its built-in
   `rfl` pass (post-rewrite sides are syntactically identical); if CI prefers
   an explicit terminator, fold the `h1` rewrite into the `show` instead.
3. RC1 binder additions change the `#check`-printed signatures of seven
   constants; the module's own receipts block is the only external observer.
4. `ENat.natCast_le_natCast` + `omega` in the line-world dead-weight branch is
   the exact twin of the two CI-green branches (:670-673, :720-723) — low risk.

Expected axiom set of every receipt: `[propext, Classical.choice, Quot.sound]`
(module footer, unchanged).
