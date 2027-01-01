# W08 — Preselected bank cannot pay outside its span; status of the degenerate record; repairs of GLMW52/GLMW62  (GLM session 037)

## Assignment
Boss task A.8 (challenge tasks 3–7: hidden preselected cycles / matched columns): prove the fixed-bank lemma
(Mathlib-only Lean), audit Fact F4 (zero record satisfies the spine laws; literal `∀ inp, GSTHypothesis …` false),
and repair the CI-red refutations `GLMProposed/GLMW52.lean`, `GLMProposed/GLMW62.lean`. Files:
`GLMProposed/GLMS37W08.lean` (new), `GLMProposed/GLMW52.lean`, `GLMProposed/GLMW62.lean` (repaired).

## Answer in one sentence
A bank fixed before the detector is seen answers every detector of `α` iff `α ∈ span ℚ (cl '' s)` (so a Hodge class
outside the span of the bank's classes is served by none of its cycles — fixed_bank_iff, fixed_bank_cannot_pay);
the record type `ClassicalG0Inputs` does NOT exclude the zero cycle-class datum, so the literal
`∀ inp, GSTHypothesis (canonicalGenuineFamilyOf inp)` is refuted modulo the CI re-run of the repaired last step.
Labels: Part 1 `ABSTRACT-LEAN-UNCHECKED`; Part 2 record + `rfl` PROVED-CI (GLMW62 log 18018-18024), refutation
`LEAN-UNCHECKED` (repaired) and `REDUCED` to the owner's `noOrbitLawForZeroCycleClass`; Part 3 `LEAN-UNCHECKED`.

## Exact statements relied on (file:line, quoted)
* `GSTCanonicalGenuineFamily.lean:211` `analytification : ∀ (V : SmoothProjectiveComplexScheme), AnalytificationData V`
  `:230-231` `hodgeBigrading : ∀ (V …) (p : Nat), HodgeBigrading (RationalSingularCohomology (analytification V) (2 * p)) (2 * p)`
  `:252-254` `cycleClass : ∀ (V …) (p : Nat), codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology (analytification V) (2 * p)`
  `:282-284` `spine : ∀ (V …), GeometricCycleClassSpine V (canonicalGenuineHodgeDataOf analytification hodgeBigrading cycleClass V)`
* `GSTCanonicalGenuineFamily.lean:248-251` "The zero map is refuted as a G0 candidate by
  `GSTDegenerateFamilyRefutation.noOrbitLawForZeroCycleClass` (quarantined module — wrong target, untouched; …)".
* `GSTClassicalHodgeGeometricCycleClassSpine.lean:60-62` `structure GeometricCycleClassSpine (V) (H) where`; fields
  `:64-66 algebraic_is_hodge`, `:69-71 pushforward_naturality`, `:75-77 principalCutPair`, `:81-84 principalCutPair_native`,
  `:87-92 principalCut_hodge`; `:162-165` `noncomputable def zeroCycleClassSpine (H : HodgeBigradedBettiData V) : GeometricCycleClassSpine V (GSTClassicalHodgeStage2GSemanticRigidity.zeroCycleClassData H)`.
* `GSTHodgeProofScope.lean:14-18` `theorem noOrbitLawForZeroCycleClass {V} (H : HodgeBigradedBettiData V) (p : ℕ) (a : RationalSingularCohomology H.analytification (2 * p)) (ha : a ∈ rationalHodgeSubspace (H.hodgeBigrading p)) (hne : a ≠ 0) : ¬ NativeGSTSingleFoldOrbitLaw V (zeroCycleClassData H)`.
* `GSTDegenerateFamilyRefutation.lean:240-247` `not_GSTHypothesis_of_zeroCycleClass_at_live_world (data) (V) (hzero : zeroCycleClassData (data V) = data V) (p) (a) (ha) (hne) : ¬ GSTHypothesis data`.
* `GSTUniversalGenuineClosure.lean:387-391` `theorem universal_GSTHypothesis_of_inputs (inp : ClassicalG0Inputs) (hC1 : canonical_fiber_finiteness inp) (hC2 : canonical_live_chart_discharge inp) : GSTHypothesis (canonicalGenuineFamilyOf inp)`.

## Result
### Part 1 — the fixed-bank lemma (`GLMS37W08.lean`, Mathlib only)
`variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]`
```lean
theorem fixed_bank_iff (cl : C →ₗ[ℚ] F) (s : Set C) (α : F) :
    (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c ∈ s, q (cl c) ≠ 0) ↔ α ∈ Submodule.span ℚ (cl '' s)
theorem fixed_bank_cannot_pay (cl) (s) (α) (hα : α ∉ Submodule.span ℚ (cl '' s)) :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ c ∈ s, q (cl c) = 0
theorem fixed_bank_meets_target_iff (cl) (s) (α) : FixedBankAccepts cl s α ↔ α ∈ Submodule.span ℚ (cl '' s)
```
plus `fixed_bank_iff_finset` (bank `s : Finset C`, span of `cl '' (↑s : Set C)`), `fixed_bank_answers_force_mem_span`,
`fixed_bank_misses_hodge_class` (a Hodge subspace `D` with `¬ D ≤ span ℚ (cl '' s)` contains a class `α` and a detector
`q` with `q α ≠ 0`, `q (cl c) = 0` for all `c ∈ s`). `FixedBankAccepts cl s α := ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c ∈ s, q (cl c) ≠ 0`
is the BRIEF §3 F1 acceptance target with the answers restricted to the preselected bank `s`.
Proof. ⇐: if `∀ c ∈ s, q (cl c) = 0` then `span ℚ (cl '' s) ≤ ker q` (`Submodule.span_le.mpr`), so `α ∈ span` forces `q α = 0`
(`LinearMap.mem_ker`). ⇒: contrapositive; for `α ∉ span ℚ (cl '' s)` the repo-verified separator
`Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance` (usages `GSTRelativeGramTrace.lean:103`, `GSTNativeComplexAxisContact.lean:34`)
gives `q` with `q α ≠ 0` and `(span ℚ (cl '' s)).map q = ⊥`, hence `q (cl c) = 0` for `c ∈ s` (`Submodule.mem_map_of_mem`, `Submodule.mem_bot`).
No finiteness of the bank is used (the separator needs only the ℚ-vector-space structure); the `Finset` form follows.
Reading for A.8: a construction whose answer to every detector is drawn from a bank chosen before `q` is seen is exactly a
"matched-column" construction: it can only ever deliver classes in the span of the bank, so by F1 it is the rational Hodge
statement at the chart whenever the Hodge fibre is not inside that span — and outside that span it delivers nothing (OBSTRUCTED
for such `α`; the detector of `fixed_bank_cannot_pay` is the witness).

### Part 2 — audit of Fact F4
(a) A record `inp : ClassicalG0Inputs` must satisfy exactly four fields (quoted above): G0-A `analytification`, G0-B
`hodgeBigrading`, G0-C `cycleClass`, G0-D `spine` — the last for the datum `canonicalGenuineHodgeDataOf` of the first three.
(b) Yes. `zeroCycleClassSpine H` provides all five fields of `GeometricCycleClassSpine` for the datum
`zeroCycleClassData H` (analytification and bigrading of `H`, cycle class `0`):
`algebraic_is_hodge` :166-168 (`intro p Z; exact Submodule.zero_mem _`); `pushforward_naturality` :169-172
(`cohomologyPushforward := 0`, `naturality := by intro Z; rfl`); `principalCutPair` :173-177
(`cycleOperator := successorNativeOperator V p`, `cohomologyOperator := 0`, `cycleClass_natural := by intro Z; rfl`);
`principalCutPair_native` :178 (`by intro p; rfl`); `principalCut_hodge` :179-181 (`exact Submodule.zero_mem _`).
For a record whose `cycleClass` is the literal `fun _ _ => 0`, `zeroCycleClassData (canonicalGenuineFamilyOf inp V)` is
definitionally `canonicalGenuineFamilyOf inp V` (structure eta + projection of `0`; GLMW62's `rfl` theorem
`glmZeroInputs_zeroCycleClassData` was accepted by CI with axioms `[propext, Classical.choice, Quot.sound]`, log lines 18019-18024),
so `fun V => zeroCycleClassSpine (… V)` has exactly the G0-D field type.
(c) None. No field of `ClassicalG0Inputs` is non-vacuity, faithfulness or nonvanishing of `cycleClass`. The docstring
`:248-251` cites a refutation of the zero map, but that theorem is a statement that the orbit LAW fails for the zero datum
whenever a nonzero Hodge class exists — it is not a type-level exclusion (and it lives in `GSTHodgeProofScope.lean:14-21`,
not in `GSTDegenerateFamilyRefutation`, which only invokes it at `:252`). CI itself accepted `GLMW62.glmZeroInputs : ClassicalG0Inputs`
(GLMW62 log line 18018).
(d) Yes — the literal `∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)` is refuted: `glmZeroInputs`
(honest analytification `g0A_analytification_unconditional`, stash bigrading, zero cycle class, zero spine) is a record, and at
every world with nonempty analytification its family is its own zero-cycle-class erasure carrying the nonzero weight-0 Hodge class
`arbitraryFundamentalClass V A` (`mem_weight_zero_fiber`, `arbitraryFundamentalClass_ne_zero`), so the owner's engine
`not_GSTHypothesis_of_zeroCycleClass_at_live_world` applies. Status: record and `rfl` PROVED-CI (GLMW62 log 18018-18024, run of
`verify-glm-proposed-repo`); the concluding theorem timed out in CI and is repaired below → `LEAN-UNCHECKED` until CI.
What `noOrbitLawForZeroCycleClass` proves exactly (`GSTHodgeProofScope.lean:14-21`): for every `V`, `H`, `p`, and
`a : RationalSingularCohomology H.analytification (2 * p)` with `a ∈ rationalHodgeSubspace (H.hodgeBigrading p)` and `a ≠ 0`,
`¬ NativeGSTSingleFoldOrbitLaw V (zeroCycleClassData H)`. Proof: `intro h; obtain ⟨Z, hZ⟩ := (closeAt h).1 p a ha;
exact (nonzero_hodge_not_in_zeroCycleClass_range H p a hne) ⟨Z, hZ⟩` — the orbit law would close `a` by a genuine cycle whose
class under the zero map is `a`, impossible since no nonzero Hodge class lies in the zero map's range. It says nothing about
`GSTHypothesis` for records with a nonzero cycle class, and nothing about the record type.

### Part 3 — repairs (statements of the two repo-typed refutations unchanged; verified by diff against `git show HEAD`)
Root cause of both deterministic `whnf` timeouts (4 000 000 heartbeats): the Hodge datum was passed as `_`
(`noOrbitLawForZeroCycleClass _ 0 …`; `mem_weight_zero_fiber V _ …`). While `?H` was unassigned, the type of the class argument
`RationalSingularCohomology ?H.analytification _ =?= RationalSingularCohomology A _` is stuck, and the unifier falls back to
unfolding the abbreviation `RationalSingularCohomology` (`GSTGeometricRealizationStage2F.lean:96`). The corpus's green twin
(`GSTDegenerateFamilyRefutation.lean:262-265`) passes every datum explicitly. Fix: pass `(canonicalGenuineFamilyOf X V)` explicitly.
`GLMW52.lean` (CI errors at 64, 87, 103, 119, 156, 171, 202, 228, 280, 282, 299):
1. :64 `AbstractSpineLaws` is a `Prop`-valued structure but carried data (`∀ p, GradedPair …`): laws 3–4 are now
   `principalCutPair : ∀ p, ∃ T : GradedPair cl p (p+1), T.cycleOperator = succ p` and law 5 the existential statement about
   such a native pair (same proposition as the five laws; field `principalCutPair_native` merged). Theorem statements unchanged.
   (Necessary deviation: the HEAD version is not a legal Lean declaration.)
2. :103 `Submodule.mem_bot.mp` → argument through `LinearMap.mem_range.mp` + `zeroCycleClassMap_apply`.
3. :119 `Submodule.liftQ_apply` did not match (`f.ker.mkQ`) → `rfl` after the two rewrites.
4. :156/:171 `exists_extension_of_kernel_stable` required equal codomains but is used with `H p`, `H (p+1)` → generalised to
   `{Cp Hp Hq}` (helper only; its statement is the natural generalisation, conclusion `∃ P : Hp →ₗ[ℚ] Hq`).
5. `LinearMap.range_projection` (unverified, absent from Mathlib) → `Submodule.range_projection` (docs: `LinearMap.range (p.projection q hpq) = p`);
   `Submodule.projection`, `projection_apply_of_mem_left` confirmed on mathlib4_docs (Projection.html); last bullet now `intro alpha _`.
6. :280 docstring was attached to a `set_option … in` line (parse error, forbidden option) → removed; §B passes the datum explicitly.
`GLMW62.lean` (errors at 86, 88, 102): same option-line removal; `mem_weight_zero_fiber V (canonicalGenuineFamilyOf glmZeroInputs V) …`
instead of `_`; everything else unchanged (its `glmZeroInputs`, `glmZeroInputs_zeroCycleClassData` and `glm_not_forall_inputs`
were already accepted by the CI elaborator). No error was left unfixed; all remaining uncertainty is the untested whnf diagnosis
(no toolchain here) — if CI still times out, the fallback is to route the final step through a lemma stated for a VARIABLE record
`inp` with hypothesis `∀ V, zeroCycleClassData (canonicalGenuineFamilyOf inp V) = canonicalGenuineFamilyOf inp V`.

## Lean files
* `GLMProposed/GLMS37W08.lean` (115 lines): `fixed_bank_iff`, `fixed_bank_iff_finset`, `FixedBankAccepts`, `fixed_bank_meets_target_iff`,
  `fixed_bank_cannot_pay`, `fixed_bank_answers_force_mem_span`, `fixed_bank_misses_hodge_class`; `#print axioms` for each. Label ABSTRACT-LEAN-UNCHECKED.
* `GLMProposed/GLMW52.lean`, `GLMProposed/GLMW62.lean`: repaired, no forbidden token in code, no placeholder. Label LEAN-UNCHECKED (pending CI).

## Places that supply the wanted cycle under another name
none found beyond the fixed-bank reading: `GSTG0CArbitraryWorld.lean:201-202` `arbitraryFundamentalClass V A := arbitraryCycleClassZero V A (codimensionZeroFundamentalCycle V)`
supplies one weight-0 cycle class per nonempty world (a bank of size one at `p = 0`); `canonical_live_chart_discharge`
(`GSTUniversalGenuineClosure.lean:277-289`) NAMES the wanted cycle (`∃ Z : codimensionCycles V.X p, … cycleClass p Z ∈ rationalHodgeSubspace … ∧ ∀ x ∈ Hodge, ∃ r : ℚ, x = r • cycleClass p Z`) as a hypothesis.

## Slice audit — the degenerate record
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTCanonicalGenuineFamily.lean | 189-284 | record type `ClassicalG0Inputs` | carries the target's quantifier | no field excludes zero cycle class; docstring :248-251 misattributes `noOrbitLawForZeroCycleClass` |
| GSTClassicalHodgeGeometricCycleClassSpine.lean | 60-92, 162-181 | spine interface + zero spine | G0-D | zero spine satisfies all five laws (owner's own remark :152-158) |
| GSTHodgeProofScope.lean | 14-21 | negative control | kills orbit law at zero datum | none |
| GSTUniversalGenuineClosure.lean | 277-289, 387-391 | `canonical_live_chart_discharge`, `universal_GSTHypothesis_of_inputs` | owner's conditional route to the target | hypothesis needed to exclude degenerate records |

## What remains
The hypothesis any theorem concluding `GSTHypothesis (canonicalGenuineFamilyOf inp)` for a record `inp` must carry, so that it is
false at the zero record — the owner's form, `GSTUniversalGenuineClosure.lean:277-289`:
```lean
def canonical_live_chart_discharge (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
    (∃ Z : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p),
        x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
        ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p
```
together with `hC1 : canonical_fiber_finiteness inp` (`:237`). At the zero record the first disjunct fails at every chart with
nonzero Hodge fibre (it asks for one genuine class generating every Hodge class, and `x = r • 0` fails for `x ≠ 0`), so the
hypothesis can exclude the zero record only through `LiveCapacityChart V (data V) p` (`:194-210`: negligible worlds, recurrent labels,
a fold in the span of Hodge-compatible correspondences). OPEN (not audited here): whether `LiveCapacityChart` is false at the zero
record; if it is not, `universal_GSTHypothesis_of_inputs` together with the refutation above shows `canonical_live_chart_discharge`
is not provable for arbitrary `inp`, which is the intended reading. Surviving statement with every quantifier:
`¬ ∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)` — record PROVED-CI, final step LEAN-UNCHECKED pending CI.
For A.8: `∀ (F C) [ℚ-vector spaces] (cl : C →ₗ[ℚ] F) (s : Set C) (α : F), α ∉ span ℚ (cl '' s) → ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ c ∈ s, q (cl c) = 0`
(ABSTRACT-LEAN-UNCHECKED). No construction for arbitrary original `X` of a bank whose span contains a Hodge class outside it — OPEN.
