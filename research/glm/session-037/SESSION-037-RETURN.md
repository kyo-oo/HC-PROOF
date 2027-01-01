# GLM Session 037 — return to BOSS (Universal GST, original-X geometry)

Branch `glm53/universal-gst-word` (GLM's own work branch; fast-forward pushes only, no force,
no merge into any other branch). Worker brief: `BRIEF.md`; launch record: `LEDGER.md`; per-task
reports: `W01`–`W40` in this directory. Base SHAs at session start, compared with live heads
(no newer work on them at 08:00 UTC): integration/gst-hodge-proof-spine `8fd49970a66e` (BOSS
named `ed3f1f9f`; the branch had moved on, the newer head was merged into the GLM branch
before this session), research/gst-astra-projection `c4c5875a26d4` (BOSS named `c4196a3b`),
research/gst-s-field-dot `81f242d3426a`, glm53/classical-frontier `1f0f9524b53b`,
glm53/hodge-clean-integration `6ebb2cae660a`.

Honesty labels are those of `BRIEF.md` §4. `PROVED-CI` means: the exact file on the named
commit was elaborated by GitHub Actions and `#print axioms` shows only
`[propext, Classical.choice, Quot.sound]`.

## 1. The target, exactly (owner Lean, unchanged)

```lean
-- GSTHodgeProofSpine.lean
def GSTHypothesis (data : HodgeDataFamily) : Prop := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)
-- GSTHodgeSingleHypothesisOrbitCore.lean:29-34
def NativeGSTSingleFoldOrbitLaw V H := ∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
  C.IsKrylovCyclic            -- span ℚ (range C.hodgeOrbit) = ⊤ on ClassicalHodgeFiber V H p
-- GSTCanonicalGenuineFamily.lean
def canonicalGenuineFamilyOf (inp : ClassicalG0Inputs) : HodgeDataFamily
theorem universal_GSTHypothesis_of_inputs (inp) (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp) : GSTHypothesis (canonicalGenuineFamilyOf inp)
```

Nothing above was edited. No owner statement, definition or target is changed by this session.

## 2. What is proved (kernel-checked on GitHub Actions)

### K1. The acceptance target at a chart IS the rational Hodge statement (repo-typed)

```lean
-- GLMProposed/GLMJanAcceptance.lean:67-71, :76-77
def AcceptanceTarget (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ α : RationalSingularCohomology H.analytification (2 * p),
    α ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
        q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0

theorem acceptanceTarget_iff_chartHodgeStatement (H : HodgeBigradedBettiData V) (p : ℕ) :
    AcceptanceTarget V H p ↔ ChartHodgeStatement V H p
theorem acceptanceTarget_of_GSTHypothesis {data : HodgeDataFamily} (p : ℕ)
    (h : GSTHypothesis data) : AcceptanceTarget V (data V) p
theorem hodge_of_GSTHypothesis_canonical (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp)) (W : SmoothProjectiveComplexScheme) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp W)
```

Proof of `←`: if `cl Z = α` then `q (cl Z) = q α ≠ 0`. Proof of `→` (contraposition): if
`α ∉ range cl`, Mathlib's `Submodule.exists_dual_map_eq_bot_of_notMem` (the owner's own call
shape, `GSTRelativeGramTrace.lean:102-109`) gives `q` with `q α ≠ 0` and
`(range cl).map q = ⊥`; every `q (cl Z)` lies in that image, hence is `0`. The abstract twin
with the named lemmas is `GLMProposed/GLMS37W02.lean`
(`exists_detector_of_notMem_range`, `acceptance_iff_hodge_slice`, `acceptance_iff_blind_detectors`).
W40 re-derived both directions on paper and confirmed the quantifier order `∀α → α∈U → ∀q →
qα≠0 → ∃Z` against the work order.

### K2. The literal universal statement is FALSE (repo-typed)

```lean
-- GLMProposed/GLMW62.lean:50-53, :106-108
noncomputable def glmZeroInputs : ClassicalG0Inputs := … cycleClass := fun _ _ => 0 …
theorem glm_not_forall_inputs :
    ¬ ∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)
```

`ClassicalG0Inputs` accepts the zero cycle-class map because the spine laws hold for it
(owner `zeroCycleClassSpine`, `GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`);
at the chart `twelvePointWorld`, grade 0, the Hodge fibre is `H⁰ ≠ 0` while every orbit is
`{0}`, so no certificate is cyclic. `GLMW52.lean` proves the abstract form
(`not_hodge_le_range_zeroCycleClassMap`: a nonzero Hodge fibre is never below the range of the
zero map). W40's caveat, kept: this refutes only the unguarded `∀ inp` form; the owner's own
theorem carries `hC1`, `hC2` precisely to exclude such records, and nothing here says a
genuine record fails.

### K3. One word is strictly stronger than one cycle per target (`GLMSingleWord.lean`, repo root)

```lean
theorem witness_not_cyclic (c a b : ℚ) (z : Wit) : …      -- every (word, seed) honest, no word cyclic
theorem witness_no_push : …                                 -- the Quanta-Flux push fails there
theorem finrank_le_two_of_cyclic_smulRight [FiniteDimensional ℚ F] (f : F →ₗ[ℚ] ℚ) (β : F) : …
```

Re-verified green in every run of this session (`verify-glm-universal`). The owner's Round-5
ruling word `smulRight f β` is cyclic only on fibres of rank ≤ 2.

### K4. Session laws that are kernel-checked (Mathlib-only, `import Mathlib`)

| module | content (one line) | label |
|---|---|---|
| `GLMS37W03` | a family pays the target at `α` iff `α ∈ span ℚ (classes of the family)`; graded form | PROVED-CI, HODGE-STRENGTH |
| `GLMS37W04` | nested degree banks: "every Hodge class is a combination of one bank's cycles" ⇔ chart Hodge statement | PROVED-CI, HODGE-STRENGTH |
| `GLMS37W05` | selection law for chosen factors | PROVED-CI |
| `GLMS37W06` | DOT's nonreduced-length weight `w_{p,c,l}` and sign law | PROVED-CI |
| `GLMS37W07` | signed push: a detector killing the residual components reads one product | PROVED-CI |
| `GLMS37W08` | `fixed_bank_iff`: a bank fixed before `q` answers every detector of `α` iff `α ∈ span (cl '' bank)` | PROVED-CI |
| `GLMS37W09` | an ample (split) carrier is blind to every detector | PROVED-CI |
| `GLMS37W15` | exceptional transport: visible iff the existing cycle is visible | PROVED-CI |
| `GLMS37W17` | the native pivot trap law | PROVED-CI |
| `GLMS37W19` | lower-grade descent is an equivalence under the lower-grade Hodge statement | PROVED-CI |
| `GLMS37W21` | rank-one realisation needs a supplied source and probe | PROVED-CI |
| `GLMS37W24` | `point_gap`: point agreement constrains an operator only on `range cl`; the extension is free data | PROVED-CI |
| `GLMS37W25` | moving law (abstract form) | PROVED-CI |
| `GLMS37W29` | `nonsplit_contact_zero`: the Galois symmetry forces the contact of every base-defined line to `0` | PROVED-CI |
| `GLMS37W38` | telescope debt: `extinction_iff_blind` | PROVED-CI |
| `GLMJanW14` | superincreasing decoding — four GLM statements CORRECTED (§5) | PROVED-CI (corrected) |

Also green on `16ace236` (same kind, one line each): `GLMS37W11` (DOT's arithmetic bound
`(d+p)/(e+p) ≥ 7/4`, `(7/4)^p > p+1`), `W13` (`2^p − 2` rescales a supplied class only),
`W18` (definite/nondegenerate pairing probes, Gram read injective), `W20` (radical obstruction
to pairing probes), `W22` (pair signal = `det ≠ 0` of the reading matrix), `W23` (commutator
escape law), `W26` (anti-restriction extension law), `W28` (sign-free transfer), `W30`
(cokernel law, `target_sensitive`), `W31` (trace transport: a read component, never a read
total), `W32` (`cyclic_word_pays`: an honest cyclic word is never blind), `W33` (orbit law
iff trivial fibre or live cyclic certificate), `W34` (`cyclic_of_rank_one`).

All of these are reduction laws: each says that a named construction pays the target only by
supplying exactly the Hodge statement. None constructs a cycle on arbitrary `X`.

## 3. Native construction on the original X — the honest answer

**None was obtained in this session.** BOSS's priority ("a real acquisition theorem over more
reductions") is not met. Scope of this statement, corrected on BOSS's instruction: the forty
derivations each STOP at a named missing input (a visible seed, honest letters, a supplied bank,
a supplied blow-up or pushforward); that shows where the work stops. The zero record refutes only
the unguarded `∀ inp` quantifier. NEITHER settles the genuine family: whether a complementary
read and a realized word exist on the canonical family with genuine G0 data is open and is the
object of session 038 (`research/glm/session-038/`). The witnesses below are the exact stopping
points, not impossibility proofs.

* **Universal breaker (W32, W08, K2).** Any construction whose supplied cycles lie in a set
  `S` with `S.map q = ⊥` is invisible to `q`. The zero cycle-class record is such a set for
  every detector; the separating detector of `GLMS37W08.fixed_bank_cannot_pay` is DOT's `q`.
* **Non-degenerate breaker (W32, paper).** `X = P¹×P¹`, `p = 1`, `α = H − V`,
  `q = ⟨α, ·⟩` (`q(H) = −1`, `q(V) = 1`); the bank of all (1,1)-curves (graphs of
  automorphisms) consists of classes `H + V`, each read as `0`, although the family sweeps
  `X` and supplies every local contact. Only signed fibre differences are read.
* **The strongest positive law (W35, `GLMS37W35.lean`, `cyclic_of_shift_supply`).**

  ```lean
  theorem cyclic_of_shift_supply (hα : ∀ i j, e i (α j) = if i = j then 1 else 0)
      (U : Submodule ℚ F) (hU : Submodule.span ℚ (Set.range α) = U)
      {z : F} (hz : z ∈ U) (h0 : e 0 z ≠ 0) :
      Submodule.span ℚ (Set.range (fun n : ℕ => (shiftWord α e ^ n) z)) = U
  ```

  A single word `1 + S` with `S x = Σᵢ eᵢ x • α_{i+1}` is cyclic from any seed read by `e₀`.
  W40's audit: the hypotheses are (i) letters built from a BASIS of the Hodge fibre and (ii) a
  visible seed `e₀ z ≠ 0` — in the geometric reading, one genuine cycle read by a detector,
  i.e. one instance of the acceptance target. Nothing in the repository constructs (i) or (ii)
  on arbitrary `X` (BRIEF F5). W32 adds: (i) is implied by the Hodge statement for
  `βᵢ ⊠ α_{i+1}` on `X × X`.
  CI state of the file: red on `16ace236` with one rewrite-direction error left; the fix is in
  the commit that adds this paragraph.
* **Free discharges (W33, W34).** The orbit law holds for free at every chart whose Hodge
  fibre is trivial (empty word, zero seed: `cyclic_of_trivial_fiber`, paper lemma T). At a
  rank-one fibre every word works once ONE genuine cycle with nonzero class is supplied
  (W34, theorem M); at rank one the orbit law is equivalent to the chart Hodge statement, so
  the word obligation is discharged and the seed obligation is not. Boundary grades `p = 0`,
  `p = dim X` need G0-B and G0-C as INPUT; the nonvanishing `cycleClass p Z ≠ 0` is not
  implied by the spine laws.
* **Record finding (W33, confirmed by W40).** "`p > dim X` ⇒ trivial fibre" is FALSE for the
  owner's `HodgeBigradedBettiData` as defined: `AnalytificationData` ties `space` to `X` only
  by a bijection of types (`GSTGeometricRealizationStage2F.lean:60-63`) and carries no
  homeomorphism to `X(ℂ)`. A nondegeneracy clause on G0-C (and, for boundary grades, a
  genuine analytification datum) would have to be added to the record for those discharges.

## 4. The precise surviving failure, with reproducible witnesses

> **Open:** for every `inp : ClassicalG0Inputs` whose fields are genuine (G0-A analytification,
> G0-B Hodge bigrading, G0-C a nonzero cycle-class map, G0-D), and every smooth projective
> complex `X` and `p` with nonzero Hodge fibre, produce a genuine `Z : codimensionCycles X p`
> with `cycleClass p Z ≠ 0` read by every `q` with `q α ≠ 0` — equivalently (K1)
> `ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p`.

Witnesses: (1) Lean — `GLMW62.glmZeroInputs` breaks the unguarded statement (kernel-checked);
`GLMSingleWord.witness_not_cyclic` breaks every "one word from an honest pair" route
(kernel-checked). (2) Paper — the `P¹×P¹` bank above breaks every carrier-type construction
(W32). The owner's ledger already names the obstruction
(`GSTCanonicalGenuineFamily.lean:246-248`: surjectivity of the cycle-class map onto the
rational (p,p) classes "is the Hodge conjecture"; `:365-366`: "C-2 itself is chart-Hodge (HC)
∧ fold supply — never a mere technical gate"). This session's contribution is the exact location at which each of the forty listed
derivations stops, with its witness. It is NOT a proof that none of them can be completed.

## 5. Corrections made to statements that were false (disclosed)

* **GLM-proposed `GLMJanW14`** (earlier GLM session): four theorems were false as written
  (`+7·P 0` baseline). Corrected statements (`sevenRead_coefficients`, `sevenRead_eq_sixRead`,
  `sevenRead_constant`, `sevenRead_affine`) are green on CI; this is a correction, not a proof
  of the original claim.
* **DOT's text** (reported, owner files untouched): the trace detector `q_α` is the pairing
  `⟨α,·⟩` — strictly weaker than the acceptance target (W16); the literal weights `m^(p−c)` are
  not superincreasing and `E_J = E + F` holds only for the total transform (W14); the
  self-pairing step of the trace paragraph is unnecessary and its "read component ⇒ read total"
  is false by cancellation (W31); the nonsplit node has no nonfactoriality signal at all (W29);
  `point_adjust` installs the extension `D − A` as free data (W24).
* **GLM's own re-run prompt (W10):** the recurrence as the coordinator phrased it was false
  (35/56 mismatches); the true law is `w(p,c,l+1) = 2·w(p,c,l) + C(p−c+l, l)` and the closed
  form `w(p,c,c) = Σ_{j>p−c} C(p,j)` (proved on paper).
* **Astra:** `point_adjust` installs the extension `D − A` as free data
  (`GSTSWordFusion.lean:572-595`); no module constructs a blow-up of `V.X`
  (`GSTUniversalChowRetractToTarget.lean:420`); `GSTGeometricRealizationStage2` carries the
  Hodge statement as a structure field despite its "NON-CIRCULAR" header (W38).

## 6. Status of the forty tasks

Label = the worker's conclusion on its own question. "CI" = state of the worker's Lean file
on GitHub Actions run 53117416773, commit `16ace236` (§7b gives the last run).

| # | task | conclusion | Lean file | CI |
|---|---|---|---|---|
| 1 | target signature sheet | REDUCED (to `ChartHodgeStatement`) | — | — |
| 2 | detector from residual | ABSTRACT-LEAN-UNCHECKED → K1 | GLMS37W02 | green (`16ace236`) |
| 3 | q-sensitive parameter | HODGE-STRENGTH | GLMS37W03 | green (`16ace236`) |
| 4 | degree acquisition law | HODGE-STRENGTH | GLMS37W04 | green (`16ace236`) |
| 5 | selected factors | REDUCED (prescribed points, no cycle) | GLMS37W05 | green (`16ace236`) |
| 6 | nonreduced lengths | REDUCED (weight identity verified on 4495 triples, evidence) | GLMS37W06 | green (`16ace236`) |
| 7 | signed push detector | REDUCED | GLMS37W07 | green (`16ace236`) |
| 8 | preselected bank / degenerate record | record does not exclude the zero map; refutation K2 | GLMS37W08 | green (`16ace236`) |
| 9 | lower-grade centre | no blow-up of `V.X` is ever constructed; ample carrier blind | GLMS37W09 | green (`16ace236`) |
| 10 | symbolic identities (re-run) | PROVED-PAPER on the corrected statements; slice S10 feeds nothing | — | — |
| 11 | expected codimension | arithmetic core provable; incidence count OPEN | GLMS37W11 | green (`16ace236`) |
| 12 | exceptional multiplicity | REDUCED (1330 triples, two methods, evidence) | — | — |
| 13 | excess singular contacts | REDUCED (factor `2^p − 2` only rescales a supplied class) | GLMS37W13 | green (`16ace236`) |
| 14 | symbolic mutation | REDUCED to a superincreasing weight supply | GLMS37W14 | green (`16ace236`) |
| 15 | exceptional transport | REDUCED (needs a supplied pushforward; visibility unchanged) | GLMS37W15 | green (`16ace236`) |
| 16 | trace detector audit | REDUCED (pairing certificate, weaker than the target) | GLMS37W16 | green (`16ace236`) |
| 17 | native pivot trap | trap law; its hypothesis is not expressible in the owner target | GLMS37W17 | green (`16ace236`) |
| 18 | complementary probe | abstract yes; inside the pivot trap no | GLMS37W18 | green (`16ace236`) |
| 19 | lower-grade descent | REDUCED to the lower-grade Hodge statement | GLMS37W19 | green (`16ace236`) |
| 20 | radical case | OBSTRUCTED on the radical of the genuine pairing | GLMS37W20 | green (`16ace236`) |
| 21 | finite left geometry | REDUCED to a supplied source and probe | GLMS37W21 | green (`16ace236`) |
| 22 | atoms pair signal | REDUCED (reformulates one acceptance instance) | GLMS37W22 | green (`16ace236`) |
| 23 | commutator escape | REDUCED (conditional on a live commutator) | GLMS37W23 | green (`16ace236`) |
| 24 | point-gap audit | OBSTRUCTED (witness `point_gap`: the extension is free data) | GLMS37W24 | green (`16ace236`) |
| 25 | moving conductor | REDUCED (no moving construction in the repo) | GLMS37W25 | green (`16ace236`) |
| 26 | anti-restriction | REDUCED (extension law); geometric half HODGE-STRENGTH | GLMS37W26 | green (`16ace236`) |
| 27 | node bank | REDUCED to two supplied hypotheses; surviving bank HODGE-STRENGTH | GLMS37W27 | green (`16ace236`) |
| 28 | orientation transfer | REDUCED (sign-free transfer) | GLMS37W28 | green (`16ace236`) |
| 29 | nonsplit incidence | OBSTRUCTED (nonsplit law: contact `0`) | GLMS37W29 | green (`16ace236`) |
| 30 | hypersurface cokernel | REDUCED (decision procedure on supplied data) | GLMS37W30 | green (`16ace236`) |
| 31 | lower-grade trace transport | REDUCED to two unsupplied inputs | GLMS37W31 | green (`16ace236`) |
| 32 | blindness stress test | OBSTRUCTED (witnesses above); `cyclic_word_pays` | GLMS37W32 | green (`16ace236`) |
| 33 | live seeds, empty fibres | free at trivial fibres only; record finding | GLMS37W33 | green (`16ace236`) |
| 34 | monogenic chart cyclic | word-free discharge at rank one given a live seed; HODGE-STRENGTH | GLMS37W34 | green (`16ace236`) |
| 35 | fold supply lemma | `cyclic_of_shift_supply` (strongest positive law, §3) | GLMS37W35 | RED on `16ace236`; one-line fix in the next commit (§7b) |
| 36 | repairs round 2 | GLMW52 repaired → green | (repair) | green (`16ace236`) |
| 37 | wire acceptance | GLMJanAcceptance repaired → K1 green | (repair) | green (`16ace236`) |
| 38 | circularity audit | every "surjective cl" theorem assumes its bank; HODGE-STRENGTH / OPEN | GLMS37W38 | green (`16ace236`) |
| 39 | repair Mathlib modules | four repaired; GLMJanW14 statements corrected (§5) | (repair) | green (`16ace236`) |
| 40 | adversarial audit | C1, C3 CONFIRMED; C2, C4 CONFIRMED-WITH-CAVEAT | — | — |

Also audited: 34 disjoint slices of the 228-module active proof cone (69201 lines) — no module
concludes `∃ Z, H.cycleClass p Z = α` or `q (H.cycleClass p Z) ≠ 0` from free data.

## 7. Commits and CI

Commits pushed to `glm53/universal-gst-word` during session 037 (fast-forward only):
`41213015`, `58c25b32`, `640711ce`, `78c8c28f`, `136ef5b9`, `77b6767c`, `5e3bfa92`, `16ace236`,
then the commit that adds this section and a one-line W35 repair (`ad6880a2` + this document).

| run | commit | result | link |
|---|---|---|---|
| 53097120434 | `41213015` | 15 green / 28 red (first compile of batch 1) | https://github.com/kyo-oo/HC-PROOF/actions/runs/53097120434 |
| 53099410139 | `58c25b32` | 20 green / 23 red | https://github.com/kyo-oo/HC-PROOF/actions/runs/53099410139 |
| 53102094626 | `640711ce` | 22 green / 21 red | https://github.com/kyo-oo/HC-PROOF/actions/runs/53102094626 |
| 53105773707 | `78c8c28f` | 22 green / 21 red | https://github.com/kyo-oo/HC-PROOF/actions/runs/53105773707 |
| 53108040899 | `136ef5b9` | 29 green / 22 red | https://github.com/kyo-oo/HC-PROOF/actions/runs/53108040899 |
| 53111561950 | `77b6767c` | 36 green / 19 red | https://github.com/kyo-oo/HC-PROOF/actions/runs/53111561950 |
| 53116018995 | `5e3bfa92` | 46 green / 9 red | https://github.com/kyo-oo/HC-PROOF/actions/runs/53116018995 |
| 53117416773 | `16ace236` | **50 green / 5 red** | https://github.com/kyo-oo/HC-PROOF/actions/runs/53117416773 |

On `16ace236` the five red jobs are: `GLMJanW12`, `GLMJanW11`, `GLMJanW16`, `GLMPairW3Atk`
(pre-existing files of the branch from before this session, not among the 40 tasks, left as
found) and `GLMS37W35` (one rewrite direction; fixed in the next commit). Every other job is
green on that exact commit, including `verify-glm-universal` (`GLMSingleWord.lean`), the
repo-typed `GLMJanAcceptance`, `GLMPairC`, `GLMPairD`, `GLMPairE`, `GLMPairW3A`, `GLMRulingFold`,
`GLMW51`, `GLMW52`, `GLMW62`, and the Mathlib-only session modules W02–W09, W11, W13–W20,
W22–W26, W28–W34, W38.

**Axioms (read from the run artifacts, commit `5e3bfa92`, the same file contents as
`16ace236`):** `GLMJanAcceptance.exists_functional_vanishing_on`, `acceptanceTarget_iff_chartHodgeStatement`,
`acceptanceTarget_of_orbitLaw`, `acceptanceTarget_of_GSTHypothesis`, `universal_acceptance_iff_universal_hodge`,
`hodge_of_GSTHypothesis_canonical`; `GLMW62.glmZeroInputs_zeroCycleClassData`,
`glmZeroInputs_not_GSTHypothesis`, `glm_not_forall_inputs`; `GLMSingleWord.witness_not_cyclic`,
`witness_no_push`, `smulRight_span_le`, `finrank_le_two_of_cyclic_smulRight`;
`GLMS37W02.*` — all `[propext, Classical.choice, Quot.sound]`; no `sorryAx` in those artifacts.

The state of the commit that adds this section is reported in the chat return and in
`LEDGER.md`; a pending or skipped job is never called green.
