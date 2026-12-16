# WAVE 11 — LANE 11-a CLOSED: the ambient weight-zero augmentation reading (the weight-0 chart at every ambient projective world)

**GREEN receipt: run `48627842809` at `14e0472`, 2026-12-10 — all 13
steps green (the `proof` job `149443337259` `success`; import-registry
check PASSED, triangular elimination PASSED, source diagnostics PASSED,
the `GSTHodgeProofSpineLib` build PASSED with the new root
`GSTAmbientWeightZeroAugmentation` registered in `lakefile.toml` and the
inventory regenerated 1115 → 1116, zero `error:`, zero `sorryAx`), all
26 `#print axioms` receipts exactly
`[propext, Classical.choice, Quot.sound]`.**

One repair round (`b14ac90` red at run `48623841321` → `14e0472` green);
the round-1 commit is the kill.

## The strike

The named next strike #1 of the wave-10 round record
(`research/proof-assembly/wave10/ROUND.md`): **the G0-C weight-0
augmentation reading at the ambient world** — the single named remaining
premise of the weight-0 chart.  CONSTRUCTED, no hypothesis, all `n` at
once:

* `ambientCycleClassZero n` — **the genuine weight-0 class map of every
  ambient projective world**: the total-coefficient augmentation
  `nativeCycleMass` read through the degree-0 component machine
  `componentCohomologyZeroEquiv` (`ambientZeroEquiv n` composed with the
  constant-function map `componentConstantMap`); the value receipt
  `ambientCycleClassZero_read` = the augmentation equation.
* `ambientFundamentalMass_ne_zero` / `ambientFundamentalClass_ne_zero` —
  **the AUGMENTATION READING**: the fundamental component cycle's mass
  and class are nonzero at every ambient projective world, all `n` at
  once, no hypothesis.  This was the wave-10 round record's single named
  remaining premise.
* `ambient_weight_zero_chart_cyclic` — **THE ROW**: every
  `HodgeBigradedBettiData` on `projectiveWorld n` whose weight-0 class
  map is the genuine augmentation carries a Krylov-cyclic weight-0
  certificate (wave-10 monogenicity + wave-4 empty-word engine + this
  lane's reading, assembled).
* `canonical_ambient_weight_zero_generator` /
  `canonical_ambient_weight_zero_cyclic` — the same row at the canonical
  genuine family `canonicalGenuineFamilyOf inp` for any
  `ClassicalG0Inputs` whose analytification and weight-0 class map at
  the ambient world are the constructed ones.
* `ambientZeroChartDatum` + `ambientZeroChartDatum_cyclic` — the
  zero-chart datum receipt (wave-8 analytification, wave-9 pure
  bigrading, this lane's weight-0 map; the higher-weight class maps are
  zero placeholders, named next lanes).

## What was constructed

* `ambientZeroEquiv n` — the ambient degree-0 machine
  (`componentCohomologyZeroEquiv` at the constructed analytification);
  `componentConstantMap A` — the constant-function linear map (the
  ℚ-scaling of the unit augmentation on the component space).
* `ambientCycleClassZero n` — their composition with `nativeCycleMass`;
  `ambientCycleClassZero_read` — the machine reads the class of any
  codimension-0 cycle as the constant function of its total coefficient.
* The apex construction, transplanted verbatim under the lane namespace
  (import-cone safety: `GSTClassicalHodgeCodimensionZeroDegreeApex` sits
  in NO certified spine cone — importing it would add 36 unvetted
  modules): `apexIrreducibleComponent` /
  `apexIrreducibleComponent_mem` / `apexIrreducibleComponent_irreducible`,
  the sober generic point `apexGenericPoint` with
  `apexGenericPoint_closure` and `apexGenericPoint_isMax` (maximal in
  the specialization order), hence
  `apexCodimensionZeroPoint : CodimensionPoint V.X 0` and the apex
  receipt `apex_mem_codimensionZeroPointFinset` (the component finset
  is nonempty).
* `nativeCycleMass_realize` — the mass of a realized finite presentation
  equals the presentation mass (the corpus's
  `presentation_realizeFiniteCodimensionPresentation` route);
  `ambientFundamentalMass_eq_card` — the fundamental component cycle's
  mass is the number of irreducible components.
* `ambientComplexPoint_nonempty` (cone-quotient nonemptiness through the
  wave-8 points gate), `ambientComplexBasePoint` (the wave-8/9 private
  base-point mirror) and `ambient_scheme_nonempty` — the underlying-map
  scheme-morphism route (`x.1 complexBasePoint`), NOT the drafted
  `ambientPointOf` route (which returns a base-point morphism, not a
  point of the underlying scheme).
* `ambientFundamentalMass_ne_zero` (card positivity by the apex receipt,
  `exact_mod_cast` into ℚ), `ambientFundamentalClass` /
  `ambientFundamentalClass_read` / `ambientFundamentalClass_ne_zero`
  (the constant function evaluated at a component point built through
  `pointsEquiv`).

## The assembly that closed

The wave-10 record's three CI-green engines, separated by exactly one
premise — the premise is now a theorem:

```
ambientCycleClassZero + ambientFundamentalClass_ne_zero (this lane, wave 11) :  the genuine augmentation map + class(fundamental component cycle) ≠ 0
mono_zero_of_pathJoined (wave 10)                                             :  path-joined + κ ≠ 0  ⟹  H⁰ monogenic in κ
weight_zero_cyclic_of_fundamental_generator (wave 4)                          :  monogenic in class(genuine native Z)  ⟹  ∃ Krylov-cyclic certificate at weight 0
fundamentalCycle_hodge_zero (wave 4)                                          :  the seed Hodge-membership is FREE at weight 0 (fiber = ⊤)
```

The internal chain: `ambient_fundamental_generator_of_genuine`
(the row engine: `subst hA`, the cases-defined cast melts, `congrArg`
value receipt, `mono_zero_of_pathJoined` applied at the fundamental
class, `ambientJoinPath` from wave 10) → `ambient_weight_zero_chart_cyclic`
(the wave-4 engine consumes the generator row) → the canonical-family
rows (`canonicalGenuineFamilyOf` fields are the input record's fields
by `rfl`) → `ambientZeroChartDatum_cyclic` (the row receipt at the
constructed zero-chart datum, `rfl` identifications).

## Repair round 1

Run `48623841321` at `b14ac90` red with exactly 2 errors:

1. **The `▸`-transport poison** (unsolved goal at the drafted
   `rw [genuine]`, line 401 of `ambient_fundamental_generator_of_genuine`):
   after `subst hA`, the elaborator's `▸`-transport of
   `ambientCycleClassZero n` along the analytification identification
   keeps an opaque `Eq.symm`-major that no defeq reduces — the value
   equation cannot close.  Repair (`14e0472`): the transport is the new
   cases-defined cast `ambientCycleClassZeroAlong hA` (iota-melts the
   map at a reflexive identification — the corpus's kernel-reducible
   cast discipline), and the value receipt `hκval` closes by `congrArg`
   at the linear-map level (default-transparency defeq).
2. **The wave-4 engine arity** (`Function expected`, line 442):
   `weight_zero_cyclic_of_fundamental_generator` takes its generator
   hypothesis as the SINGLE explicit argument — the drafted `_`
   placeholder consumed it and the elaborator applied the resulting
   existential to the next argument.  Repair: drop the `_`.

Run `48627842809` at `14e0472`: all 13 steps green, the `proof` job
`149443337259` green, zero `error:`, zero `sorryAx`, all 26
`#print axioms` receipts exactly
`[propext, Classical.choice, Quot.sound]`.

## Ledger after this lane

Weight-0 chart at the ambient world: **CLOSED at every ambient projective
world, all `n`, no hypothesis (this lane).**

The nine-gate ledger: G0-A closed (wave 8); G0-B ambient base constructed
(wave 9); C-0 connectedness closed (wave 10); **C-0 augmentation reading
+ the G0-C weight-0 row at the ambient world CLOSED (this lane)**;
G0-C at higher weights (the linear-subspace fundamental classes of ℙⁿ),
G0-D spine laws, C-1 finiteness: classical debt; C-2/S-1/S-2: the
HC-grade frontier.

The boundary theorem stands: **G2-for-G0 ⟺ HC on the live charts ∧
collision-recycling.**  The literal `∀`-data universal remains REFUTED
in-model (`GSTDegenerateFamilyRefutation.not_forall_GSTHypothesis`,
CI-green); the provable universal is over the canonical genuine family
(`universal_GSTHypothesis_of_inputs`, CI-green, conditional on the named
gates).

## Named next strikes

1. **The higher-weight class maps at the ambient world**: the honest
   fundamental classes of the linear subspaces ℙ^{n-p} ⊂ ℙⁿ (G0-C at
   p ≥ 1), the monogenic rows at 1 ≤ p ≤ n, and the dead-chart vanishing
   rows at p > n — together they close the FULL orbit law at the ambient
   world.  The heavy classical core: the rational singular cohomology
   computation of the ambient analytification (H^{2p} one-dimensional
   for p ≤ n, zero above).
2. G0-D spine laws at the ambient world (pushforward naturality for the
   datum's graph letters).
3. **The multi-component weight-0 mechanism** (Direction H discovery,
   this round): at a disconnected world, the merge operators of
   constant-map endomorphism graphs act on H⁰ = ℚ^{components} by
   column-merge matrices; linear combinations of merge letters realize
   the full End(ℚ^c); with the fundamental cycle class (the constant-1)
   or a component cycle class as seed, a companion-matrix fold gives a
   cyclic Krylov orbit spanning the whole H⁰ — closing the weight-0
   chart at MULTI-COMPONENT worlds (the twelvePointWorld pattern) once
   the honest per-component classes and the endomorphism letters are
   constructed.  For homogeneous component families a single
   permutation-cycle letter + a component-class seed suffices.
4. C-1 finiteness rows at the model worlds.

## Scars

1. **The `▸`-transport poison (round 1).**  After `subst hA`, a
   `rw [genuine]` left an `(Eq.symm ▸ …)`-major that no defeq could
   reduce — the elaborator's transport along an analytification
   identification does NOT iota-melt at reducible transparency.
   **RULE: state canonical transports as cases-defined casts
   (`ambientCycleClassZeroAlong hA : … := by cases hA; exact
   ambientCycleClassZero n`) instead of `▸`-rewrites; close value
   equalities by `congrArg` at the map level.**
2. **Arity verification before `_`-placeholders.**
   `weight_zero_cyclic_of_fundamental_generator` takes its generator
   hypothesis as the SINGLE explicit argument — a placeholder `_`
   consumed it and the elaborator applied the resulting existential to
   the next argument (`Function expected` at line 442).  **RULE: check
   the cited declaration's binder count in source before inserting
   placeholders.**
3. **Display artifact re-confirmed**: terminal rendering eats `[h…`
   sequences; all repairs verified against raw bytes.
4. **Import-cone safety discipline**:
   `GSTClassicalHodgeCodimensionZeroDegreeApex` sits in NO certified
   spine cone (would add 36 unvetted modules) — its apex construction
   was transplanted verbatim under the lane namespace instead.  **RULE:
   before importing a `GSTClassicalHodge*` module into a spine root,
   check whether any registered root's cone already certifies it; else
   transplant verbatim.**
