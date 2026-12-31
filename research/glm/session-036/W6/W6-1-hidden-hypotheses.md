# W6-1 — Hidden hypotheses, quantifier order, disguised targets (Wave 6, audit 1)

Scope: kyo-oo/HC-PROOF pinned at `2d64c31a` (branch `glm53/universal-gst-word`, base `ed3f1f9f`), read with `git show`; nothing under `repos/` was touched by this audit; no `lake`/`lean` was run, so no statement below was re-checked by a kernel. During the audit the shared clone's HEAD advanced to `d3b23085` (commits `bd27cfa5`, `d3b23085`, not made here). `git diff --quiet 2d64c31a d3b23085 -- <file>` was run on every cited file: the only one that differs is `GLMSingleWord.lean` (17 added lines after line 384); the lines of it cited here are below 300 and are unaffected. Every line number below is valid at both commits.
Labels: **OWNER** = words or Lean quoted from the repo. **GLM-PROPOSED** = my own inference, uncompiled.
Rule applied throughout: a nonzero reading (`q (…) ≠ 0`, a receipt determinant, a two-atom signal) is arithmetic separation only. No geometric separation is inferred from it or from any other pulse.

## 0. The target, unfolded (OWNER)

```lean
-- GSTHodgeProofSpine.lean:15-16
def GSTHypothesis (data : HodgeDataFamily) : Prop :=
  ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)
-- GSTHodgeSingleHypothesisOrbitCore.lean:29-34
def NativeGSTSingleFoldOrbitLaw (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
-- GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123-125
def IsKrylovCyclic (C : RealizedCorrespondenceKrylovCertificate V H p) : Prop :=
  Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
```

`RealizedCorrespondenceKrylovCertificate` (KrylovFinale:51-61) has fields `word : RealizedCorrespondenceWord V H p`, `word_hodge` (the word operator preserves the rational Hodge subspace), `seedCycle : codimensionCycles V.X p`, `seed_hodge`.

Quantifier skeleton of the target: `∀ V, ∀ p, ∃ (word, seed), [span (range orbit) = ⊤]`. The certificate is per `(V, p)` and precedes the classes `x` of the fibre. The target is itself an image statement: the span of the range of `C.hodgeOrbit` must be `⊤`.

Equivalences used below (all OWNER):
- target at `(V,p)` ⇒ every Hodge class is a cycle class: `RealizedCorrespondenceKrylovCertificate.exists_cycle` (KrylovFinale:140-150), `exactHodge_of_one_GST_fold_orbit` (OrbitCore:40-45), `GSTHodgeProofSpine.stage2G_of_GST` (Spine:32-35), `GSTStratificationGate.chartHodgeStatement_of_GSTHypothesis` (StratGate:446-459).
- `ChartHodgeStatement V H p := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)` (StratGate:115-118); `chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top` (StratGate:263-283); `chartHodgeFamily_iff_bigradedBetti` (StratGate:608-614); `BigradedBettiHodgeStatement V H := ∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)` (Stage2G:152-157).
- `AlgebraicHodgeSubspace V H p := (pointCycleClassSpan p (H.cycleClass p)).comap (rationalHodgeSubspace (H.hodgeBigrading p)).subtype` (RankFreeArsenalIrreducibility:164-170) with `pointCycleClassSpan p cl = Submodule.span ℚ (Set.range (fun x : CodimensionPoint X p => cl (codimensionPointCycle X p x)))` (AtomicSpan:40-51) and `LinearMap.range (H.cycleClass p) = pointCycleClassSpan p (H.cycleClass p)` (AtomicSpan:129-136).
- `liveCapacityChart_iff` (GSTLiveChartCollapse.lean:147-215): `LiveCapacityChart V H p ↔ ∃ n b, (successorFold n b b.coord ∈ span (range hodgeOperator-letter)) ∧ ChartHodgeStatement V H p`.
- `algebraicHodgeSubspace_eq_top_of_returnLaw_capacity` (GSTArbitraryWorldReturnLaw.lean:345-367): conjuncts (i)+(ii) of `LiveCapacityChart` alone force `AlgebraicHodgeSubspace V H p = ⊤`.
- `hodge_of_closure_gates` (GSTUniversalClosureHodgeSubsumption.lean:266-271): `hC1 + hC2 → canonical_bigradedBettiHodge inp`; `GSTHypothesis_iff_hodge_of_letterSupply` (:298-306): under `CanonicalRealizedLetterSupply inp`, target ⟺ `canonical_bigradedBettiHodge inp`.

## A. Audit (a): GSTUniversalGenuineClosure.lean and its premise Props

### A.1 Exact signatures

```lean
-- GSTUniversalGenuineClosure.lean:387-391
theorem universal_GSTHypothesis_of_inputs (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) := by
-- :478-484
theorem universal_GSTHypothesis_via_assembler_of_inputs (inp : ClassicalG0Inputs)
    (hS1 : canonical_bigradedBettiHodge inp)
    (hS2 : CanonicalRealizedLetterSupply inp) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) :=
  GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply
    (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) hS1 hS2
-- :237-241
def canonical_fiber_finiteness (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
-- :277-287
def canonical_live_chart_discharge (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
    (∃ Z : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p),
        x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
        ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p
-- :194-209
def LiveCapacityChart (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) : Prop :=
  ∃ (S : Type) (J : NegligibleWorlds S) (n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
    (∀ x : ClassicalHodgeFiber V H p, ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace V H p) ∧
    3 ^ n < Nat.card (recurrentLabels J.negligible b U) ∧
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))
-- :463-472
def CanonicalRealizedLetterSupply (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ∨
    ∃ (d : Nat) (b : Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
      (ι : Type) (R : ι → RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p)
      (hR : ∀ i, (R i).HodgeCompatible),
    Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤
-- :446-448
def canonical_bigradedBettiHodge (inp : ClassicalG0Inputs) : Prop :=
  ∀ V : SmoothProjectiveComplexScheme, BigradedBettiHodgeStatement V (canonicalGenuineFamilyOf inp V)
-- :312-320
def canonical_weight_zero_generator (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme),
    Subsingleton (ZerothHomotopy ↥(inp.analytification V).space) →
    Nonempty ↥(inp.analytification V).space →
    ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) 0, ∃ q : ℚ,
      x = q • (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
        (codimensionZeroFundamentalCycle V)
        (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero V
          (canonicalGenuineFamilyOf inp V))).seed
-- GSTStratificationGate.lean:115-118
def ChartHodgeStatement (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)
-- GSTArbitraryWorldReturnLaw.lean:141-149
def WorldtraceReturnLaw (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) (S : Type*) (J : NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)) : Prop :=
  ∀ x : ClassicalHodgeFiber V H p, ¬ J.negligible {s : S | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p
```

### A.2 Table (a)

| Item (file:line) | Conclusion | Hypotheses, classified | Quantifier order | Image-defined target? | Completeness premise renamed? |
|---|---|---|---|---|---|
| `universal_GSTHypothesis_of_inputs` (UGGC:387-399) | `GSTHypothesis (canonicalGenuineFamilyOf inp)` | `inp` SUPPLIED-NO-CONSTRUCTOR (record G0-B/C/D); `hC1` SUPPLIED at arbitrary `V`, reducible by `canonical_fiber_finiteness_of_per_world_finiteness` (GSTBettiFinitenessGate.lean:247-252) from `FiniteDimensional ℚ (RationalSingularCohomology (inp.analytification V) (2 * p))`, itself supplied; `hC2` TARGET-IN-DISGUISE (see A.3) | `intro V p`, then trichotomy: certificate per `(V,p)`; `Z` or `(S,J,n,b,U)` supplied per `(V,p)` before the certificate; certificate before `∀ x` | Yes: `hC2` live branch ⟺ chart statement `rationalHodgeSubspace (…) ≤ LinearMap.range (H.cycleClass p)` plus `span (range hodgeOperator) ∋ successorFold` | It is the premise (`hC1`, `hC2`) |
| `universal_GSTHypothesis_via_assembler_of_inputs` (UGGC:478-484) | same | `inp` as above; `hS1 : canonical_bigradedBettiHodge inp` TARGET-IN-DISGUISE: it is `∀ V p, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`, which the target implies (`universal_Stage2G_of_inputs`, UGGC:405-411) and to which it is equivalent under `hS2` (`GSTHypothesis_iff_hodge_of_letterSupply`); `hS2 : CanonicalRealizedLetterSupply inp` SUPPLIED-NO-CONSTRUCTOR | per `(V,p)`: letters `R`, basis `b` supplied first; seed `Z` read from `hS1 V p (b 0).2` after the letters (GSTHypothesisBBHSAssembler.lean:137-143); word assembled last by `weight_of_full_realized_span` (GSTHodgeOrbitFrontier.lean:452-488); certificate before `∀ x` | Yes: `hS1` is literally `LinearMap.range (H.cycleClass p)`; `hS2` live branch is `span (range (fun i => (R i).hodgeOperator (hR i))) = ⊤` for the letter-operator map (same shape as the target, different map) | Yes: S-1, S-2 |
| `canonical_fiber_finiteness` (UGGC:237-241) | a Prop | dead chart or finite basis; zero Hodge content | per `(V,p)` | No | It is C-1 |
| `canonical_live_chart_discharge` (UGGC:277-287) | a Prop | monogenic chart or `LiveCapacityChart` | per `(V,p)`, after `hb` | Yes (through `LiveCapacityChart`) | It is C-2 |
| `LiveCapacityChart` (UGGC:194-209) | a Prop | TARGET-IN-DISGUISE: by `liveCapacityChart_iff` it is `∃ n b, fold supply ∧ ChartHodgeStatement V H p` at the chart | `(S,J,n,b,U)` existential per chart; then certificate; then `∀ x` | Yes: `ChartHodgeStatement` is the range of `cycleClass`; `hdesc` is membership in `AlgebraicHodgeSubspace`, the pullback of `span (range (cycleClass ∘ pointCycle))` | C-2 live branch |
| `ChartHodgeStatement` (StratGate:115-118) | a Prop | the chart-level Hodge statement; forced by the target at every chart (`chartHodgeStatement_of_GSTHypothesis`) | `∀ x` inside the `≤` | Yes, verbatim `LinearMap.range (H.cycleClass p)` | C-2's Hodge face |
| `WorldtraceReturnLaw` (ArbitraryWorldReturnLaw:141-149) | a Prop | CONSTRUCTED, vacuously: `worldtraceReturnLaw_constant` (:192-207) and `exists_worldtraceReturnLaw` (:232-238), no hypothesis, at `U := fun _ => AlgebraicHodgeSubspace`; its non-vacuous form `worldtraceReturnLaw_full_iff` (:324-330) ⟺ `AlgebraicHodgeSubspace V H p = ⊤` | `∀ x` | Yes: conclusion is membership in the pullback of the cycle-class image | C-2(i) |
| `CanonicalRealizedLetterSupply` (UGGC:463-472) | a Prop | SUPPLIED-NO-CONSTRUCTOR: `git grep -n -w CanonicalRealizedLetterSupply -- '*.lean'` gives 13 hits: the def, 6 hypothesis positions, the rest proof bodies, `#check` lines and doc; zero conclusion positions. Constructed only at rank-one charts (`letterSupply_of_fin_one_basis`, Subsumption:140-185) | letters per `(V,p)`, before any seed | Yes, `span (range …) = ⊤` of the letter-operator map | It is S-2 |
| `canonical_bigradedBettiHodge` (UGGC:446-448) | a Prop | TARGET-IN-DISGUISE (the landing of the target) | `∀ V`, then `∀ p`, then `∀ x` | Yes, verbatim | It is S-1 |
| `canonical_weight_zero_generator` (UGGC:312-320) | a Prop | SUPPLIED (classical-unimplemented); constructors `canonical_weight_zero_generator_of_augmentation` / `_of_nonvanishing` (GSTWeightZeroGateDischarge.lean:339, :350) consume the weight-0 augmentation or nonvanishing of the cycle-class field; `zero_spine_datum_refutes_weight_zero_generator` (:386-398): "the zero-cycle-class datum carries a full G0-D spine, but the weight-`0` generator property FAILS for it" | weight 0 only | No | It is C-0 |

### A.3 Exact unfolding of the disguised hypotheses

- `hC2` at `(V, p)`. The target at `(V,p)` gives a cyclic certificate `C`, hence `AlgebraicHodgeSubspace V (data V) p = ⊤` (KrylovFinale:128-138), hence `ChartHodgeStatement V (data V) p`. Conversely `hC1 V p` and `hC2 V p hb` give: dead, or monogenic (which gives `ChartHodgeStatement` by `chartHodgeStatement_of_monogenic_stratum`, StratGate:322-326), or `LiveCapacityChart` (which gives `ChartHodgeStatement` by the forward face of `liveCapacityChart_iff`). So `hC1 + hC2` imply the target's own Hodge conclusion at every chart (`chartHodgeStatement_of_closure_gates_engine`, GSTChartHCArbitraryLive.lean:293-299). OWNER: "M3 — C-2's HODGE FACE at every live chart (HC-grade — the campaign's core target) … No non-HC route exists." (GSTCanonicalGenuineFamily.lean:109-116).
- `hS1`. OWNER: "the bigraded Betti–Hodge statement for the canonical family — literally `BigradedBettiHodgeStatement` … This is the rational Hodge conjecture itself in its exact Stage-2G normal form … HC-grade, NOT claimed" (UGGC:437-444).
- `hS2`. OWNER: "their Hodge compatibility (G0-B dependent) and their spanning (the live rank ≥ 2 source birth) are exactly the unclaimed frontier" (UGGC:458-459).

## B. Audit (b): GSTQuantaFluxClosure.lean

Notation (lines 63-64): `E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace (H.hodgeBigrading p)`.

```lean
-- GSTQuantaFluxClosure.lean:69-72
def Quiet (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop :=
  ∀ z : codimensionCycles V.X p, H.cycleClass p z ∈ U →
    q (H.cycleClass p z) = 0 → d (H.cycleClass p z) = 0 →
    ∃ c : ℚ, A (H.cycleClass p z) = c • H.cycleClass p z
-- :75-79
def Blocked : Prop :=
  ∃ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
    q α.val ≠ 0 ∧ H.cycleClass p z ∈ U ∧ q (H.cycleClass p z) = 0 ∧
    d (H.cycleClass p z) ≠ 0 ∧
    ∀ A, licensed H p A → Quiet H p q d A → q (A (H.cycleClass p z)) = 0
-- :83-87
theorem word_or_blocked [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U)
    (live : H.cycleClass p a ≠ 0) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = a ∧ C.IsKrylovCyclic) ∨ Blocked H p := by
-- :141-145
def FinalPush : Prop :=
  ∀ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
    q α.val ≠ 0 → H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 →
    d (H.cycleClass p z) ≠ 0 →
    ∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0
-- :149-151
def Start : Prop :=
  (∀ α : ClassicalHodgeFiber V H p, α = 0) ∨
  ∃ a : codimensionCycles V.X p, H.cycleClass p a ∈ U ∧ H.cycleClass p a ≠ 0
-- :153-155
theorem close_weight [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (start : Start H p) (push : FinalPush H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
-- :168-171
theorem close_family (data : HodgeDataFamily)
    (fin : ∀ V p, FiniteDimensional ℚ (ClassicalHodgeFiber V (data V) p))
    (start : ∀ V p, Start (data V) p)
    (push : ∀ V p, FinalPush (data V) p) : GSTHypothesis data := by
```

| Theorem | Conclusion | Hypotheses, classified | Quantifier order | Image-defined? | Completeness premise renamed? |
|---|---|---|---|---|---|
| `close_family` (:168-179) | `GSTHypothesis data` (arbitrary `data`, not the canonical family) | `fin` CONSTRUCTED at `data = canonicalGenuineFamilyOf inp` from per-world finiteness by `canonical_fiber_finiteDimensional_of_per_world_finiteness` (GSTC1FinitenessOwnerRoute.lean:691-699), whose premise is SUPPLIED; `start` SUPPLIED-NO-CONSTRUCTOR: `git grep -n -w Start -- '*.lean'` = def + 2 hypothesis positions (:154, :170) + 3 comment hits, no constructor; `push` SUPPLIED-NO-CONSTRUCTOR: `git grep -n -w FinalPush -- '*.lean'` = def + 2 hypothesis positions (:154, :171) | body: `apply (totality data).mpr; intro X r` then `close_weight (data X) r`: certificate per `(X, r)`, `∃ W` before `∀ x`, address `∃ n ≥ b` after `(x, b)` | No | `fin` is C-1 in `FiniteDimensional` form; `Start`/`FinalPush` are new names for the per-chart content |
| `close_weight` (:153-166) | `∃ C, C.IsKrylovCyclic` at one chart | `start : Start H p` SUPPLIED-NO-CONSTRUCTOR; `push : FinalPush H p` SUPPLIED-NO-CONSTRUCTOR; `[FiniteDimensional]` instance | seed `a` (from `start`) before the word; word from `word_or_blocked`; certificate before `∀ x` | No | Chart-level form of the same content |
| `word_or_blocked` (:83-137) | `(∃ C, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨ Blocked H p` | `a`, `ha`, `live` = one live native Hodge pulse (free data given `Start`'s live disjunct); `[FiniteDimensional]`; no supplied Prop | seed `a` first; `grow_original H p a ha (Module.finrank ℚ U + 1)` fixes one word for the whole orbit; the cyclicity test is `∀ x`; on failure `(α, q, d, z)` is produced after the word | No | No |
| `Start` (:149-151) | a Prop | SUPPLIED-NO-CONSTRUCTOR; fails at any chart with a nonzero Hodge class and zero cycle class | — | No | New name |
| `FinalPush` (:141-145) | a Prop | SUPPLIED-NO-CONSTRUCTOR. GLM-PROPOSED (classical logic): `FinalPush H p ↔ ¬ Blocked H p`, since the existential `∃ A, licensed ∧ Quiet ∧ q (A (cl z)) ≠ 0` is the negation of `Blocked`'s last conjunct at the same `(α, q, d, z)` | `∀ (α, q, d, z)` then `∃ A`: the word is demanded after every reading pair and pivot | No (a reading, not an image) | New name |

OWNER on this file (research/proof-assembly/quanta-flux-closure.md): "`FinalPush` asks for this response for every admissible pair and pivot. This sufficient condition can be stronger than necessary for a particular run. It is a geometric obligation." (:23) · "A blocked run alone cannot rule out success starting elsewhere." (:17) · "`close_family` has conclusion `GSTHypothesis data`. Its inputs are finite dimensionality at each chart, `Start` (zero fiber or one live native Hodge pulse), and `FinalPush` there. … The universal geometric inputs for the canonical family still require construction." (:41).

## C. Audit (c): GSTQuantaFluxOrbit.lean and GSTSOriginalWord.lean

```lean
-- GSTQuantaFluxOrbit.lean:190-194
theorem totality (data : HodgeDataFamily) :
    GSTHypothesis data ↔
      ∀ (X : SmoothProjectiveComplexScheme) (r : ℕ),
        ∃ W : RealizedCorrespondenceKrylovCertificate X (data X) r,
          ∀ x : ClassicalHodgeFiber X (data X) r, ∀ b : ℕ, ∃ n ≥ b, MatchAt W x n := by
-- :159-160
def MatchAt (x : ClassicalHodgeFiber V H p) (n : ℕ) :=
  ∀ m ≥ stop n, H.cycleClass p (sample C n m) = x.val
-- GSTSOriginalWord.lean:19-22
def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
  (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
  ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
    A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)
-- :37-46
theorem original_word (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (x : ℕ → RationalSingularCohomology H.analytification (2*p))
    (hx : x 0 = H.cycleClass p a) (m : ℕ) :
    (∃ i < m, ∀ A, licensed H p A → respects x m A → A (x i) ∈ past x i) ∨
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = a ∧
      respects x m (realizedWordPair C.word).cohomologyOperator ∧
      (∀ i < m, (realizedWordPair C.word).cohomologyOperator (x i) ∉ past x i) ∧
      ∀ i ≤ m, x i ∈ Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1)) := by
-- :65-75
theorem grow_original (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (budget : ℕ) :
    ∃ (n : ℕ) (x : ℕ → RationalSingularCohomology H.analytification (2*p))
      (C : RealizedCorrespondenceKrylovCertificate V H p),
      n ≤ budget ∧ x 0 = H.cycleClass p a ∧ C.seedCycle = a ∧
      respects x n (realizedWordPair C.word).cohomologyOperator ∧
      (∀ i < n, x (i+1) ∉ past x i) ∧
      (∀ i ≤ n, x i ∈ Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1))) ∧
      (∀ i ≤ n, ∃ Z, H.cycleClass p Z = x i) ∧
      (n = budget ∨ ∀ B, licensed H p B → respects x n B → B (x n) ∈ past x n) := by
-- :172-180
theorem global_cyclic_with_seed [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, licensed H p A)
    (hit : ∃ A ∈ Submodule.span ℚ S, Global.receipt (H.cycleClass p a) read A ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic := by
-- :187-195
theorem global_cyclic [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, licensed H p A)
    (hit : ∃ A ∈ Submodule.span ℚ S, Global.receipt (H.cycleClass p a) read A ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
-- :202-214
theorem joint_certificate [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (D : Set (codimensionCycles V.X p))
    (hd : ∀ z ∈ D, H.cycleClass p z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, licensed H p A)
    (hit : ∃ z ∈ Submodule.span ℚ D, ∃ A ∈ Submodule.span ℚ S,
      Global.receipt (H.cycleClass p z) read A ≠ 0) :
    ∃ (v : List (codimensionCycles V.X p))
      (C : RealizedCorrespondenceKrylovCertificate V H p),
      v.length ≤ Module.finrank ℚ (ClassicalHodgeFiber V H p) ∧
      (∀ a ∈ v, a ∈ D) ∧ C.seedCycle = v.sum ∧ C.IsKrylovCyclic := by
```

`Global.receipt z read A := (Matrix.of fun i j : Fin r => read i (A^[j.val] z)).det` (GSTSPulseGlobalMax.lean:202-203), a period determinant.

| Theorem | Conclusion | Hypotheses, classified | Quantifier order | Image-defined? | Completeness premise renamed? |
|---|---|---|---|---|---|
| `totality` (Orbit:190-207) | an iff; both sides are the target or its restatement, so it closes nothing | none; both directions proved from the target's own unfolding | `∀ X r, ∃ W, ∀ x, ∀ b, ∃ n ≥ b`: certificate per `(X, r)`, before `∀ x`. OWNER: "One fixed tape for all actual words on all original charts. The tape depends on no target, seed, dimension, chart or correspondence." (:5-7) and "Each chart uses the same certificate for all targets. The tape itself is global." (:188-189). Only the tape (`score`, `S`, `flux`) is global; `W` is per chart | `MatchAt` is an equality `H.cycleClass p (sample C n m) = x.val` with the cycle on the left; no image hypothesis | No |
| `global_cyclic_with_seed` (OrigWord:172-185) | `∃ C, C.seedCycle = a ∧ C.IsKrylovCyclic` at one chart | `a, ha` = one native Hodge seed (free given a seed pulse); `read`, `S`, `hs` = free data (explicit arguments); `hit` SUPPLIED-NO-CONSTRUCTOR: `git grep -n -w global_cyclic_with_seed -- '*.lean'` shows only its definition (:172) and the call at :196, both inside this file | seed `a` first, then `read`, then `S`; `hit` picks `A ∈ span S`; the word realising `A` is assembled by `global_original` (:94-122) after the seed and the readings; certificate before `∀ x` | `hit` is `A ∈ Submodule.span ℚ S` (span of a supplied letter set) with a nonzero determinant; not an image of the cycle-class map. GLM-PROPOSED: `hit` is the chart target with the seed pinned to `a` and the alphabet pinned to `S` (forward direction is `cyclic_read`, :126-167) | No |
| `global_cyclic` (:187-197) | `∃ C, C.IsKrylovCyclic` at one chart | same as above without the seed identity | same | same | No |
| `joint_certificate` (:202-221) | `∃ v C, v.length ≤ finrank ∧ (∀ a ∈ v, a ∈ D) ∧ C.seedCycle = v.sum ∧ C.IsKrylovCyclic` | `read`, bank `D`, `hd`, `S`, `hs` = free data (explicit arguments); `hit` SUPPLIED-NO-CONSTRUCTOR: `git grep -n -w joint_certificate -- '*.lean'` shows only :202 and the `#print axioms` at :223 | bank `D` and letters `S` first; `hit` chooses the seed `z ∈ span D` (realised as `v.sum`) and `A ∈ span S` before the word; word from `w.sum`; certificate before `∀ x` | seed in `Submodule.span ℚ D` (a span of supplied cycles, not of classes); no image hypothesis | No |
| `grow_original` (:65-90) | run data: `n, x, C` with `C.seedCycle = a`, the word fixed along the run, and `n = budget ∨ ∀ B, licensed → respects → B (x n) ∈ past x n` | `a, ha, budget`: free; no supplied Prop | seed `a` first; one word `C` for the entire orbit; the stop disjunct quantifies `∀ B` after the word | orbit span `Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1))` appears as a conclusion, not a hypothesis | No |
| `original_word` (:37-60) | `(∃ i < m, ∀ A, licensed H p A → respects x m A → A (x i) ∈ past x i) ∨ ∃ C, C.seedCycle = a ∧ …` | `a, ha, x, hx, m`: free; no supplied Prop | seed first; `C` is extracted from the `one_word` alternative; the obstruction alternative quantifies `∀ A` | same as above | No |

Exact gap at (c): none of these six theorems produces a `hit`, a `Start`, a `FinalPush`, or a seed pulse at a chart of `canonicalGenuineFamilyOf inp`. `totality` is an iff whose left side is the target; the other five have per-chart supplied inputs (`a` with nonzero Hodge class, or `hit`) that have no constructor at any chart of the canonical family.

## D. Audit (d): every theorem whose conclusion is `GSTHypothesis X`

`universal_closure_main` does not exist: `git grep -n "universal_closure_main"` over the whole repo returns nothing.
Census: `git grep -n "GSTHypothesis" -- '*.lean'` = 882 hits. Filtering to declarations whose conclusion position (after the last top-level `:` of the signature) is `GSTHypothesis X` or `GSTHodgeProofSpine.GSTHypothesis X`, positive form, gives 64 theorems; 10 more have an `↔` conclusion. Every one of the 64 has explicit hypothesis binders; the fewest is one (`offWorldAugmented_GSTHypothesis_of_connectedness`, `hconn`). They fall into six groups.

| Group | Theorems (file:line) | Supplied hypotheses (classification) | Disguised target / notes |
|---|---|---|---|
| D1 canonical family, C-1 + C-2 under other record names | `universal_GSTHypothesis_of_gaga` (GSTG0GateDischargeGAGA.lean:433-440), `_of_gaga_via_assembler` (:472-479), `universal_GSTHypothesis_of_arbitraryG0D` (GSTG0DArbitraryWorld.lean:381-389), `universal_GSTHypothesis_of_perVKernelLedgers` (GSTG0DLawsAtArbitraryV.lean:779), `universal_GSTHypothesis_of_gagaCoherentRead` (GSTGAGACoherenceBetti.lean:419-426), `record_universal_GSTHypothesis` (GSTRecordAtModelWorlds.lean:960), `modelWorlds_universal_GSTHypothesis` (GSTRecordAtModelWorldsAssembly.lean:925), `universal_GSTHypothesis_of_prime_discharge` (GSTPerChartCertificate.lean:460-468), `universal_GSTHypothesis_via_assembler_of_inputs` twin (GSTSupplyLedger.lean:984-989) | the record (`ClassicalG0InputsAfterGAGA`, `ArbitraryBCInputs`, `ArbitraryFundamentalClassData`, `ModelWorldRecordGates`) plus law gates (`T1 G L T5`, `hbig t1 k2 k3 t5`, `gates`, `hcoh : GAGACoherentBettiRead`), plus `hC1`/`hC2` or `hS1`/`hS2` evaluated at the repackaged record | each is one application of A.1's two theorems; `hcoh` is C-1 via `canonical_fiber_finiteness_of_gagaCoherentRead` (GSTGAGACoherenceBetti.lean:399-408); `canonical_prime_chart_discharge` (GSTPerChartCertificate.lean:430-436) is C-2 with the live branch as `PrimeChartRow` |
| D2 canonical family, Hodge face supplied openly | `universal_of_finite_worlds_and_residual` (GSTAssemblyIntegration.lean:307-316), `universal_of_per_world_finiteness_hodge_and_supply` (:325-344ff), `terminal_completion` (GSTCampaignTerminalClosure.lean:96-102), `canonical_GSTHypothesis_of_chartHC_and_supply` (GSTArbitraryWorldCapacityCount.lean:575-591), `GSTHypothesis_of_per_world_finiteness_and_monogenic_strata` (GSTMonogenicStrata.lean:420-427), `universal_GSTHypothesis_of_rank_one_charts` (GSTUniversalClosureHodgeSubsumption.lean:211-218) | `hper` (per-world finiteness, supplied); `hres : canonical_live_chart_residual inp` = monogenic ∨ (`AlgebraicHodgeSubspace V (data V) p = ⊤` ∧ fold supply) (GSTAssemblyIntegration.lean:225-242); `hHC : ∀ V p (x : ClassicalHodgeFiber …), x ∈ AlgebraicHodgeSubspace V (data V) p`; `CanonicalMonogenicStrata` and `CanonicalRankOneCharts` (no constructor from free data: both demand `finrank = 1` at every live chart) | `hHC` is TARGET-IN-DISGUISE: `∀ x, x ∈ AlgebraicHodgeSubspace` is `AlgebraicHodgeSubspace = ⊤`, equivalent to `ChartHodgeStatement` by `chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`. OWNER on `CanonicalMonogenicStrata`: "the `(M+1)`-point world has `H⁰ ≅ ℚ^{M+1}` … yet the chart is 'genuinely non-monogenic as soon as `M ≥ 1`'" (GSTResidualProducerLaws.lean:20-25) |
| D3 arbitrary `data`, hypothesis is the unfolded target | `GSTHypothesis_of_chartCertificates` (GSTPerChartCertificate.lean:315-319), `GSTHypothesis_of_bounded_family` (GSTDimensionLadder.lean:375-391), `familyRecord_GSTHypothesis_of_liveCertificates` (GSTSubsingletonRegistry.lean:720-729), `GST_of_native_worldtrace_iterates` (GSTHodgeNativeWorldtraceOrbit.lean:225-233) | `h : ∀ V p, ChartCertificate V (data V) p` with `ChartCertificate V H p := ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (:307-309); `hbelow : ∀ V p, p ≤ dbound V → ∃ C, C.IsKrylovCyclic`; `hcerts : ∀ V p, p ≤ rec.cutoff V → ∃ C, C.IsKrylovCyclic`; a per-chart `∃ C n b, ∀ j, ∃ k d, C.hodgeOrbit k = b j + (3 : ℚ) • decode b d` | TARGET-IN-DISGUISE, verbatim: `GSTHypothesis_of_chartCertificates` is proved by `intro V p; exact h V p`; its docstring reads "`GSTHypothesis` IS THE PER-CHART CERTIFICATE AT EVERY CHART — nothing more." (:311-314) |
| D4 arbitrary `data`, Hodge statement + letter supply | `GSTHypothesis_of_bigradedBetti_and_letter_supply` (GSTHypothesisBBHSAssembler.lean:116-144; twins GSTUniversalClosure.lean:191-197, GSTSupplyLedger.lean:964-976), `GSTHypothesis_of_trichotomy_seed_supply` (GSTStratificationGate.lean:413-424), `GSTHypothesis_of_bigradedBettiHodge_and_live_supply` (:625-636); iff forms `GSTHypothesis_iff_trichotomy_of_live_supply` (:494), `_seed_trichotomy_` (:532), `_chartHodge_of_live_supply` (:585), `universal_GSTHypothesis_iff` and `_hodge_conjecture` (GSTUniversalClosure.lean:207-227), `GSTHypothesis_iff_finite_prime_capacity` (GSTCardinalTernaryGeometryReturn.lean:362) | `hbbh : ∀ V, BigradedBettiHodgeStatement V (data V)` TARGET-IN-DISGUISE (the landing of the target, `stage2G_of_GST`); `hsupply`/`RealizedLetterSupply data` SUPPLIED-NO-CONSTRUCTOR (`git grep -n -w RealizedLetterSupply -- '*.lean'`: def, 3 hypothesis positions, occurrences inside `the_closure_verdict`, 1 prose; no constructor) | `GSTHypothesis_iff_chartHodge_of_live_supply` (StratGate:585-602) states the equivalence: under the supply trichotomy, target ⟺ `∀ V p, ChartHodgeStatement V (data V) p` |
| D5 per-chart capacity rows / discharge maps | `GSTHypothesis_of_prime_recurrent_capacity` (GSTCardinalTernaryGeometryReturn.lean:393-422), `GSTHypothesis_of_cardinal_digit_folds` (GSTHilbertFamilyReturn.lean:423-428), `GSTHypothesis_of_chartDischarge` (GSTPerChartCertificate.lean:343-348), `_of_primeChartRows` (:354-364), `_via_readout` (:374-391), `_of_dischargePatch` (:412-419), `_of_lineChart_discharge` (:608-612ff), `weapon_GSTHypothesis_of_familyRecord_and_liveRows` (GSTSubsingletonRegistry.lean:738-751) | `h : ∀ V p, (return law ∧ capacity count ∧ successorFold ∈ span (range hodgeOperator-letter))`, `D : ∀ V p, ChartDischarge q V (data V) p`, `hrows`, `PrimeRecurrentCapacityRow J q V (data V) p` at every chart below the cutoff; one fixed `J` for the family | SUPPLIED-NO-CONSTRUCTOR at arbitrary charts (rows are constructed at model charts only, e.g. `lineZero_primeChartRow`, GSTFinalAssemblyLineChart.lean:225-233). OWNER: "the gate never was the obstacle; the discharge map `D` is." (GSTHypothesisChartDischargeUniversal.lean:17). Image: `AlgebraicHodgeSubspace` membership and `span (range hodgeOperator)` |
| D5' line-world packaging and patched families | `GSTHypothesis_of_lineChart_rows` (GSTWeaponPackaging.lean:449; twins GSTSupplyLedger.lean:1038, `_hT0_discharged` GSTWeightZeroFoldSupply.lean:762, GSTSupplyLedger.lean:437, GSTSupplyLedgerCensus.lean:480, `weapon_packaging` :934, `weapon_M_one_noSupply` :961), `GSTHypothesis_of_lineChart_at_M_one` (GSTWeaponPackaging.lean:544), `GSTHypothesis_of_patchedFamily` (:516-535), `canonical_GSTHypothesis_of_lineChart_rows` (:484-487ff), `finalAssembly_GSTHypothesis_of_lineChart_rows` (GSTFinalAssemblyLineChart.lean:253), `_TGR393_weapon_firing` (:295), `_of_lineChart_discharge` (:338), `_at_M_one` (:372), six chart-discharge-universal theorems (GSTHypothesisChartDischargeUniversal.lean:594, :620, :645, :671, :704, :750) | `hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈ Submodule.span ℚ (Set.range …)`; `hoff`/`hoffChart` at every `V ≠ finiteLineWorld M`; `hclass`/`hshears`/`hpair` crown seams; `hdata` | The conclusion family of `GSTHypothesis_of_patchedFamily` and of the final-assembly theorems is `linePatchedFamily M ω base` / `finalAssemblyFamily inp M ω` (the base with its value at the line world replaced by `lineDatum M ω`), not the canonical family; transfer back needs `hdata : canonicalGenuineFamilyOf inp (finiteLineWorld M) = lineDatum M ω` (:484-486), a constraint on the record's fields |
| D6 model-world families (conclusion is not the canonical family) | `modelWorld_GSTHypothesis` (GSTModelWorldClosure.lean:473-377), `modelWorld_GSTHypothesis_of_quadricGateRecord` (GSTQuadricGateRecord.lean:388), `_of_quadricGates` (GSTQuadricOrbitLawResidue.lean:312), `_of_quadricHomologyGates` (:343), `modelWorldAugmented_GSTHypothesis` (GSTOffWorldWeightZero.lean:588-600; twin GSTOffWorldWeightZeroRows.lean:559), `modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn` (GSTOffWorldHconn.lean:388), `_of_connOrGroupGate` (GSTHconnArbitraryOffWorlds.lean:454), `offWorldAugmented_GSTHypothesis_of_connectedness` (GSTSubsingletonRegistry.lean:817-822) | `hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q` (the per-world target at a supplied datum); `hoff0 : ∀ V (off-world), ∃ C … weight 0, C.IsKrylovCyclic` (the target's weight-0 slice at every off-world); `hconn : ∀ V, Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)` | TARGET-IN-DISGUISE at the model worlds. Refuted siblings: `modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld` (GSTOffWorldWeightZero.lean:340-346) proves `¬ GSTHypothesis (modelWorldFamily M ω n κ m Q)` from one nonempty off-world, so `modelWorld_GSTHypothesis`'s hypotheses cannot all hold once such a `V` exists |

Cross-cutting answers over all 64 theorems:
- Quantifier order: in every route the word/certificate is chosen per `(V, p)`, after `∀ V ∀ p` and before `∀ x`; no route fixes one word for all charts. The only family-global objects are the record `inp`, one fixed negligible-world structure `J` (group D5), and the Quanta-Flux tape.
- Image-defined hypotheses: `canonical_bigradedBettiHodge`/`BigradedBettiHodgeStatement`, `ChartHodgeStatement` (both `LinearMap.range (H.cycleClass p)` verbatim), and `AlgebraicHodgeSubspace = ⊤` / `x ∈ AlgebraicHodgeSubspace` (the pullback of `span (range …)`, equal to that range by AtomicSpan:129-136), reached through `hC2` by `liveCapacityChart_iff`. The letter-supply hypotheses are spans of ranges of the letter-operator map, a different map from the target's `C.hodgeOrbit`.
- Renamed completeness premise: groups D1 (C-1, C-2, S-1, S-2 at repackaged records), D2 (C-1 as `hper`; C-2's faces as `hres`, `hhodge`, `hHC`, `hsup`), D4 (`RealizedLetterSupply`), D5/D5' (`hoff`, `hoffChart`, `hT1`).

Adjacent per-world transfer (not a `GSTHypothesis` conclusion): `canonical_orbitLaw_of_identification` (GSTCanonicalOrbitLaws.lean:196-204) gives `NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamilyOf inp V)` from `hlaw : NativeGSTSingleFoldOrbitLaw V D` plus field identifications `hA hbig hcl` of the record's fields at `V` with a law-carrying datum `D`.

## E. Answer

No theorem in the repo has conclusion `GSTHypothesis X` with all hypotheses constructed from free data. Search run: (1) `git grep -n "GSTHypothesis" -- '*.lean'` (882 hits); (2) every `theorem`/`lemma` whose signature mentions `GSTHypothesis` was extracted at HEAD and its conclusion split at the last top-level `:`; (3) the 64 positive-form conclusions were read binder by binder (table D); (4) the supplied Props were grepped by name for conclusion positions: `CanonicalRealizedLetterSupply` 0, `RealizedLetterSupply` 0, `CanonicalMonogenicStrata` 0, `Start` 0, `FinalPush` 0; `canonical_bigradedBettiHodge` 9, all from `hC1 + hC2` variants, from the target itself (`terminal_subsumption`, GSTCampaignTerminalClosure.lean:111-114) or from an iff under supply; `canonical_live_chart_residual` 6, all from supplied gates; (5) no closed term of `ClassicalG0Inputs`, `ClassicalG0InputsAfterGAGA`, `ArbitraryBCInputs` or `ArbitraryFundamentalClassData` exists (`git grep` for structure literals or `.mk` returns nothing; every producer `toClassicalG0Inputs`, `classicalG0InputsOfDischarge`, `toClassicalG0InputsOfKernelLedgers`, `toModelRecordInputs`, `toClassicalG0InputsAtModelWorlds` consumes another such record).

Structural reasons (each restates a cited OWNER theorem unless marked GLM-PROPOSED):
1. The target's family is `canonicalGenuineFamilyOf inp` with `inp` a free record whose fields `hodgeBigrading` and `cycleClass` are unconstrained functions (GSTCanonicalGenuineFamily.lean:230-254). OWNER: "The Stage-2G structure alone permits arbitrary cycle-class maps." (research/proof-assembly/target-contract.md:101).
2. GLM-PROPOSED (uncompiled): the record has an inhabitant with zero cycle-class map. Ingredients: `degenerateFamily` (GSTDegenerateFamilyRefutation.lean:117-122) is built field by field from free data (`degenerateAnalytification`, `stashBigrading`, `cycleClass := fun _ => 0`); `zeroCycleClassSpine H : GeometricCycleClassSpine V (zeroCycleClassData H)` (GSTClassicalHodgeGeometricCycleClassSpine.lean:162-175ff); `not_GSTHypothesis_of_zeroCycleClass_at_live_world` (GSTDegenerateFamilyRefutation.lean:240-252). Hence `∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)` is false, and any theorem with that conclusion must carry a hypothesis excluding such records; no hypothesis-free closure over the record type is possible.
3. OWNER: "A theorem proving G2 for one model, or a theorem with G2 as a premise, is not a proof of G2." (target-contract.md:108-110) and "For completion require a closed Lean term of exactly `GSTHypothesis data` for the justified canonical family, plus the landing and its axiom receipt." (:170-171). No such term exists at HEAD.
4. OWNER: "This module is a CHARACTERIZATION of the campaign target's remaining frontier, not a closure. … no theorem in this module closes the target unconditionally." (GSTCampaignTerminalClosure.lean:10-16).

GLM-PROPOSED observations (uncompiled; no geometric separation inferred):
- `FinalPush H p ↔ ¬ Blocked H p` (classical logic), so `close_weight` reads: empty fibre, or a live native Hodge seed with no blocked run. The push's `q (A (H.cycleClass p z)) ≠ 0` is a reading; GLMSingleWord's abstract witness (`witness_not_cyclic`, GLMSingleWord.lean:246-260; `witness_no_push`, :296-300ff; `witness_hodge`, :272-273) exhibits a three-dimensional fibre where the Hodge statement holds, every word fails to be cyclic and the push fails. This is an abstract fibre with honest letters, not a `SmoothProjectiveComplexScheme` datum.
- `offWorldAugmented_GSTHypothesis_of_connectedness` hypothesises `Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)` for every `V`; by the OWNER line quoted in D2 the `(M+1)`-point world has `H⁰ ≅ ℚ^{M+1}` for `M ≥ 1`, and `H⁰(A, ℚ) ≃ₗ (ZerothHomotopy ↥A.space → ℚ)` by `componentCohomologyZeroEquiv` (GSTCanonicalGenuineFamily.lean:293-296 citing GSTComponentCohomologyZero.lean:492-494), so this hypothesis is refuted at that world (GLM-PROPOSED assembly of the two OWNER statements).
- `GSTLawStackRound39.lean:43, :50, :55` contain `sorry` at HEAD; `git grep -n "import GSTLawStackRound39" -- '*.lean'` shows no importer.
