/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W2-G — THE R1 REPAIR: THE PER-CHART CERTIFICATE CONSTRUCTOR + THE UNIVERSAL
ASSEMBLY SHAPE

AUDIT W1-G (`strike-drops/AUDIT-W1G.md`), repair order R1 (MANDATORY): the
wave-23 strike chain "one chart → `GSTHypothesis_of_prime_recurrent_capacity`
(TGR:393) → `GSTHypothesis`" is a NON-SEQUITUR.  The weapon's hypothesis `h`
is `∀ V p, …` (GSTCardinalTernaryGeometryReturn.lean:396-405); one chart's
row discharges ONE obligation of `h`, never the quantifier.  The weapon's
PROOF BODY (:407-420) is per-chart modular; its STATEMENT is universal on
both sides.  This module separates the two for good:

* §1 THE PER-CHART CERTIFICATE CONSTRUCTOR — the body of TGR:407-420 lifted
  into a standalone theorem at ONE chart `(V, p)` with ONE world system
  `(S, J)`, ONE basis `b : Fin (n+1) → fiber`, ONE descent law, ONE capacity
  count and ONE fold supply: it PRODUCES the Krylov certificate
  `∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`.
  This is a CONSTRUCTOR, not a wrapper: the engine is
  `originalX_sources_of_prime_capacity` (TGR:248 — the seed cycle `Z` with
  `cycleClass p Z = (b 0).1` from the prime recurrent capacity) feeding
  `strictNativeFrame` (GSTPersistentHilbertReturn.lean:234 — the compiled
  strict word whose orbit span IS the basis span), closed by
  `b.span_eq`.  The constructor's output carries its own capacity readout
  (the exact witness shape of `GSTHypothesis_iff_finite_prime_capacity`,
  TGR:362-385).  The ternary twin (`originalX_cyclic_of_cardinal_capacity`,
  TGR:74-97 — the live branch of `universal_GSTHypothesis_of_inputs`) is
  named at one chart too.
* §2 THE UNIVERSAL ASSEMBLY SHAPE — `GSTHypothesis data` is LITERALLY the
  per-chart certificate at every chart (`GSTHypothesis_of_chartCertificates`).
  The exact assembly theorem `GSTHypothesis_of_chartDischarge` consumes a
  DISCHARGE MAP `∀ V p, ChartDischarge q V (data V) p` — the per-chart
  trichotomy DEAD (subsingleton fiber) / MONOGENIC (one genuine cycle class
  generates) / LIVE (the prime capacity row on a PER-CHART world system
  `∃ S J`, correcting the weapon's one-fixed-`(S, J)`-for-all-worlds
  constraint and W1-F's `hoff` which forced every off-world row onto
  `(Unit, emptyWorlds Unit)`) — and closes each chart by the matching
  engine: dead → `exists_cyclic_certificate_of_subsingleton_fiber`,
  monogenic → `exists_cyclic_certificate_of_monogenic_chart`, live → the
  §1 constructor.  The map is fed WORLD BY WORLD: `chartDischarge_patch`
  glues one struck world's rows to the off-world rows;
  `GSTHypothesis_of_dischargePatch` is the patched assembly.  The canonical
  family's exact theorem — C-1 finiteness + C-2 discharge in the prime
  per-chart form ⇒ `GSTHypothesis (canonicalGenuineFamilyOf inp)` — is
  `universal_GSTHypothesis_of_prime_discharge`; its hypothesis
  `canonical_prime_chart_discharge` is the C-2 gate with the world system
  quantified per chart (the sibling of the corpus's ternary
  `canonical_live_chart_discharge`, GSTUniversalGenuineClosure.lean:277).
  The readout route through TGR:362-385's ⟸ direction is recorded as
  `GSTHypothesis_of_primeChartRows_via_readout`.
* §3 THE LINE-CHART INSTANTIATION — the strike's chart
  `(finiteLineWorld M, lineDatum M ω, 1)` through the constructor:
  `lineOne_cyclic_certificate_of_supply` (the audit's R1 statement, verbatim
  shape), its drop-ins (W1-E's shift-letter supply and W1-D's three frozen
  names), the supply-free `M = 1` row, the per-chart rows at weights `0`/`1`
  and the dead weights `p ≥ 2`, the per-chart ORBIT LAW at the line datum
  (the honest terminal statement of the strike — `NativeGSTSingleFoldOrbitLaw
  (finiteLineWorld M) (lineDatum M ω)`, NOT `GSTHypothesis`), and the
  corrected packaging `GSTHypothesis_of_lineChart_discharge` (W1-F's theorem
  with the off-world rows freed to per-chart world systems).

HONESTY LEDGER (the audit's law: never restate a target as a gate).
* `hT` (the fold supply) enters ONLY as a named hypothesis.  It is a span
  membership of a nilpotent matrix — not the target.
* `hdata : data (finiteLineWorld M) = lineDatum M ω` (§3) is the W1-F datum
  identification seam.  At the canonical datum it is the `hA/hbig/hcl`
  transport of `GSTCanonicalOrbitLaws.lean:352-366`; `hbig` at `p = 1` IS the
  weight-1 Hodge statement of the canonical datum at this world (audit
  §2.3).  This module therefore claims NOTHING at the canonical datum's line
  world: that row is already closed by
  `canonical_finiteLine_orbitLaw_of_fenceApex` (:375) — zero coverage gain
  (audit R5).  The line chart is a mechanism test of the constructor.
* The per-chart world system is the ONLY relaxation of the weapon's
  hypothesis shape; the prime `q` is fixed family-wide (as in TGR:393).

Every theorem is a composition of kernel-checked corpus pieces.  ZERO
placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms; the
expected axiom set of every receipt is `[propext, Classical.choice,
Quot.sound]`.

REGISTRATION NOTE (CI-only law): copy into the carrier as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTPerChartCertificate"` after
`"GSTCanonicalOrbitLawsSiblings"` at lakefile.toml:2171) and regenerate the
module inventory (scripts/gst-proof/import-map.py) in the SAME commit.  The
import cone adds only registered roots (GSTCardinalTernaryGeometryReturn,
GSTUniversalGenuineClosure, GSTCanonicalGenuineFamily, GSTHodgeProofSpine,
GSTFiniteLineCapacityChart, GSTLineOneFoldSupply).
-/

import Mathlib
import GSTCardinalTernaryGeometryReturn
import GSTUniversalGenuineClosure
import GSTCanonicalGenuineFamily
import GSTHodgeProofSpine
import GSTFiniteLineCapacityChart
import GSTLineOneFoldSupply

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTPersistentHilbertReturn
open GSTHilbertFamilyReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalMixedRadixCapacity
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTHypothesisBBHSAssembler
open GSTCanonicalGenuineFamily
open GSTFiniteLineShiftSupply

namespace GSTPerChartCertificate

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-! ## §1 THE PER-CHART CERTIFICATE CONSTRUCTOR (TGR:407-420 at ONE chart) -/

section Constructor
variable {S : Type*}

/-- **THE PER-CHART KRYLOV CERTIFICATE CONSTRUCTOR (the R1 repair).**
At ONE chart `(V, p)` with ONE negligible-world system `(S, J)`, a finite
basis `b : Fin (n+1) → fiber`, the non-negligible-return descent law, the
strict prime-recurrent capacity and the successor-fold operator supply, this
PRODUCES a cyclic realized correspondence certificate at that chart.

Body = the proof body of `GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:407-420) with the `∀ V p` intro and
the dead-branch `rcases` removed: the capacity count manufactures the seed
cycle `Z` with `H.cycleClass p Z = (b 0).1`
(`originalX_sources_of_prime_capacity`, TGR:248-263), the dual frame
`b.coord` is Kronecker at the basis, and `strictNativeFrame`
(GSTPersistentHilbertReturn.lean:234-249) compiles the supplied fold into a
genuine correspondence word whose orbit span is the basis span — cyclic
because a basis spans the whole fiber (`b.span_eq`).  No universal
quantifier is touched. -/
theorem cyclic_certificate_of_prime_recurrent_capacity (n q : ℕ) [Fact (Nat.Prime q)]
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (hdesc : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace V H p)
    (hcap : q ^ n < Nat.card (radixRecurrentLabels q J.negligible b U))
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  classical
  obtain ⟨Z, hZ⟩ := GSTCardinalTernaryGeometryReturn.originalX_sources_of_prime_capacity n q J b U hdesc hcap (b 0)
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  let R : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} →
      RealizedFiniteClosedCorrespondence V H p := Subtype.val
  have hR (r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
      (R r).HodgeCompatible := r.property
  obtain ⟨C, _, _, _, hc⟩ :=
    GSTPersistentHilbertReturn.strictNativeFrame n b b.coord hdual R hR hT Z hZ
  exact ⟨C, hc.mpr b.span_eq⟩

/-- **THE CONSTRUCTOR'S OUTPUT CARRIES ITS OWN CAPACITY READOUT.**  The
certificate produced by the constructor is cyclic AND satisfies the exact
per-chart readout of `GSTHypothesis_iff_finite_prime_capacity`
(GSTCardinalTernaryGeometryReturn.lean:362-385): the prime capacity of the
basis against the certificate's own wave-prefix span at depth `n+2` exceeds
`q ^ n`.  `strictNativeFrame` identifies that prefix span with the basis
span (`= ⊤` by `b.span_eq`), and `native_top_iff_prime_capacity`
(GSTCardinalMixedRadixCapacity.lean:216-225) converts `⊤` into the count.
World by world, the constructor manufactures exactly the witnesses the
universal reformulation demands. -/
theorem prime_capacity_readout_of_prime_recurrent_capacity (n q : ℕ)
    [Fact (Nat.Prime q)]
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (hdesc : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace V H p)
    (hcap : q ^ n < Nat.card (radixRecurrentLabels q J.negligible b U))
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic ∧
      q ^ n < Nat.card (nativeRadixSpace q b
        (GSTPermanentGeometryReserve.wavePrefixSpan
          (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed) (n + 2))) := by
  classical
  obtain ⟨Z, hZ⟩ := GSTCardinalTernaryGeometryReturn.originalX_sources_of_prime_capacity n q J b U hdesc hcap (b 0)
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  let R : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} →
      RealizedFiniteClosedCorrespondence V H p := Subtype.val
  have hR (r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
      (R r).HodgeCompatible := r.property
  obtain ⟨C, _, _, hprefix, hc⟩ :=
    GSTPersistentHilbertReturn.strictNativeFrame n b b.coord hdual R hR hT Z hZ
  refine ⟨C, hc.mpr b.span_eq, ?_⟩
  exact (GSTCardinalMixedRadixCapacity.native_top_iff_prime_capacity q b _).mp
    (hprefix.trans b.span_eq)

/-- **THE TERNARY TWIN AT ONE CHART.**  The live branch of
`universal_GSTHypothesis_of_inputs` (GSTUniversalGenuineClosure.lean:390-392)
named as a per-chart constructor: the ternary `LiveCapacityChart`
configuration (`∃ S J n b U`, descent, `3 ^ n < |recurrentLabels|`, fold
supply) produces the certificate at that chart through
`originalX_cyclic_of_cardinal_capacity` (TGR:74-97). -/
theorem cyclic_certificate_of_liveCapacityChart
    (hchart : LiveCapacityChart V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨S, J, n, b, U, hdesc, hcap, hT⟩ := hchart
  exact GSTCardinalTernaryGeometryReturn.originalX_cyclic_of_cardinal_capacity
    n J b U hdesc hcap hT

/-- **THE WEAPON'S LIVE-ROW DISJUNCT AT ONE CHART, ON A FIXED WORLD SYSTEM.**
The exact ∃-shape of the hypothesis of `GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:396-405) — basis, world family,
descent, prime-radix capacity, fold supply — with the primality instance
made explicit (the row is meaningless without it: `radixRecurrentLabels`
consumes `NeZero q`, the capacity law consumes `Nat.Prime q`). -/
def PrimeCapacityRow {S : Type*} (J : NegligibleWorlds S) (q : ℕ) [Fact (Nat.Prime q)]
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
    (∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace V H p) ∧
    q ^ n < Nat.card (radixRecurrentLabels q J.negligible b U) ∧
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))

/-- **ONE ROW ⇒ ONE CERTIFICATE.**  The constructor consumes the packaged row. -/
theorem cyclic_certificate_of_primeCapacityRow {S : Type*} (J : NegligibleWorlds S)
    (q : ℕ) [Fact (Nat.Prime q)] (hrow : PrimeCapacityRow J q V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨n, b, U, hdesc, hcap, hT⟩ := hrow
  exact cyclic_certificate_of_prime_recurrent_capacity n q J b U hdesc hcap hT

end Constructor

/-! ## §2 THE UNIVERSAL ASSEMBLY SHAPE (the discharge map, fed world by world) -/

/-- **THE PER-CHART WORLD-SYSTEM ROW.**  The prime capacity row with the
negligible-world system existentially quantified PER CHART.  This is the
exact relaxation of the weapon's hypothesis the repair demands: TGR:393
fixes ONE `(S, J)` for every world of the family, and W1-F's packaging
inherits that by forcing every off-world row onto `(Unit, emptyWorlds Unit)`
(`GSTWeaponPackaging.lean:465-467`).  Here each chart may carry its own
world system — the shape the corpus already uses for the ternary twin
(`LiveCapacityChart`, GSTUniversalGenuineClosure.lean:194-209). -/
def PrimeChartRow (q : ℕ) [Fact (Nat.Prime q)]
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∃ (S : Type) (J : NegligibleWorlds S), PrimeCapacityRow J q V H p

/-- **THE MONOGENIC CHART.**  The fiber is rationally generated by the class
of ONE genuine algebraic cycle — the exact hypothesis shape of
`exists_cyclic_certificate_of_monogenic_chart` (GSTUniversalGenuineClosure.lean:159-171). -/
def MonogenicChart (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∃ Z : codimensionCycles V.X p,
    H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p) ∧
    ∀ x : RationalSingularCohomology H.analytification (2 * p),
      x ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ r : ℚ, x = r • H.cycleClass p Z

/-- **THE PER-CHART DISCHARGE TRICHOTOMY.**  Every chart is DEAD (subsingleton
rational Hodge fiber), MONOGENIC, or LIVE with the prime capacity row on its
own world system.  This is the chart-status record of
`canonical_chart_status` (GSTUniversalGenuineClosure.lean:342-358) with the
live disjunct in the prime per-chart-world-system form. -/
def ChartDischarge (q : ℕ) [Fact (Nat.Prime q)]
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  Subsingleton (ClassicalHodgeFiber V H p) ∨
    MonogenicChart V H p ∨
    PrimeChartRow q V H p

/-- **THE PER-CHART CERTIFICATE.**  The target at one chart — exactly the
`p`-slice of `NativeGSTSingleFoldOrbitLaw`
(GSTHodgeSingleHypothesisOrbitCore.lean:29-34). -/
def ChartCertificate (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic

/-- **`GSTHypothesis` IS THE PER-CHART CERTIFICATE AT EVERY CHART — nothing
more.**  The universal statement has no content beyond the chart-level
certificates; the whole problem is the world-by-world production of the
certificates, which is exactly what the discharge map records. -/
theorem GSTHypothesis_of_chartCertificates (data : GSTHodgeProofSpine.HodgeDataFamily)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), ChartCertificate V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data := by
  intro V p
  exact h V p

/-- **ONE DISCHARGED CHART ⇒ ONE CERTIFICATE.**  The per-chart engine
matching: dead → the empty-word zero-seed certificate
(`exists_cyclic_certificate_of_subsingleton_fiber`,
GSTHypothesisBBHSAssembler.lean:89-98); monogenic → the empty-word seed
mirror (`exists_cyclic_certificate_of_monogenic_chart`,
GSTUniversalGenuineClosure.lean:159-171); live → the §1 constructor at the
chart's own world system. -/
theorem chartCertificate_of_chartDischarge (q : ℕ) [Fact (Nat.Prime q)]
    (h : ChartDischarge q V H p) : ChartCertificate V H p := by
  rcases h with hsub | hmono | hrow
  · exact exists_cyclic_certificate_of_subsingleton_fiber hsub
  · obtain ⟨Z, hZ, hgen⟩ := hmono
    exact exists_cyclic_certificate_of_monogenic_chart Z hZ hgen
  · obtain ⟨S, J, hrow⟩ := hrow
    exact cyclic_certificate_of_primeCapacityRow J q hrow

/-- **THE EXACT UNIVERSAL ASSEMBLY THEOREM.**  Given a DISCHARGE MAP — a
per-chart trichotomy record `D : ∀ V p, ChartDischarge q V (data V) p`, fed
world by world — the per-chart constructor fires at every live chart, the
dead and monogenic engines at every other chart, and
`GSTHypothesis data` follows.  The `∀ V p` structure lives in the
hypothesis, where it belongs, and is discharged chart by chart. -/
theorem GSTHypothesis_of_chartDischarge (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (D : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), ChartDischarge q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTHypothesis_of_chartCertificates data
    (fun V p => chartCertificate_of_chartDischarge q (D V p))

/-- **THE LIVE-ROW FORM OF THE ASSEMBLY.**  The discharge map with the
monogenic disjunct suppressed (a monogenic chart can always be re-fed as a
live row once its one-generator supply lands; the trichotomy is the general
shape, the dead/live dichotomy the weapon's own). -/
theorem GSTHypothesis_of_primeChartRows (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hrows : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
        PrimeChartRow q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTHypothesis_of_chartDischarge data q
    (fun V p => by
      rcases hrows V p with hz | hrow
      · exact Or.inl hz
      · exact Or.inr (Or.inr hrow))

/-- **THE READOUT ROUTE (through TGR:362-385's ⟸ direction).**  The same
rows assembled through `GSTHypothesis_iff_finite_prime_capacity`: the
constructor's output carries the per-chart capacity readout
(`prime_capacity_readout_of_prime_recurrent_capacity`), which is exactly the
witness the universal reformulation's right-hand side demands.  Recorded as
the consistency receipt between the constructor and the corpus's own
reformulation; the direct route (`GSTHypothesis_of_primeChartRows`) needs no
finiteness premise and is the primary one. -/
theorem GSTHypothesis_of_primeChartRows_via_readout
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hchart : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
        ∃ n : ℕ, Nonempty
          (Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V (data V) p)))
    (hrows : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
        PrimeChartRow q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  (GSTCardinalTernaryGeometryReturn.GSTHypothesis_iff_finite_prime_capacity data q hchart).mpr
    (fun V p => by
      rcases hrows V p with hz | ⟨S, J, n, b, U, hdesc, hcap, hT⟩
      · exact Or.inl hz
      · obtain ⟨C, _, hread⟩ :=
          prime_capacity_readout_of_prime_recurrent_capacity n q J b U hdesc hcap hT
        exact Or.inr ⟨n, b, C, hread⟩)

/-- **WORLD-BY-WORLD FEEDING: THE PATCH.**  One struck world `W` with its
per-chart discharge, plus the discharge at every other world, assemble into
the total discharge map.  This is the combinator behind every per-world
strike: the struck world's rows are CONSTRUCTED, the rest is the residual
frontier — and the residual rows keep their own per-chart world systems. -/
theorem chartDischarge_patch (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (W : SmoothProjectiveComplexScheme)
    (hW : ∀ p : ℕ, ChartDischarge q W (data W) p)
    (hoff : ∀ V : SmoothProjectiveComplexScheme, V ≠ W →
      ∀ p : ℕ, ChartDischarge q V (data V) p)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) : ChartDischarge q V (data V) p := by
  by_cases hV : V = W
  · subst hV
    exact hW p
  · exact hoff V hV p

/-- **THE PATCHED ASSEMBLY.**  One struck world's rows + the off-world rows
⇒ the universal GST hypothesis for the family. -/
theorem GSTHypothesis_of_dischargePatch (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (W : SmoothProjectiveComplexScheme)
    (hW : ∀ p : ℕ, ChartDischarge q W (data W) p)
    (hoff : ∀ V : SmoothProjectiveComplexScheme, V ≠ W →
      ∀ p : ℕ, ChartDischarge q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTHypothesis_of_chartDischarge data q (chartDischarge_patch data q W hW hoff)

/-! ### The canonical genuine family: C-1 + C-2 (prime form) ⇒ GSTHypothesis -/

/-- **C-2 IN THE PRIME PER-CHART FORM.**  The live-chart discharge of the
canonical family (`canonical_live_chart_discharge`,
GSTUniversalGenuineClosure.lean:277-287) with the live disjunct in the prime
per-chart-world-system shape: at every chart with a finite fiber basis, the
chart is monogenic or carries the prime capacity row on SOME world system.
The three missing inputs are the same (return law, capacity count, fold
supply); only the packaging is per chart. -/
def canonical_prime_chart_discharge (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)] : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hb : ∃ d : ℕ, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
    MonogenicChart V (canonicalGenuineFamilyOf inp V) p ∨
      PrimeChartRow q V (canonicalGenuineFamilyOf inp V) p

/-- **THE CANONICAL DISCHARGE MAP (GREEN given hC1 + hC2).**  C-1 finiteness
splits dead from live; C-2 splits monogenic from live-with-row.  The twin of
`canonical_chart_status` (GSTUniversalGenuineClosure.lean:342-358). -/
theorem canonical_chartDischarge (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_prime_chart_discharge inp q)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    ChartDischarge q V (canonicalGenuineFamilyOf inp V) p := by
  rcases hC1 V p with hsub | hbasis
  · exact Or.inl hsub
  · rcases hC2 V p hbasis with hmono | hrow
    · exact Or.inr (Or.inl hmono)
    · exact Or.inr (Or.inr hrow)

/-- **THE EXACT UNIVERSAL THEOREM AT THE CANONICAL FAMILY.**  Given the
per-chart constructor firing at every canonical-family chart — C-1 finiteness
(`hC1`) and the C-2 discharge in prime per-chart form (`hC2`) — the GST
hypothesis for `canonicalGenuineFamilyOf inp` follows.  The twin of
`universal_GSTHypothesis_of_inputs` (GSTUniversalGenuineClosure.lean:380-392)
with the ternary fixed-world engine replaced by the §1 prime per-chart
constructor. -/
theorem universal_GSTHypothesis_of_prime_discharge
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_prime_chart_discharge inp q) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) :=
  GSTHypothesis_of_chartDischarge (canonicalGenuineFamilyOf inp) q
    (canonical_chartDischarge inp q hC1 hC2)

/-- **THE MANDATED LANDING** — one application of `closeFamily`
(GSTHodgeProofSpine.lean:28-30). -/
theorem universal_hodgeConclusion_of_prime_discharge
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_prime_chart_discharge inp q) :
    GSTHodgeProofSpine.HodgeConclusion
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) :=
  GSTHodgeProofSpine.closeFamily _
    (universal_GSTHypothesis_of_prime_discharge inp q hC1 hC2)

/-! ## §3 THE LINE-CHART INSTANTIATION (the strike's chart, through the constructor) -/

/-- **THE AUDIT'S R1 STATEMENT.**  At the finite-line weight-`1` chart, the
fold supply alone (with the corpus's green rows: the return law
`lineOne_returnLaw`, the prime capacity `lineOne_prime_recurrent_capacity`,
the basis `lineOneBasis`) yields the cyclic certificate at THAT chart.  The
terminal output of the wave-23 strike chain — honestly scoped. -/
theorem lineOne_cyclic_certificate_of_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finiteLineWorld M) (lineDatum M ω) 1,
      C.IsKrylovCyclic :=
  cyclic_certificate_of_prime_recurrent_capacity (M - 1) q (emptyWorlds Unit)
    (lineOneBasis M ω hω)
    (fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)))
    (lineOne_returnLaw M ω hω) (lineOne_prime_recurrent_capacity M ω hω q) hT

/-- **THE W1-E DROP-IN.**  The certificate from the shift-letter supply
(`GSTLineOneFoldSupply.ShiftLetterSupply`, the GAP-E operator identification
packaged): one application of the fold-supply reduction
`lineOne_fold_supply_of_shiftLetterSupply` feeds the constructor. -/
theorem lineOne_cyclic_certificate_of_shiftLetterSupply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hletters : GSTLineOneFoldSupply.ShiftLetterSupply M ω hω) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finiteLineWorld M) (lineDatum M ω) 1,
      C.IsKrylovCyclic :=
  lineOne_cyclic_certificate_of_supply M ω hω q
    (GSTLineOneFoldSupply.lineOne_fold_supply_of_shiftLetterSupply M ω hω hletters)

/-- **THE W1-D-NAMES FORM.**  The certificate one application from the letter
module's landing: the three frozen names (`blockPairLetter`, its Hodge
compatibility, its operator receipt `= shiftLetter`) feed the fold supply
(`GSTLineOneFoldSupply.lineOne_fold_supply`, the pinned range `M ≥ 2`) and
the constructor closes. -/
theorem lineOne_cyclic_certificate_of_blockPairLetters (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (blockPairLetter : Fin (M - 1) →
      RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (blockPairLetter_hodgeCompatible : ∀ j : Fin (M - 1),
      (blockPairLetter j).HodgeCompatible)
    (blockPairLetter_hodgeOperator_eq : ∀ j : Fin (M - 1),
      (blockPairLetter j).hodgeOperator (blockPairLetter_hodgeCompatible j) =
        shiftLetter (lineOneBasis M ω hω) j) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finiteLineWorld M) (lineDatum M ω) 1,
      C.IsKrylovCyclic :=
  lineOne_cyclic_certificate_of_supply M ω hω q
    (GSTLineOneFoldSupply.lineOne_fold_supply M hM ω hω blockPairLetter
      blockPairLetter_hodgeCompatible blockPairLetter_hodgeOperator_eq)

/-- **THE `M = 1` ROW — NO SUPPLY HYPOTHESIS.**  The fold is the zero operator
at index `0` and lies in every span (`lineOne_fold_supply_M_one`). -/
theorem lineOne_cyclic_certificate_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)] :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finiteLineWorld 1) (lineDatum 1 ω) 1,
      C.IsKrylovCyclic :=
  lineOne_cyclic_certificate_of_supply 1 ω hω q
    (GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω)

/-- **THE WEIGHT-`1` ROW IN PER-CHART FORM.**  The corpus's
`finiteLine_one_live_capacity_row` (GSTFiniteLineCapacityChart.lean:394-420)
packaged with its world system — the `PrimeChartRow` at the strike's chart. -/
theorem lineOne_primeChartRow_of_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    PrimeChartRow q (finiteLineWorld M) (lineDatum M ω) 1 :=
  ⟨Unit, emptyWorlds Unit, M - 1, lineOneBasis M ω hω,
    fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)),
    lineOne_returnLaw M ω hω, lineOne_prime_recurrent_capacity M ω hω q, hT⟩

/-- **THE LINE DATUM'S PER-CHART DISCHARGE.**  Given the prime rows at the
live weights `0` and `1`, every weight of the line datum is discharged:
weights `0`/`1` live, weights `≥ 2` dead (`lineDeadFiber_subsingleton`,
GSTFiniteLineChartBasis.lean:725-746). -/
theorem lineChart_discharge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hrow1 : PrimeChartRow q (finiteLineWorld M) (lineDatum M ω) 1)
    (hrow0 : PrimeChartRow q (finiteLineWorld M) (lineDatum M ω) 0)
    (p : ℕ) : ChartDischarge q (finiteLineWorld M) (lineDatum M ω) p := by
  rcases p with _ | k
  · exact Or.inr (Or.inr hrow0)
  · rcases k with _ | k'
    · exact Or.inr (Or.inr hrow1)
    · exact Or.inl (lineDeadFiber_subsingleton M ω (k' + 1 + 1) (by omega))

/-- **THE HONEST TERMINAL STATEMENT OF THE STRIKE AT THE LINE DATUM.**  Given
the prime rows at weights `0` and `1`, the line datum carries the single-fold
orbit law at every weight — the WORLD law
`NativeGSTSingleFoldOrbitLaw (finiteLineWorld M) (lineDatum M ω)`, not the
family law.  (The same world law is already green at this datum through the
rotation letters — `native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree`,
GSTFiniteLinePointsGateDischarge.lean:206-217; the constructor route is the
fold-supply mechanism test, audit R5.) -/
theorem lineChart_orbitLaw_of_rows (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hrow1 : PrimeChartRow q (finiteLineWorld M) (lineDatum M ω) 1)
    (hrow0 : PrimeChartRow q (finiteLineWorld M) (lineDatum M ω) 0) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M) (lineDatum M ω) := by
  intro p
  exact chartCertificate_of_chartDischarge q (lineChart_discharge M ω q hrow1 hrow0 p)

/-- **THE CORRECTED PACKAGING (W1-F with per-chart world systems).**  A family
`data` identified with the line datum at the struck world (`hdata` — the
R2 seam: at the canonical datum this is the `hA/hbig/hcl` transport, and
`hbig` at `p = 1` is the Hodge statement of that datum at this world; nothing
is claimed there), the weight-`1` fold supply, the weight-`0` row, and the
off-world discharge on EACH world's OWN world system ⇒ `GSTHypothesis data`.
The off-world hypothesis is weaker than W1-F's `hoff`
(GSTWeaponPackaging.lean:465-467), which pinned every off-world row to
`(Unit, emptyWorlds Unit)` — that system is one admissible choice here. -/
theorem GSTHypothesis_of_lineChart_discharge (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hdata : data (finiteLineWorld M) = lineDatum M ω)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hrow0 : PrimeChartRow q (finiteLineWorld M) (lineDatum M ω) 0)
    (hoff : ∀ V : SmoothProjectiveComplexScheme, V ≠ finiteLineWorld M →
      ∀ p : ℕ, ChartDischarge q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTHypothesis_of_dischargePatch data q (finiteLineWorld M)
    (fun p => by
      rw [hdata]
      exact lineChart_discharge M ω q (lineOne_primeChartRow_of_supply M ω hω q hT1) hrow0 p)
    hoff

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTPerChartCertificate.cyclic_certificate_of_prime_recurrent_capacity
#check @GSTPerChartCertificate.prime_capacity_readout_of_prime_recurrent_capacity
#check @GSTPerChartCertificate.cyclic_certificate_of_liveCapacityChart
#check @GSTPerChartCertificate.PrimeCapacityRow
#check @GSTPerChartCertificate.cyclic_certificate_of_primeCapacityRow
#check @GSTPerChartCertificate.PrimeChartRow
#check @GSTPerChartCertificate.MonogenicChart
#check @GSTPerChartCertificate.ChartDischarge
#check @GSTPerChartCertificate.ChartCertificate
#check @GSTPerChartCertificate.GSTHypothesis_of_chartCertificates
#check @GSTPerChartCertificate.chartCertificate_of_chartDischarge
#check @GSTPerChartCertificate.GSTHypothesis_of_chartDischarge
#check @GSTPerChartCertificate.GSTHypothesis_of_primeChartRows
#check @GSTPerChartCertificate.GSTHypothesis_of_primeChartRows_via_readout
#check @GSTPerChartCertificate.chartDischarge_patch
#check @GSTPerChartCertificate.GSTHypothesis_of_dischargePatch
#check @GSTPerChartCertificate.canonical_prime_chart_discharge
#check @GSTPerChartCertificate.canonical_chartDischarge
#check @GSTPerChartCertificate.universal_GSTHypothesis_of_prime_discharge
#check @GSTPerChartCertificate.universal_hodgeConclusion_of_prime_discharge
#check @GSTPerChartCertificate.lineOne_cyclic_certificate_of_supply
#check @GSTPerChartCertificate.lineOne_cyclic_certificate_of_shiftLetterSupply
#check @GSTPerChartCertificate.lineOne_cyclic_certificate_of_blockPairLetters
#check @GSTPerChartCertificate.lineOne_cyclic_certificate_M_one
#check @GSTPerChartCertificate.lineOne_primeChartRow_of_supply
#check @GSTPerChartCertificate.lineChart_discharge
#check @GSTPerChartCertificate.lineChart_orbitLaw_of_rows
#check @GSTPerChartCertificate.GSTHypothesis_of_lineChart_discharge

#print axioms cyclic_certificate_of_prime_recurrent_capacity
#print axioms prime_capacity_readout_of_prime_recurrent_capacity
#print axioms cyclic_certificate_of_liveCapacityChart
#print axioms cyclic_certificate_of_primeCapacityRow
#print axioms GSTHypothesis_of_chartCertificates
#print axioms chartCertificate_of_chartDischarge
#print axioms GSTHypothesis_of_chartDischarge
#print axioms GSTHypothesis_of_primeChartRows
#print axioms GSTHypothesis_of_primeChartRows_via_readout
#print axioms chartDischarge_patch
#print axioms GSTHypothesis_of_dischargePatch
#print axioms canonical_chartDischarge
#print axioms universal_GSTHypothesis_of_prime_discharge
#print axioms universal_hodgeConclusion_of_prime_discharge
#print axioms lineOne_cyclic_certificate_of_supply
#print axioms lineOne_cyclic_certificate_of_shiftLetterSupply
#print axioms lineOne_cyclic_certificate_of_blockPairLetters
#print axioms lineOne_cyclic_certificate_M_one
#print axioms lineOne_primeChartRow_of_supply
#print axioms lineChart_discharge
#print axioms lineChart_orbitLaw_of_rows
#print axioms GSTHypothesis_of_lineChart_discharge

end GSTPerChartCertificate

end -- noncomputable section
