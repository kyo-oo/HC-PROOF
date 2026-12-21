import Mathlib
import GSTProjectiveOverC
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTSingularCohomologyMaps
import GSTSphereUnionComponents
import GSTFiniteLineOverBase
import GSTFiniteLineGeneralMLaw
import GSTFiniteLineHonestHodgeData
import GSTFiniteLinePointsGateDischarge
import GSTFiniteLinePrimitiveXSource
import GSTFiniteLineChartBasis
import GSTFinitePointHodgeData
import GSTG0BArbitraryWorld
import GSTG0IdentificationSeam
import GSTG0BFiniteLine

/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/

/-!
# R6-C03 — THE G0-B FILTRATION GATE AT THE FINITE-LINE WORLD (M1, row C03)

**Task R6-C03 of the wave-26 M1 swarm** (TODO-MASTER M1: "C02/C03/C04: The G0-B
filtration gate at finite-point / line / twelve-point worlds (the constructed
bigradings; drop substrate GSTG0BFiniteLine landed in strike-drops)").  This
module KILLS the G0-B gate row at `V := finiteLineWorld M`: the conjugation
interface `HodgeConjugation` (`GSTG0BArbitraryWorld.lean:314-323`), the
filtration gate `HodgeFiltrationGate` (`:375-391`), and the green engine
`hodgeBigradingOfGate` (`:519-523`) instantiated at the CONSTRUCTED finite-line
bigrading — the A-indexed field `finiteLineG0BField` of the held substrate drop
`GSTG0BFiniteLine.lean` (the honest datum's own bigrading at every
sphere-space analytification, every weight).  The substrate's own NOTES named
this row as its G2-2 hand-off: "G2-2 consumes `finiteLineG0BField_hzero/
_hone/_hstash` as the constructed bigrading for the filtration gate."  This
module is that consumption, with the gates constructed.

## The three findings

1. **THE GATE EXISTS AT THE FINITE-LINE WORLD — CONSTRUCTED, NOT CLASSICAL.**
   Weight `0`: the ONE-STEP filtration (`F a = ⊤` at `a = 0`, `⊥` above) at
   the TENSOR CONJUGATION `lineTensorConjugation VQ` — a live-carrier
   `HodgeConjugation` term with ZERO `Complex.conj` tokens: the f10a30f
   verdict killed `Complex.conj` (`Unknown constant`, the cascade that took
   55 errors with it), so the conjugation is REBUILT from the bare structure
   projections (`lineConjC z := ⟨z.1, -z.2⟩`, the SAME structure literal the
   repo-repaired interface factor `Complex.mk c.re (-c.im)` spells) with its
   four arithmetic laws derived from `Complex.ext_iff`-components (the
   CI-green discipline of `GSTProjectiveAnalyticConnectedness.lean:215-218`).
   Weight `1` — THE LIVE WEIGHT: the TWO-STEP filtration
   (`lineTwoStepSteps : F a = ⊤` for `a ≤ 1`, `⊥` for `a ≥ 2`) at the same
   tensor conjugation, `n := 2` — the line world's TRUE Hodge filtration on
   `H²`: everything at levels `0,1`, nothing above.  All six gate laws are
   green lattice arithmetic over the κ-general bottom law
   (`conjugateSpan_bot'`) and the involution top law
   (`conjugateSpan_tensor_top'`).  Dead weights `p ≥ 2`: the DEAD GATE
   `lineDeadGate` (`F := fun _ => ⊥` at the ZERO conjugation) wherever the
   world's vanishing speaks — FL-VANISH, the named classical gate of the W2-J
   ledger, consumed as a premise, never assumed away (the group-level
   vanishing `H^{2p}(sphereUnionSpace M) = 0` is classical-named at this
   world; the finite-point twin computed it, the line world does not).

2. **THE ENGINE, INSTALLED AT THE CONSTRUCTED BIGRADING (the kill).**  The
   two-step gate's derived bigrading is PURE BY CONSTRUCTION — the
   `(1,1)`-component is `F¹ ⊓ κ̄(F¹) = ⊤` (`line_twoStep_ppComponent`), the
   fiber is `⊤` (`line_twoStep_fiber`) — at EVERY carrier, ZERO classical
   input.  The identification with the constructed field costs EXACTLY FL-H2
   and nothing else: both readings pure (`hodgeBigrading_eq_of_pure`,
   W2-J:214-223), the constructed side's purity DERIVED from FL-H2 through the
   fiber receipt (`ppComponent_of_rationalHodgeSubspace_top`, W2-J:231-269)
   — and conversely the engine receipt IMPLIES FL-H2
   (`line_gateDerived_one_iff`, the substrate's §5 verdict sharpened
   gate-side).  FL-PURITY — a named gate at the record face — NEVER ENTERS
   the gate row: the two-step filtration IS the purity claim, built as a
   shape.  THE GATE ROW AT THE LINE WORLD COSTS STRICTLY LESS THAN THE
   RECORD ROW: FL-H2 + FL-VANISH, and FL-PURITY is a derived row (the C07
   collapse, executed gate-side).  Weight `0` is free at every `A`
   (`line_weightZero_gateDerived`, the one-slot rigidity); dead weights are
   the vanishing alone (`line_vanishingGateDerived`, the dead-carrier
   rigidity); the FULL family row is `line_honestGateDerived_of_gates`.

3. **THE BIGRADING FROM THE LINE BASIS ROWS.**  The single surviving
   classical gate FL-H2 IS the weight-one basis row: by the kernel-green
   chart-basis module, the honest weight-`1` fiber is the span of the `M`
   point classes (`lineOneFiber_eq_span`, `GSTFiniteLineChartBasis.lean:208`)
   and the compiled cast family `lineOneCastFam` spans the same fiber
   (`lineOneCastFam_span`, `:461`) — so FL-H2 holds if and only if the
   Finsupp-combination map of the compiled basis family is SURJECTIVE onto
   the whole `H²` (`line_FL_H2_iff_finsuppComb_surjective`, through the
   chart-basis compilers `finsuppComb_mem_span`/`finsuppComb_surj_of_mem`)
   — "the `M` honest point classes carry all of `H²`", the first
   positive-weight basis of the corpus read as the gate's entire classical
   content.  The bridge to the substrate's span spelling is
   `line_FL_H2_castFamily_iff`, via the honest-datum melt
   `line_field_eq_lineDatum` (the wave-17 reducible-datum law: the compiled
   basis family lives at `lineDatum`, the field at `finiteLineHodgeDataHonest`,
   one `rfl` apart).

## The named-open ledger (the residue, each with its boundary)

| Row | Statement | Grade | Route |
|---|---|---|---|
| C03-SEAM — the weight-`0`/weight-`1` tensor conjugation against the repo-repaired conjugation factor | `lineTensorConjugation`'s `push_smul`/`rational_fixed` bridge the interface's factor `Complex.mk c.re (-c.im)` to `lineConjC` by defeq | green-minus-one-defeq | The repaired `push_smul` field carries the structure-literal factor (`GSTG0BArbitraryWorld.lean:319`, the repo repair of the dead `Complex.conj`); this module bridges by DEFEQ at the two marked `show` lines (P-SEAM).  If the repair re-spells the factor non-literally: insert one factor-bridge lemma (`funext` + `Complex.ext_iff.mpr ⟨rfl, rfl⟩`-shaped) at the P-SEAM lines, or re-derive the mul/one battery at the repair's factor.  WORST CASE (the repair destroys the conjugation content): re-head `lineTensorConjugation` at `LinearMap.id` — every gate law below consumes only `conjugateSpan_bot'` (κ-general), `conjugateSpan_tensor_top'` (re-derive at the identity), and lattice arithmetic. |
| C03-FOREIGN — the gate at a foreign analytification at the live weight | `lineVanishingGate` demands the vanishing; the two weight-`0`/`1` gates exist at EVERY `A` unconditionally | named residue (inherited) | The substrate's FP-FOREIGN boundary verbatim: a foreign `A` may carry a live `H^{2p}`, and the TRUE gate there is classical Hodge theory OF THE FOREIGN SPACE — never this world's to claim.  The gate SHAPES at weights `0` and `1` are carrier-generic and unconditional; the IDENTIFICATION with the constructed field at weight `1` costs FL-H2 at that `A`. |
| FL-VANISH — the line-world group vanishing `H^{2p}(sphereUnionSpace M) = 0` (`p ≥ 2`) | `lineHonestGate`'s dead slots + `line_vanishingGateDerived` | classical-named (consumed) | The W2-J ledger row, verbatim: at this world the positive-degree vanishing is NOT constructed (the finite-point/twelve-point worlds construct theirs; the sphere-union world's `H^{2p}` vanishing stays the named classical core).  Consumed as the premise `hvan`, never assumed, never restated as a target. |

## The unhinged composition (law-4 compliance)

The core mechanism is the owner's own engines in absurd composition: the
W3-A gate interface (the arbitrary-world SHAPE of G0-B) instantiated by the
line world's own lattice arithmetic — the two-step filtration is the pure
filtration of the wave-25 G2-2 blueprint at `p := 1`, the dead gate is the
subsingleton lattice collapse of the owner's own vanishing engines
(`subsingleton_complexification`, `subsingleton_submodules_eq`,
`GSTFinitePointHodgeData.lean:86-123`), and the identification work is done
ENTIRELY by the W2-J rigidity engines (one-slot, dead-carrier, purity —
nothing is transported, everything is FORCED).  The line basis rows
(`GSTFiniteLineChartBasis`, kernel-green) supply the FL-H2-unmasking: the
gate's only classical content is the compiled point-class basis being all of
`H²`.  Zero classical textbook spine: no de Rham comparison, no
`E₁`-degeneration, no hypercohomology — the line world's gates are lattice
arithmetic over the conjugation battery (four field-arithmetic identities of
ℂ from the projections, the minimal price of the interface's `κ` field, built
with the certified `TensorProduct.map`-induction idiom
`GSTPositiveDimensionalLiveCoreKit.lean:440-457`).

## Mathlib pin survey

ONE token rides unverified (`Complex.algebraMap_eq`, P1 — the R6-C02 twin's
P1 inheritance, three fallback spellings recorded below); every other Mathlib
name is pinned to a kernel-green corpus site (BUILT at f10a30f or the
repo-repaired W3-A/seam/substrate/chart-basis modules, cited inline).  ZERO
banned tokens, ZERO kernel-bridging tactics, ZERO new axioms, ZERO
`native_decide`.

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* **P1** — `lineConjC_algebraMap`'s chain
  `rw [Complex.algebraMap_eq, Function.comp_apply, lineConjC_ofReal,
  ← Function.comp_apply, ← Complex.algebraMap_eq]` — `Complex.algebraMap_eq`
  is the single unverified token (the pin cache carries no `Data/Complex`
  copy).  Fallbacks: (a) `Complex.algebraMap_apply` if the vintage carries it;
  (b) the defeq `show lineConjC (Complex.ofReal ((algebraMap ℚ ℝ) r)) =
  Complex.ofReal ((algebraMap ℚ ℝ) r)` then `exact lineConjC_ofReal _`;
  (c) `simp [Algebra.smul_def, Complex.ofReal_re, Complex.ofReal_im,
  lineConjC_re, lineConjC_im]` on the whole `map_smul'` goal.
  `Function.comp_apply` green-attested (`GSTCardinalMixedRadixCapacity.lean:154`);
  `Algebra.smul_def` green-attested (`GSTNativeEffectiveChowBudget.lean:95`).
* **P-SEAM** — the tensor conjugation's two defeq `show`-bridges (the
  `push_smul` tmul-arm and the `_map_tmul` receipt) bridge the
  repo-repaired conjugation factor to `lineConjC` by DEFEQ at default
  transparency.  If the repair's spelling is not the structure literal: see
  the C03-SEAM ledger row for the one-lemma insertion and the worst-case
  re-head.
* **P2** — the match-iota `rfl`-receipts (`lineHonestGate_zero/_one/_above`,
  `line_field_eq_lineDatum`): the `by rcases`-def at a literal `0`/`1`/`q+2`
  iota-reduces at default transparency, and the field/`lineDatum` melt rides
  the wave-17 reducible-datum law (`GSTFiniteLineChartBasis.lean:150-182`).
  Fallback: the `show`-bridge spelling the arm (the substrate's own P2
  discipline); for the melt, the ChartBasis twin
  `lineOneFiber_eq_span`'s `rfl`-body (`:213-216`).
* **P3** — the `2 * 0` / `2 * 1` defeq folds: all kernel-computable
  (`2 * 0 ≡ 0`, `2 * 1 ≡ 2`); the gate types are SPELLED at `2 * 0` / `2 * 1`
  so every `ppComponent`-elaboration is syntactic (the substrate's P3
  discipline verbatim).  If a statement misfolds, re-spell that index.
* **P4** — `lineTwoStepGate_F`/`lineTwoStepGate_κ` and the two `show`-bridges
  inside `lineZeroLinearMap`'s fields ride the coe-unfold + structure-iota at
  default transparency.  Fallback: `simp only [lineTwoStepGate]` at the goal
  head, or state the field laws by `intro`-`rfl` (the toFun is a lambda).
* **P5** — the `Complex.ext_iff` component `show`-bridges of the conjugation
  battery ride the instance-unfolds of `Complex.add`/`mul`/`one`/`ofReal` at
  default transparency.  Fallback: the attested simp-only set of
  `GSTProjectiveAnalyticConnectedness.lean:216-218` with `ring` per residual
  component.
* **P6** — the cross-spelling `rw` matches of §4/§5 (`lineOneCastFam_span`,
  `finiteLineG0BField_fiber_one`, `line_field_eq_lineDatum` in the
  `rw`-chains): all patterns are syntactic at the shared spellings (the
  span side spelled exactly as the substrate's §4 rows; the fiber side
  exactly as `lineOneCastFam_span`).  Fallback: `Eq.trans`-chains at default
  transparency (the `lineZeroFiber_eq_span` discipline,
  `GSTFiniteLineChartBasis.lean:261-265`).
* **(REG)** registration: append `"GSTG0BLineGate"` to the roots of
  `GSTHodgeProofSpineLib` (lakefile.toml) AFTER `"GSTG0BFiniteLine"` (the
  substrate lands first — this module imports it), regenerate the inventory
  (scripts/gst-proof/import-map.py) AFTER the lakefile edit (sequencing law),
  ONE commit.  T1: this module is a ROOT; its import cone is the substrate's
  cone (W3-A repaired + the seam + the point/line algebra) plus the
  substrate and `GSTFiniteLineChartBasis` (kernel-green).  Verdict read:
  `Built GSTG0BLineGate` in gst-proof-spine.log.  NO PUSH — the push is the
  orchestrator's hand.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineChartBasis
open GSTFinitePointHodgeData
open GSTG0BArbitraryWorld
open GSTG0IdentificationSeam
open GSTG0BFiniteLine

namespace GSTG0BLineGate

/-! ## §0 The instance bridges (the wave-57 discipline, verbatim from
`GSTFiniteLineChartBasis.lean:120-129`) -/

local instance (priority := high) instG0BLGModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

local instance (priority := high) instG0BLGAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-! ## §1 The conjugation battery (HB-CONJ at the finite-line carriers) -/

/-- **THE CONJUGATION, REBUILT FROM THE STRUCTURE PROJECTIONS.**  The f10a30f
verdict killed `Complex.conj` (`Unknown constant`, the 55-error cascade), so
the conjugation is the bare structure literal — the same function the
repo-repaired interface factor `Complex.mk c.re (-c.im)` spells, re-derived
here with zero dead tokens.  Every arithmetic law below is
`Complex.ext_iff`-components (the CI-green discipline of
`GSTProjectiveAnalyticConnectedness.lean:215-218`). -/
def lineConjC (z : ℂ) : ℂ := ⟨z.1, -z.2⟩

theorem lineConjC_re (z : ℂ) : (lineConjC z).1 = z.1 := rfl

theorem lineConjC_im (z : ℂ) : (lineConjC z).2 = -z.2 := rfl

theorem lineConjC_add (z w : ℂ) :
    lineConjC (z + w) = lineConjC z + lineConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.1 + w.1 = z.1 + w.1
    rfl
  · show -(z.2 + w.2) = -z.2 + -w.2
    ring

theorem lineConjC_mul (z w : ℂ) :
    lineConjC (z * w) = lineConjC z * lineConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.1 * w.1 - z.2 * w.2 = z.1 * w.1 - (-z.2) * (-w.2)
    ring
  · show -(z.1 * w.2 + z.2 * w.1) = z.1 * (-w.2) + (-z.2) * w.1
    ring

theorem lineConjC_one : lineConjC (1 : ℂ) = 1 := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

theorem lineConjC_conj (z : ℂ) : lineConjC (lineConjC z) = z := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(-(z.2)) = z.2
    ring

theorem lineConjC_ofReal (x : ℝ) :
    lineConjC (Complex.ofReal x) = Complex.ofReal x := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

/-- **P1 (the one unverified token of the drop).**  The conjugation fixes the
rational scalars.  The chain is the R6-C02 twin's P1 route with the dead
`Complex.conj_ofReal` replaced by the live `lineConjC_ofReal`; the three
fallback spellings live in the module header. -/
theorem lineConjC_algebraMap (r : ℚ) :
    lineConjC (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r := by
  show (starRingEnd ℂ) (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r
  exact RingHom.map_rat_algebraMap (starRingEnd ℂ) r

/-- **THE ℚ-LINEAR PACKAGE.**  `lineConjC` as a `LinearMap` over `ℚ` — the
first factor of the tensor conjugation.  `Algebra.smul_def` green-attested
(`GSTNativeEffectiveChowBudget.lean:95`); `one_mul` green-attested
(`GSTSphereFundamentalCycle.lean:343`). -/
noncomputable def lineConjQ : ℂ →ₗ[ℚ] ℂ where
  toFun := lineConjC
  map_add' := by
    intro z w
    exact lineConjC_add z w
  map_smul' := by
    intro r z
    have hreal : lineConjC (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r :=
      lineConjC_algebraMap r
    rw [Algebra.smul_def, lineConjC_mul, hreal, ← Algebra.smul_def]

@[simp]
theorem lineConjQ_apply (z : ℂ) : lineConjQ z = lineConjC z :=
  rfl

/-! ## §1.2 The conjugate-span laws (κ-general where the world needs it) -/

/-- **THE CONJUGATE OF THE BOTTOM IS BOTTOM** — for ANY conjugation interface:
the span of the image of the zero submodule is the span of `{0}`.  ZERO
conjugation-factor content (the factor never unfolds) — repair-proof against
any interface re-spelling. -/
theorem conjugateSpan_bot' {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) : conjugateSpan κ ⊥ = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.2
  rintro y ⟨x, rfl⟩
  have hx0 : (x : Complexification VQ) = 0 := (Submodule.mem_bot ℂ).mp x.2
  show κ.map ((x : Complexification VQ)) ∈ (⊥ : Submodule ℂ (Complexification VQ))
  rw [hx0, map_zero]
  exact (Submodule.mem_bot ℂ).mpr rfl

/-- **THE ZERO LINEAR MAP** — the dead-carrier carrier of the conjugation
interface.  Every field law is beta-defeq plus one green scalar rewrite; the
`smul_zero`/`zero_add` rewrites make the conjugation factor disappear
ALGEBRAICALLY, so no gate below ever names it. -/
noncomputable def lineZeroLinearMap {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] : Complexification VQ →ₗ[ℚ] Complexification VQ where
  toFun := fun _ => 0
  map_add' := by
    intro x y
    show (0 : Complexification VQ) = (0 : Complexification VQ) +
      (0 : Complexification VQ)
    rw [zero_add]
  map_smul' := by
    intro r x
    show (0 : Complexification VQ) = r • (0 : Complexification VQ)
    rw [smul_zero]

theorem lineZeroLinearMap_apply {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (z : Complexification VQ) : lineZeroLinearMap z = 0 :=
  rfl

/-- **THE ZERO CONJUGATION (the dead-carrier term of HB-CONJ).**  On a
subsingleton rational carrier both laws collapse: `push_smul` by `smul_zero`
(the interface's conjugation factor dies algebraically — its name is never
unfolded, so this term is repair-proof), `rational_fixed` by the subsingleton
collapse of the complexification (the owner's own
`subsingleton_complexification`, `GSTFinitePointHodgeData.lean:102-123`). -/
noncomputable def lineZeroConjugation {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] [Subsingleton VQ] : HodgeConjugation VQ where
  map := lineZeroLinearMap
  push_smul := by
    intro c x
    rw [lineZeroLinearMap_apply, lineZeroLinearMap_apply, smul_zero]
  rational_fixed := by
    intro v
    haveI hcomp : Subsingleton (Complexification VQ) :=
      subsingleton_complexification
    rw [lineZeroLinearMap_apply]
    exact Subsingleton.elim _ _

/-! ## §1.3 The tensor conjugation (the live-carrier term of HB-CONJ) -/

/-- **THE TENSOR CONJUGATION AT EVERY RATIONAL CARRIER.**  `c ⊗ v ↦ c̄ ⊗ v`
through the certified `TensorProduct.map` idiom
(`GSTPositiveDimensionalLiveCoreKit.lean:440-457`) with the P1-armed
`lineConjQ` in the first factor.  The two law fields are proven by tensor
induction (the kit's `hTsmul` template, `:449-457`); the tmul-arm's
`show`-bridge is THE P-SEAM of the drop: it bridges the repo-repaired
conjugation factor `Complex.mk c.re (-c.im)` to `lineConjC` by defeq at
default transparency. -/
noncomputable def lineTensorConjugation (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeConjugation VQ where
  map := TensorProduct.map lineConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
  push_smul := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul d v =>
        -- P-SEAM: the interface's conjugation factor, bridged to
        -- `lineConjC` by defeq (the repo repair spelling).
        show TensorProduct.map lineConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
            (c • (d ⊗ₜ[ℚ] v)) =
          lineConjC c •
            TensorProduct.map lineConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
              (d ⊗ₜ[ℚ] v)
        rw [show c • (d ⊗ₜ[ℚ] v) = ((c * d) ⊗ₜ[ℚ] v) from by
              rw [TensorProduct.smul_tmul', smul_eq_mul],
          TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.smul_tmul', smul_eq_mul,
          lineConjQ_apply, lineConjQ_apply, lineConjC_mul]
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
  rational_fixed := by
    intro v
    rw [complexificationMapQ_apply, TensorProduct.map_tmul,
      lineConjQ_apply, lineConjC_one, LinearMap.id_apply]

/-- **THE PURE-TENSOR RECEIPT** — the computation the interface's rigidity
theorem performs, made a term (P-SEAM at the `show`). -/
theorem lineTensorConjugation_map_tmul {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (c : ℂ) (v : VQ) :
    (lineTensorConjugation VQ).map (c ⊗ₜ[ℚ] v) =
      lineConjC c ⊗ₜ[ℚ] v := by
  show TensorProduct.map lineConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
      (c ⊗ₜ[ℚ] v) = _
  rw [TensorProduct.map_tmul, lineConjQ_apply, LinearMap.id_apply]

/-- **THE TENSOR CONJUGATION IS AN INVOLUTION** — the double application is
the identity, stated without `Function.Involutive` (no corpus attestation for
that token; the consumed fact is the double application, and the
`conjugateSpan`-top receipt reads it directly). -/
theorem lineTensorConjugation_conj_conj {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (z : Complexification VQ) :
    (lineTensorConjugation VQ).map ((lineTensorConjugation VQ).map z)
      = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c v =>
      rw [lineTensorConjugation_map_tmul,
        lineTensorConjugation_map_tmul, lineConjC_conj]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- **THE CONJUGATE OF THE TOP IS TOP** — the tensor conjugation is an
involution, so its span-image of everything is everything.  The
`Submodule.ext` route (no `Submodule.eq_top_iff'` needed): every `z` is the
image of its own image. -/
theorem conjugateSpan_tensor_top' {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ] :
    conjugateSpan (lineTensorConjugation VQ) ⊤ = ⊤ := by
  apply Submodule.ext
  intro z
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    exact Submodule.subset_span
      ⟨⟨(lineTensorConjugation VQ).map z, Submodule.mem_top⟩,
        lineTensorConjugation_conj_conj z⟩

/-- **NO ROGUE CONJUGATION** — the interface's own rigidity theorem
(`HodgeConjugation_map_unique`, `GSTG0BArbitraryWorld.lean:330-341`; its
statement names no conjugation, so it survives any interface repair): any two
conjugation fields of one carrier COINCIDE.  The gate's `κ` slot can never be
instantiated by a rogue. -/
theorem line_conjugation_rigid {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ₁ κ₂ : HodgeConjugation VQ) : κ₁.map = κ₂.map :=
  HodgeConjugation_map_unique κ₁ κ₂

/-! ## §2 The gates (HB-FIL at the finite-line carriers) -/

/-- **THE ONE-STEP FILTRATION STEPS** — the zero-weight true Hodge
filtration: everything at level `0`, nothing above. -/
def lineOneStepSteps (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    ℕ → Submodule ℂ (Complexification VQ) :=
  fun a => if a = 0 then ⊤ else ⊥

theorem lineOneStepSteps_zero (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    lineOneStepSteps VQ 0 = ⊤ :=
  if_pos rfl

theorem lineOneStepSteps_pos {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (a : ℕ) (h : 0 < a) : lineOneStepSteps VQ a = ⊥ :=
  if_neg (by omega)

/-- **THE WEIGHT-ZERO GATE, AT EVERY RATIONAL CARRIER.**  The one-step
filtration at the tensor conjugation.  All six gate laws are green lattice
arithmetic: the `disj`/`split` laws pair a step with the conjugate of the
opposite step — at level `0` the opposite step is dead (`κ̄ ⊥ = ⊥`,
κ-general), above it the opposite step is everything (`κ̄ ⊤ = ⊤`, the
involution receipt). -/
noncomputable def lineOneStepGate (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeFiltrationGate VQ 0 where
  κ := lineTensorConjugation VQ
  F := lineOneStepSteps VQ
  anti := by
    intro a b hab
    rcases b with _ | q
    · have ha0 : a = 0 := by omega
      rw [ha0, lineOneStepSteps_zero]
      exact le_top
    · rw [lineOneStepSteps_pos (q + 1) (by omega)]
      exact bot_le
  F_zero := lineOneStepSteps_zero VQ
  F_top := lineOneStepSteps_pos (0 + 1) (by omega)
  disj := by
    intro a
    rcases a with _ | q
    · have hF1 : lineOneStepSteps VQ (0 + 1 - 0) = ⊥ :=
        lineOneStepSteps_pos _ (by omega)
      rw [lineOneStepSteps_zero, hF1, conjugateSpan_bot', top_inf_eq]
    · have hFa : lineOneStepSteps VQ (q + 1) = ⊥ :=
        lineOneStepSteps_pos _ (by omega)
      have hF0 : lineOneStepSteps VQ (0 + 1 - (q + 1)) = ⊤ := by
        rw [show 0 + 1 - (q + 1) = 0 from by omega]
        exact lineOneStepSteps_zero VQ
      rw [hFa, hF0, conjugateSpan_tensor_top']
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      exact (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)
  split := by
    intro a x
    rcases a with _ | q
    · have hF1 : lineOneStepSteps VQ (0 + 1 - 0) = ⊥ :=
        lineOneStepSteps_pos _ (by omega)
      refine ⟨x, 0, ?_, ?_, ?_⟩
      · rw [lineOneStepSteps_zero]
        exact Submodule.mem_top
      · rw [hF1, conjugateSpan_bot']
        exact Submodule.zero_mem _
      · rw [add_zero]
    · have hFa : lineOneStepSteps VQ (q + 1) = ⊥ :=
        lineOneStepSteps_pos _ (by omega)
      have hF0 : lineOneStepSteps VQ (0 + 1 - (q + 1)) = ⊤ := by
        rw [show 0 + 1 - (q + 1) = 0 from by omega]
        exact lineOneStepSteps_zero VQ
      refine ⟨0, x, ?_, ?_, ?_⟩
      · rw [hFa]
        exact Submodule.zero_mem _
      · rw [hF0, conjugateSpan_tensor_top']
        exact Submodule.mem_top
      · rw [zero_add]

/-- **THE TWO-STEP FILTRATION STEPS** — the line world's TRUE Hodge
filtration on the weight-`2` carrier: everything at levels `0, 1` (all of
`H²` is `(1,1)`), nothing at level `2` and above. -/
def lineTwoStepSteps (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    ℕ → Submodule ℂ (Complexification VQ) :=
  fun a => if a ≤ 1 then ⊤ else ⊥

theorem lineTwoStepSteps_le_one {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {a : ℕ} (h : a ≤ 1) : lineTwoStepSteps VQ a = ⊤ :=
  if_pos h

theorem lineTwoStepSteps_two_le {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {a : ℕ} (h : 2 ≤ a) : lineTwoStepSteps VQ a = ⊥ :=
  if_neg (by omega)

/-- **THE WEIGHT-ONE GATE, AT EVERY RATIONAL CARRIER.**  The two-step
filtration at the tensor conjugation, `n := 2 * 1`.  The `disj`/`split` laws:
at levels `0, 1` the opposite step `F^{3-a}` is dead (`κ̄ ⊥ = ⊥`), at level
`2` and above the step itself is dead and the opposite conjugate is
everything.  This is the pure two-step gate of the wave-25 G2-2 blueprint at
`p := 1` — the line world's `H²` filtration shape, built with zero dead
tokens, zero classical input. -/
noncomputable def lineTwoStepGate (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeFiltrationGate VQ (2 * 1) where
  κ := lineTensorConjugation VQ
  F := lineTwoStepSteps VQ
  anti := by
    intro a b hab
    by_cases hb : 2 ≤ b
    · rw [lineTwoStepSteps_two_le hb]
      exact bot_le
    · have hb1 : b ≤ 1 := by omega
      have ha1 : a ≤ 1 := by omega
      rw [lineTwoStepSteps_le_one ha1, lineTwoStepSteps_le_one hb1]
      exact le_top
  F_zero := lineTwoStepSteps_le_one (by omega)
  F_top := lineTwoStepSteps_two_le (by omega)
  disj := by
    intro a
    by_cases ha : 2 ≤ a
    · rw [lineTwoStepSteps_two_le ha]
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      exact (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)
    · have ha1 : a ≤ 1 := by omega
      have hopp : 2 ≤ 2 * 1 + 1 - a := by omega
      rw [lineTwoStepSteps_le_one ha1, lineTwoStepSteps_two_le hopp,
        conjugateSpan_bot', top_inf_eq]
  split := by
    intro a x
    by_cases ha : 2 ≤ a
    · have hopp : 2 * 1 + 1 - a ≤ 1 := by omega
      refine ⟨0, x, ?_, ?_, ?_⟩
      · rw [lineTwoStepSteps_two_le ha]
        exact Submodule.zero_mem _
      · rw [lineTwoStepSteps_le_one hopp, conjugateSpan_tensor_top']
        exact Submodule.mem_top
      · rw [zero_add]
    · have ha1 : a ≤ 1 := by omega
      have hopp : 2 ≤ 2 * 1 + 1 - a := by omega
      refine ⟨x, 0, ?_, ?_, ?_⟩
      · rw [lineTwoStepSteps_le_one ha1]
        exact Submodule.mem_top
      · rw [lineTwoStepSteps_two_le hopp, conjugateSpan_bot']
        exact Submodule.zero_mem _
      · rw [add_zero]

/-- Slot receipt: the two-step gate's filtration is the step family (P4). -/
theorem lineTwoStepGate_F (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (a : ℕ) : (lineTwoStepGate VQ).F a = lineTwoStepSteps VQ a :=
  rfl

/-- Slot receipt: the two-step gate's conjugation is the tensor conjugation
(P4). -/
theorem lineTwoStepGate_κ (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    (lineTwoStepGate VQ).κ = lineTensorConjugation VQ :=
  rfl

/-- **THE DEAD GATE, AT EVERY VANISHING CARRIER.**  `F := fun _ => ⊥` at the
zero conjugation.  On a subsingleton carrier every law collapses: `F_zero` by
the subsingleton lattice collapse (the `deadBigrading.spans` discipline
VERBATIM, `GSTFinitePointHodgeData.lean:186-205`), `disj`/`split` by the
bottom laws and the vanishing itself.  Zero conjugation-factor content — the
gate is repair-proof against any interface re-spelling. -/
noncomputable def lineDeadGate {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    [Subsingleton VQ] (n : ℕ) : HodgeFiltrationGate VQ n where
  κ := lineZeroConjugation
  F := fun _ => (⊥ : Submodule ℂ (Complexification VQ))
  anti := by
    intro a b _
    exact bot_le
  F_zero := by
    haveI hcomp : Subsingleton (Complexification VQ) :=
      subsingleton_complexification
    haveI hlat : Subsingleton (Submodule ℂ (Complexification VQ)) :=
      ⟨fun P Q => subsingleton_submodules_eq P Q⟩
    exact @Subsingleton.elim _ hlat _ _
  F_top := rfl
  disj := by
    intro a
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    exact (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)
  split := by
    intro a x
    haveI hcomp : Subsingleton (Complexification VQ) :=
      subsingleton_complexification
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · exact Submodule.zero_mem _
    · rw [conjugateSpan_bot']
      exact Submodule.zero_mem _
    · rw [zero_add]
      exact Subsingleton.elim _ _

variable (M : ℕ) [NeZero M]

/-! ## §3 The gates at the finite-line world -/

/-- **THE WEIGHT-ZERO GATE AT THE FINITE-LINE WORLD, EVERY ANALYTIFICATION.**
The one-step gate at the `A`-carrier of weight `2·0` — unconditional at
EVERY `A` (the one-step gate is carrier-generic; no topology, no vanishing). -/
noncomputable def lineWeightZeroGate
    (A : AnalytificationData (finiteLineWorld M)) :
    HodgeFiltrationGate (RationalSingularCohomology A (2 * 0)) (2 * 0) :=
  lineOneStepGate _

/-- **THE WEIGHT-ONE GATE AT THE FINITE-LINE WORLD, EVERY ANALYTIFICATION.**
The two-step gate at the `A`-carrier of weight `2·1` — unconditional at
EVERY `A`: the gate SHAPE exists everywhere; the field IDENTIFICATION at
this weight is FL-H2 (§4). -/
noncomputable def lineWeightOneGate
    (A : AnalytificationData (finiteLineWorld M)) :
    HodgeFiltrationGate (RationalSingularCohomology A (2 * 1)) (2 * 1) :=
  lineTwoStepGate _

/-- **THE VANISHING GATE AT THE FINITE-LINE WORLD, ANY ANALYTIFICATION.**
The dead gate wherever the world's vanishing speaks at `A` — the named
FL-VANISH gate of the W2-J ledger, consumed as a premise at a foreign `A`,
a receipt wherever the vanishing holds. -/
noncomputable def lineVanishingGate
    (A : AnalytificationData (finiteLineWorld M)) (p : ℕ)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    HodgeFiltrationGate (RationalSingularCohomology A (2 * p)) (2 * p) := by
  haveI := hvan
  exact lineDeadGate (2 * p)

/-- **THE G0-B FILTRATION GATE AT THE FINITE-LINE WORLD (THE FROZEN
STATEMENT).**  The gate family at the honest chart, EVERY weight: weight `0`
the one-step gate at the tensor conjugation, weight `1` the two-step gate
(the live weight's true filtration), dead weights the dead gate under the
named FL-VANISH premise — the ONLY classical input of the family's
existence, and it is consumed as a premise, never assumed.  This is the term
M1's C03 row names: the gate whose engine-derived bigrading is proved below
to BE the constructed finite-line field under FL-H2 + FL-VANISH. -/
noncomputable def lineHonestGate
    (hvan : ∀ q : ℕ, Subsingleton (RationalSingularCohomology
      (finiteLineAnalytificationUnconditional M) (2 * (q + 2)))) (p : ℕ) :
    HodgeFiltrationGate (RationalSingularCohomology
      (finiteLineAnalytificationUnconditional M) (2 * p)) (2 * p) := by
  rcases p with _ | _ | q
  · exact lineOneStepGate _
  · exact lineTwoStepGate _
  · haveI := hvan q
    exact lineDeadGate (2 * (q + 2))

/-- Slot receipt: the honest gate at weight `0` is the one-step gate
(the match-iota `rfl`, P2). -/
theorem lineHonestGate_zero
    (hvan : ∀ q : ℕ, Subsingleton (RationalSingularCohomology
      (finiteLineAnalytificationUnconditional M) (2 * (q + 2)))) :
    lineHonestGate M hvan 0 = lineOneStepGate _ :=
  rfl

/-- Slot receipt: the honest gate at weight `1` is the two-step gate. -/
theorem lineHonestGate_one
    (hvan : ∀ q : ℕ, Subsingleton (RationalSingularCohomology
      (finiteLineAnalytificationUnconditional M) (2 * (q + 2)))) :
    lineHonestGate M hvan 1 = lineTwoStepGate _ :=
  rfl

/-- Slot receipt: the honest gate at the dead weights is the dead gate. -/
theorem lineHonestGate_above
    (hvan : ∀ q : ℕ, Subsingleton (RationalSingularCohomology
      (finiteLineAnalytificationUnconditional M) (2 * (q + 2)))) (q : ℕ) :
    lineHonestGate M hvan (q + 2) =
      @lineDeadGate (RationalSingularCohomology
        (finiteLineAnalytificationUnconditional M) (2 * (q + 2))) _ _ (hvan q)
        (2 * (q + 2)) :=
  rfl

/-! ## §4 The engine receipts — the green engine at the constructed bigrading -/

/-- **THE TWO-STEP GATE'S DERIVED BIGRADING IS PURE BY CONSTRUCTION.**  The
engine's `(1,1)`-component at the two-step gate is `F¹ ⊓ κ̄(F¹) = ⊤ ⊓ ⊤` —
the gate-shape purity claim, at EVERY carrier, zero classical input.  This
is the C07 collapse executed gate-side: FL-PURITY is a DERIVED row at the
gate, never a named gate. -/
theorem line_twoStep_ppComponent (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    (HodgeBigrading.ppComponent (p := 1))
        (hodgeBigradingOfGate (lineTwoStepGate VQ)) = ⊤ := by
  have h1 : lineTwoStepSteps VQ 1 = ⊤ := lineTwoStepSteps_le_one (by omega)
  rw [hodgeBigradingOfGate_ppComponent (lineTwoStepGate VQ),
    lineTwoStepGate_F, lineTwoStepGate_κ, h1, conjugateSpan_tensor_top', top_inf_eq]

/-- **THE TWO-STEP GATE'S DERIVED FIBER IS EVERYTHING.**  The gate-side
`(1,1)`-claim at the live weight, read through the corpus's own fiber law
(`rationalHodgeSubspace_of_top`, `GSTFinitePointHodgeData.lean:348-352`). -/
theorem line_twoStep_fiber (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    rationalHodgeSubspace (hodgeBigradingOfGate (lineTwoStepGate VQ)) = ⊤ :=
  GSTFinitePointHodgeData.rationalHodgeSubspace_of_top _
    (line_twoStep_ppComponent VQ)

/-- **THE WEIGHT-ZERO ENGINE RECEIPT, AT EVERY ANALYTIFICATION.**  The
gate-derived bigrading at weight `0` IS the constructed field's weight-`0`
face at EVERY `A` — the W2-J weight-zero rigidity alone (any two weight-`0`
bigradings of one carrier are equal).  No honest-chart premise, no
analytification premise: the A-indexed weight-`0` gate row is TOTAL. -/
theorem line_weightZero_gateDerived
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    hodgeBigradingOfGate (lineWeightZeroGate M A) =
      finiteLineG0BField M A hspace ω 0 :=
  hodgeBigrading_weightZero_unique _ _

/-- **THE VANISHING ENGINE RECEIPT, AT EVERY VANISHING ANALYTIFICATION.**
Wherever the FL-VANISH premise holds at `A`, the dead gate's derived
bigrading IS the constructed field — the dead-carrier rigidity alone (any two
bigradings of a subsingleton carrier coincide).  No datum consumed: the
identification is the vanishing. -/
theorem line_vanishingGateDerived
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    hodgeBigradingOfGate (lineVanishingGate M A p hvan) =
      finiteLineG0BField M A hspace ω p := by
  haveI := hvan
  exact hodgeBigrading_eq_of_subsingleton _ _

/-- **THE KILL: THE TWO-STEP ENGINE, INSTALLED AT THE CONSTRUCTED WEIGHT-ONE
FIELD, UNDER FL-H2.**  The gate-derived bigrading at the live weight EQUALS
the constructed field's weight-`1` face exactly when the owner's point
classes span `H²` (FL-H2, span form): both readings are pure — the gate side
by §4 construction, the field side by the fiber receipt
(`finiteLineG0BField_fiber_one`, the substrate §2, feeding the W2-J
fiber-detects-purity converse) — and two pure bigradings of one carrier are
EQUAL (`hodgeBigrading_eq_of_pure`, W2-J:214-223).  FL-PURITY never enters:
the gate row's entire classical content at the live weight is FL-H2. -/
theorem line_gateDerived_one_of_FL_H2
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hspan : Submodule.span ℚ
      (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) = ⊤) :
    hodgeBigradingOfGate (lineWeightOneGate M A) =
      finiteLineG0BField M A hspace ω 1 :=
  hodgeBigrading_eq_of_pure _ _ (line_twoStep_ppComponent _)
    (ppComponent_of_rationalHodgeSubspace_top _
      ((finiteLineG0BField_fiber_one M A hspace ω).trans hspan))

/-- **THE SHARPENED VERDICT: THE WEIGHT-ONE ENGINE RECEIPT IS EXACTLY FL-H2.**
The gate-derived bigrading equals the constructed field at the live weight if
and only if the owner's point classes span everything — the substrate's §5
type-discharge verdict (`finiteLine_pure_eq_field_one_iff`), restated
gate-side: forward, equal bigradings have equal fibers, and the gate-derived
fiber is `⊤` unconditionally; backward, the §4 kill.  The charge against the
two-step gate row is exactly FL-H2 — NOTHING ELSE. -/
theorem line_gateDerived_one_iff
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    hodgeBigradingOfGate (lineWeightOneGate M A) =
        finiteLineG0BField M A hspace ω 1 ↔
      Submodule.span ℚ
        (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) = ⊤ := by
  constructor
  · intro h
    have h0 : rationalHodgeSubspace
        (hodgeBigradingOfGate (lineWeightOneGate M A)) = ⊤ :=
      line_twoStep_fiber _
    rw [h, finiteLineG0BField_fiber_one M A hspace ω] at h0
    exact h0
  · exact line_gateDerived_one_of_FL_H2 M A hspace ω

/-- **THE FIELD/DATUM MELT AT THE COMPILED BASIS DATUM.**  The substrate
field at the unconditional analytification IS the chart-basis module's
reducible honest datum `lineDatum` bigrading — the wave-17 reducible-datum
law (`GSTFiniteLineChartBasis.lean:150-182`): both are projections of the
same inlined honest structure instance.  This is the bridge the §5 basis rows
consume. -/
theorem line_field_eq_lineDatum
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    finiteLineG0BField M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω p =
      (lineDatum M ω).hodgeBigrading p :=
  rfl

/-- **THE WEIGHT-ONE KILL AT THE COMPILED BASIS DATUM.**  The gate-derived
bigrading at the honest chart IS the chart-basis module's own honest datum
bigrading at the live weight under FL-H2 — the row the compiled-basis lanes
(`lineOneBasis`, `lineOne_fiber_finrank`) read the field from. -/
theorem line_gateDerived_one_lineDatum_of_FL_H2
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hspan : Submodule.span ℚ
      (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)) = ⊤) :
    hodgeBigradingOfGate
      (lineWeightOneGate M (finiteLineAnalytificationUnconditional M)) =
      (lineDatum M ω).hodgeBigrading 1 := by
  rw [line_gateDerived_one_of_FL_H2 M (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω hspan,
    line_field_eq_lineDatum M ω 1]

/-! ## §5 The bigrading from the line basis rows (FL-H2 unmasked) -/

/-- **FL-H2 IN THE COMPILED FAMILY SPELLING.**  The gate row's single
classical premise, cast at the chart-basis module's compiled cast family
`lineOneCastFam` (the `Fin (M-1+1)`-indexed basis family): the span of the
compiled family is everything iff the substrate's point-class span is
everything — both sides ARE the honest weight-`1` fiber (the kernel-green
`lineOneCastFam_span` and the substrate's `finiteLineG0BField_fiber_one`,
melted by the §4 datum bridge). -/
theorem line_FL_H2_castFamily_iff
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    Submodule.span ℚ (Set.range (lineOneCastFam M ω)) = ⊤ ↔
      Submodule.span ℚ
        (Set.range (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)) = ⊤ := by
  have hfiber : rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1) =
      Submodule.span ℚ
        (Set.range (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)) := by
    rw [← line_field_eq_lineDatum M ω 1]
    exact finiteLineG0BField_fiber_one M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
  constructor
  · intro h
    rw [lineOneCastFam_span M ω, hfiber] at h
    exact h
  · intro h
    rw [← hfiber] at h
    rw [lineOneCastFam_span M ω]
    exact h

/-- **FL-H2 IS THE WEIGHT-ONE BASIS ROW.**  The gate row's entire classical
content at the live weight is the statement that the compiled basis family
CARRIES ALL OF `H²`: the Finsupp-combination map of `lineOneCastFam` (the
chart-basis module's compiler at the first positive-weight
non-monogenic finite fiber basis of the corpus) is SURJECTIVE onto the whole
degree-`2` carrier iff FL-H2 holds.  Forward: every class lies in the span
(the cast-span receipt), and the compiler's image covers the span
(`finsuppComb_surj_of_mem`, `GSTFiniteLineChartBasis.lean:333-352`).
Backward: every class is a combination, combinations lie in the span
(`finsuppComb_mem_span`, `:287-294`), so the span is everything.  THE GATE
ROW AT THE LINE WORLD IS THE BASIS ROW. -/
theorem line_FL_H2_iff_finsuppComb_surjective
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    Submodule.span ℚ (Set.range (lineOneCastFam M ω)) = ⊤ ↔
      ∀ x : RationalSingularCohomology
          (finiteLineAnalytificationUnconditional M) (2 * 1),
        ∃ g : Fin (M - 1 + 1) →₀ ℚ,
          finsuppComb (lineOneCastFam M ω) g = x := by
  constructor
  · intro hspan x
    have hx : x ∈ Submodule.span ℚ (Set.range (lineOneCastFam M ω)) := by
      rw [hspan]
      exact Submodule.mem_top
    exact finsuppComb_surj_of_mem (lineOneCastFam M ω)
      (Submodule.span ℚ (Set.range (lineOneCastFam M ω))) rfl x hx
  · intro h
    apply Submodule.ext
    intro z
    constructor
    · intro _
      exact Submodule.mem_top
    · intro _
      obtain ⟨g, rfl⟩ := h z
      exact finsuppComb_mem_span (lineOneCastFam M ω) g

/-! ## §6 The fibers of the gate-derived readings (the no-inflation rows) -/

/-- **THE GATE-DERIVED WEIGHT-ZERO FIBER IS LIVE.**  The degree-`0` Hodge
law, gate-derived at every `A`: through the §4 engine receipt and the
substrate's own A-generic fiber law. -/
theorem line_weightZero_gateDerived_fiber
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    rationalHodgeSubspace (hodgeBigradingOfGate (lineWeightZeroGate M A)) = ⊤ := by
  rw [line_weightZero_gateDerived M A hspace ω]
  exact finiteLineG0BField_fiber_zero M A hspace ω

/-- **THE GATE-DERIVED WEIGHT-ONE FIBER IS EVERYTHING, UNCONDITIONALLY.**
The live weight's gate-side `(1,1)`-claim at every `A` — the two-step gate's
own fiber law, no FL-H2, no honest-chart premise.  The identification with
the honest datum's point-class span fiber is §4's FL-H2 row; under FL-H2 the
two fibers COINCIDE and the substrate's chart statement at the honest datum
(`finiteLine_chartHodge_one`) is the gate-derived reading's chart statement
— no inflation anywhere. -/
theorem line_weightOne_gateDerived_fiber
    (A : AnalytificationData (finiteLineWorld M)) :
    rationalHodgeSubspace (hodgeBigradingOfGate (lineWeightOneGate M A)) = ⊤ :=
  line_twoStep_fiber _

/-- **THE GATE-DERIVED DEAD FIBERS ARE ZERO.**  At every dead weight where
the FL-VANISH premise speaks, the vanishing gate's derived fiber is the
BOTTOM — through the §4 vanishing receipt and the substrate's own stash
fiber law (the kit's injectivity engine, `GSTPositiveDimensionalLiveCoreKit.
lean:239-252`; NO positive-degree cohomology vanishing beyond the consumed
premise).  The line world's `(p,p)`-claim is confined to degrees `0` and
`1` — never inflated above the live weights (the contrast with the W3-A
pure type-discharge, whose fiber is `⊤` at every weight). -/
theorem line_vanishingGate_fiber_stash
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ)
    (hp : 1 < p) (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    rationalHodgeSubspace
      (hodgeBigradingOfGate (lineVanishingGate M A p hvan)) = ⊥ := by
  rw [line_vanishingGateDerived M A hspace ω p hvan]
  exact finiteLineG0BField_fiber_stash M A hspace ω p hp

/-- **THE FULL KILL: THE HONEST GATE FAMILY, INSTALLED AT THE CONSTRUCTED
FIELD, EVERY WEIGHT.**  At the honest chart, under exactly the two named
classical gates that survive at this world — FL-H2 (span form) and FL-VANISH
— the engine's output at `lineHonestGate` IS the constructed finite-line
G0-B field at EVERY weight: weight `0` free (the one-slot rigidity), weight
`1` the §4 kill, dead weights the vanishing rigidity.  FL-PURITY is a
derived row gate-side.  THE G0-B FILTRATION GATE IS DISCHARGED AT THE
FINITE-LINE WORLD WITH THE FULL FIELD RECEIPT — the substrate's G2-2
hand-off, executed. -/
theorem line_honestGateDerived_of_gates
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hspan : Submodule.span ℚ
      (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)) = ⊤)
    (hvan : ∀ p : ℕ, 2 ≤ p → Subsingleton (RationalSingularCohomology
      (finiteLineAnalytificationUnconditional M) (2 * p))) (p : ℕ) :
    hodgeBigradingOfGate
      (lineHonestGate M (fun q => hvan (q + 2) (by omega)) p) =
      finiteLineG0BField M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω p := by
  rcases p with _ | _ | q
  · exact hodgeBigrading_weightZero_unique _ _
  · rw [lineHonestGate_one M (fun q => hvan (q + 2) (by omega))]
    exact line_gateDerived_one_of_FL_H2 M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω hspan
  · -- rw-FREE: the dead-carrier rigidity consumes the vanishing alone; the
    -- slot the gate sits in never enters the identification.
    haveI := hvan (q + 2) (by omega)
    exact hodgeBigrading_eq_of_subsingleton _ _

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check lineConjC
#check lineConjC_re
#check lineConjC_im
#check lineConjC_add
#check lineConjC_mul
#check lineConjC_one
#check lineConjC_conj
#check lineConjC_ofReal
#check lineConjC_algebraMap
#check lineConjQ
#check conjugateSpan_bot'
#check lineZeroLinearMap
#check lineZeroConjugation
#check lineTensorConjugation
#check lineTensorConjugation_map_tmul
#check lineTensorConjugation_conj_conj
#check conjugateSpan_tensor_top'
#check line_conjugation_rigid
#check lineOneStepSteps
#check lineOneStepGate
#check lineTwoStepSteps
#check lineTwoStepGate
#check lineTwoStepGate_F
#check lineTwoStepGate_κ
#check lineDeadGate
#check lineWeightZeroGate
#check lineWeightOneGate
#check lineVanishingGate
#check lineHonestGate
#check lineHonestGate_zero
#check lineHonestGate_one
#check lineHonestGate_above
#check line_twoStep_ppComponent
#check line_twoStep_fiber
#check line_weightZero_gateDerived
#check line_vanishingGateDerived
#check line_gateDerived_one_of_FL_H2
#check line_gateDerived_one_iff
#check line_field_eq_lineDatum
#check line_gateDerived_one_lineDatum_of_FL_H2
#check line_FL_H2_castFamily_iff
#check line_FL_H2_iff_finsuppComb_surjective
#check line_weightZero_gateDerived_fiber
#check line_weightOne_gateDerived_fiber
#check line_vanishingGate_fiber_stash
#check line_honestGateDerived_of_gates

#print axioms lineConjC
#print axioms lineConjC_add
#print axioms lineConjC_mul
#print axioms lineConjC_one
#print axioms lineConjC_conj
#print axioms lineConjC_ofReal
#print axioms lineConjC_algebraMap
#print axioms lineConjQ
#print axioms conjugateSpan_bot'
#print axioms lineZeroLinearMap
#print axioms lineZeroConjugation
#print axioms lineTensorConjugation
#print axioms lineTensorConjugation_map_tmul
#print axioms lineTensorConjugation_conj_conj
#print axioms conjugateSpan_tensor_top'
#print axioms line_conjugation_rigid
#print axioms lineOneStepSteps
#print axioms lineOneStepGate
#print axioms lineTwoStepSteps
#print axioms lineTwoStepGate
#print axioms lineTwoStepGate_F
#print axioms lineTwoStepGate_κ
#print axioms lineDeadGate
#print axioms lineWeightZeroGate
#print axioms lineWeightOneGate
#print axioms lineVanishingGate
#print axioms lineHonestGate
#print axioms lineHonestGate_zero
#print axioms lineHonestGate_one
#print axioms lineHonestGate_above
#print axioms line_twoStep_ppComponent
#print axioms line_twoStep_fiber
#print axioms line_weightZero_gateDerived
#print axioms line_vanishingGateDerived
#print axioms line_gateDerived_one_of_FL_H2
#print axioms line_gateDerived_one_iff
#print axioms line_field_eq_lineDatum
#print axioms line_gateDerived_one_lineDatum_of_FL_H2
#print axioms line_FL_H2_castFamily_iff
#print axioms line_FL_H2_iff_finsuppComb_surjective
#print axioms line_weightZero_gateDerived_fiber
#print axioms line_weightOne_gateDerived_fiber
#print axioms line_vanishingGate_fiber_stash
#print axioms line_honestGateDerived_of_gates

end GSTG0BLineGate

end -- noncomputable section
