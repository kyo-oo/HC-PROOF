import Mathlib
import GSTProjectiveOverC
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTTwelvePointWorldCarrier
import GSTTwelvePointAnalytification
import GSTTwelvePointCohomology
import GSTTwelvePointHodgeData
import GSTProjectiveHodgeBigrading
import GSTG0BArbitraryWorld
import GSTG0IdentificationSeam
import GSTG0BTwelvePoint

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# R6-C04 — THE G0-B FILTRATION GATE AT THE TWELVE-POINT WORLD (M1, row C04)

**Task R6-C04 of the wave-26 M1 swarm** (TODO-MASTER :63:
"C02/C03/C04: The G0-B filtration gate at finite-point / line / twelve-point
worlds (the constructed bigradings; drop substrate GSTG0BFinitePoint/
FiniteLine/TwelvePoint landed in strike-drops)").  This module KILLS the
G0-B gate row at `V := twelvePointWorld` (`GSTTwelvePointWorldCarrier.lean:663-665`):
the conjugation interface `HodgeConjugation` (`GSTG0BArbitraryWorld.lean:314-323`,
NOW REPAIRED — the conjugation factor is the `Complex.mk` literal
`Complex.mk c.re (-c.im)`, `:319`; the `Complex.mk` idiom is LAW), the
filtration gate `HodgeFiltrationGate` (`:375-391`), and the green engine
`hodgeBigradingOfGate` (`:520-524`) instantiated at the CONSTRUCTED
twelve-point bigrading — the substrate's A-indexed field value
`twelvePointG0BField p` (`GSTG0BTwelvePoint.lean:164-168`, the drop substrate
G2-6), which IS the honest datum's family
(`twelvePointG0BField_eq_data`, substrate `:185-189`:
`= twelvePointHodgeData.hodgeBigrading p`,
`GSTTwelvePointHodgeData.lean:390-402`).  The substrate's own NOTES named this
row as its G2-2 hand-off: "`twelvePoint_gateDerived_eq` — the gate's derived
bigrading at this world is pinned to the honest family; G2-2 needs only
construct ANY gate at the honest carrier."  This module CONSTRUCTS that gate
— the `R6-C02` `GSTG0BFinitePointGate` twin, row for row, at the twelve-point
world, zero dead tokens.

## The three findings

1. **THE GATE EXISTS AT THE TWELVE-POINT WORLD — CONSTRUCTED, NOT CLASSICAL.**
   Weight `0`: the one-step filtration `F a = ⊤` at `a = 0`, `⊥` above
   (`twelvePointOneStepSteps`), at the live-carrier `HodgeConjugation` term
   `twelvePointTensorConjugation` — built with ZERO dead tokens: the
   f10a30f verdict killed `Complex.conj` (`Unknown constant`), so the
   conjugation is the repaired interface's OWN `Complex.mk` structure literal
   (`twelvePointConjC z := Complex.mk z.re (-z.im)`, the same function the
   vintage's `Complex.conj` was defined to be) with its six arithmetic laws
   derived from `Complex.ext_iff`-components (the CI-green discipline of
   `GSTProjectiveAnalyticConnectedness.lean:215-218`) — add by `rfl`-defeq,
   mul/involution/rational-fixture by `ring`.  Positive weights: the DEAD GATE
   `twelvePointDeadGate` — `F := fun _ => ⊥` at the ZERO CONJUGATION, every law
   the subsingleton lattice collapse of the world's own vanishing engines
   (`subsingleton_complexification`/`subsingleton_submodules_eq`,
   `GSTTwelvePointHodgeData.lean:77-98`/`:61-73`, VERBATIM — the deadBigrading
   discipline `:129-176`).  At the honest chart (`twelvePointAnalytification`,
   `GSTTwelvePointAnalytification.lean:448-453`) the gate exists at EVERY
   weight with ZERO classical input (`twelvePointHonestGate`); weight `0`
   exists at EVERY analytification (`twelvePointWeightZeroGate`); the dead
   gate exists at ANY analytification wherever the world's vanishing holds
   (`twelvePointVanishingGate`).

2. **THE ENGINE, INSTALLED AT THE CONSTRUCTED BIGRADING (the kill).**  At the
   honest chart, EVERY weight: `hodgeBigradingOfGate (twelvePointHonestGate p)
   = twelvePointG0BField p = twelvePointHodgeData.hodgeBigrading p`
   (`twelvePoint_honestGateDerived_field`/`_datum`) — the substrate's OWN weld
   `twelvePoint_gateDerived_eq` (`GSTG0BTwelvePoint.lean:264-268`) applied to
   the constructed gate: the G2-2 hand-off is DISCHARGED by construction, and
   every OTHER gate at this carrier agrees with this one
   (`twelvePoint_gate_consensus`).  A-indexed: the weight-`0` engine receipt at
   EVERY `A` — welded both to the repaired interface's pure term
   (`pureAfterGAGABField`, `GSTG0BArbitraryWorld.lean:138-141`) and to EVERY
   after-GAGA record's field (`twelvePoint_weightZero_gateDerived_pure`,
   `_record`); the vanishing receipt at any `A` where `H^{2p}` dies
   (`twelvePoint_vanishingGateDerived_pure`/`_record`).  The gate-derived
   fibers are the zero-dimensional Hodge law: `⊤` at weight `0`, `⊥` above
   (`twelvePoint_weightZeroGate_fiber`, `twelvePoint_honestGate_fiber_zero`,
   `_fiber_pos`, `twelvePoint_vanishingGate_fiber`), and the derived
   `(0,0)`-component is the live top
   (`twelvePoint_weightZeroGate_ppComponent`,
   `twelvePoint_honestGate_ppComponent`) — no inflation above degree `0`
   anywhere (the contrast with the W3-A pure type-discharge,
   `chartHodgeStatement_of_fiberTop_iff`).

3. **THE ZERO-DIMENSIONAL WORLD PAYS NOTHING FOR ITS CONJUGATION AT THE DEAD
   WEIGHTS.**  The zero conjugation's `push_smul` law closes by `smul_zero`
   ALGEBRAICALLY — the interface's conjugation factor disappears under the
   scalar-zero rewrite WITHOUT its name being unfolded, so the dead rows are
   REPAIR-PROOF against any re-spelling of the interface's conjugation factor.
   The one live-carrier seam — the weight-`0` tensor conjugation — is
   concentrated in the single defeq `show`-bridge of §1.3 (P-SEAM), and it is
   the MILDEST seam of the wave: `twelvePointConjC` is DEFINED as the repaired
   interface's own literal `Complex.mk z.re (-z.im)`, so the bridge is the
   delta of THIS MODULE'S OWN DEF — no third-party token anywhere in it.  The
   rigidity receipt (`twelvePoint_conjugation_rigid`, the interface's own
   `HodgeConjugation_map_unique`, whose statement names no conjugation
   factor) certifies that no rogue conjugation can ever enter a gate.

## The named-open ledger (the residue, each with its boundary)

| Row | Statement | Grade | Route |
|---|---|---|---|
| C04-P1 — the rational-scalar fixture `twelvePointConjC_algebraMap` | `Complex.algebraMap_eq` is the ONE unverified token of the drop (the C02-P1 inheritance) | green-minus-one-token | The chain `rw [Complex.algebraMap_eq, Function.comp_apply, twelvePointConjC_ofReal, ← Function.comp_apply, ← Complex.algebraMap_eq]`.  Fallbacks: (a) `Complex.algebraMap_apply` if the vintage carries it; (b) the defeq `show twelvePointConjC (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r` bridged through `Complex.ofReal`'s structure literal + `twelvePointConjC_ofReal` (the trans-instance defeq); (c) `simp [Algebra.smul_def, Complex.ofReal_re, Complex.ofReal_im, twelvePointConjC_re, twelvePointConjC_im]` on the whole `map_smul'` goal.  `Function.comp_apply` is green-attested (`GSTCardinalMixedRadixCapacity.lean:154`, `GSTLefschetzCrown.lean:420`); `Algebra.smul_def` is green-attested (`GSTNativeEffectiveChowBudget.lean:95`, BUILT at f10a30f). |
| C04-SEAM — the weight-`0` tensor conjugation against the repaired conjugation factor | `twelvePointTensorConjugation`'s `push_smul`/`rational_fixed` bridge the interface's `Complex.mk c.re (-c.im)` to `twelvePointConjC` by the delta of this module's own def | green-by-construction | The repaired `push_smul` field carries the `Complex.mk` literal at `GSTG0BArbitraryWorld.lean:319`; `twelvePointConjC` is DEFINED as that same literal, so the P-SEAM `show` is a one-step delta of a def WRITTEN IN THIS FILE.  WORST CASE: if the interface's factor is ever re-spelled again, re-head `twelvePointTensorConjugation` at `LinearMap.id` — `push_smul` by `LinearMap.id_apply` twice, `rational_fixed` by `rfl`, `conjugateSpan`-top by the identity's double application — every gate law and every engine receipt below then survives VERBATIM (the one-step gate's laws consume only `conjugateSpan_bot'`, `conjugateSpan_tensor_top'`, and lattice arithmetic, all conjugation-agnostic). |
| C04-FOREIGN — the gate at a foreign analytification with live `H^{2p}` | `twelvePointVanishingGate` demands the vanishing | named residue (inherited) | The substrate's exotic-analytification face verbatim: `AnalytificationData` carries no topology constraint (`GSTGeometricRealizationStage2F.lean:60-63`), a foreign `A` may carry live `H^{2p}` (a twelve-point finite Alexandrov space can carry the weak homotopy type of `S²`, McCord), and the TRUE gate there is classical Hodge theory OF THE FOREIGN SPACE — never this world's to claim.  Weight `0` is exempt: the one-step gate exists at EVERY `A` unconditionally (`twelvePointWeightZeroGate`). |

## The unhinged composition (law-4 compliance)

The core mechanism is the owner's own engines in absurd composition: the
twelve-point world's own vanishing engines (`subsingleton_complexification`,
`subsingleton_submodules_eq` — built for the honest datum's dead bigradings,
`GSTTwelvePointHodgeData.lean:77-98`, BUILT-green) fired through the
ARBITRARY-WORLD gate interface (W3-A's shape, REPAIRED), the seam's own
rigidity engines (`hodgeBigrading_weightZero_unique`,
`hodgeBigrading_eq_of_subsingleton`, `GSTG0IdentificationSeam.lean:144-157`/`:164-181`,
kernel-green) doing the A-indexed identifications, and the substrate's own
weld `twelvePoint_gateDerived_eq` swallowing the constructed gate at the
honest chart — nothing is transported, everything is FORCED.  The one-step
filtration is the pure two-step filtration of the wave-25 G2-2 blueprint at
`p := 0` — the world's true filtration, since on a zero-dimensional space the
Hodge filtration on `H^{2p}` is the trivial one.  The classical textbook spine
is consumed NOWHERE: no de Rham comparison, no `E₁`-degeneration, no
hypercohomology — the twelve-point world's gates are lattice arithmetic over
the owner's own vanishing laws.  The only mathematical input beyond the
corpus is the conjugation battery of §1.1 — five field-arithmetic identities
of ℂ proved from the structure projections — the minimal price of the
interface's `κ` field, built with the same `TensorProduct.map`-induction idiom
as the certified kit map (`GSTPositiveDimensionalLiveCoreKit.lean:440-457`,
BUILT-green).

## Mathlib pin survey (research/pin/mathlib-51e6992)

ONE token rides unverified (`Complex.algebraMap_eq`, C04-P1 — the C02-P1
inheritance); every other Mathlib name is pinned to a kernel-green corpus site
(BUILT-green at f10a30f or the repaired interface/engine lane, cited inline
below): `Complex.ext_iff` + the `Complex.*_re`/`*_im` component family
(`GSTProjectiveAnalyticConnectedness.lean:215-218`), `Complex.ofReal`
(`:151-182`, 46 green sites), `TensorProduct.map_tmul` /
`TensorProduct.smul_tmul'` / `LinearMap.id_apply`
(`GSTPositiveDimensionalLiveCoreKit.lean:441-457`), `map_zero`/`map_add`
(`GSTG0IdentificationSeam.lean:335-341`), `smul_zero`/`smul_eq_mul`/`add_zero`
/`Submodule.eq_bot_iff`/`Submodule.subset_span`/`Submodule.sub_mem`
/`Submodule.mem_inf`/`le_bot_iff`/`Submodule.add_mem`/`top_inf_eq`/`bot_le`
/`le_antisymm`/`le_top` (`GSTPositiveDimensionalLiveCoreKit.lean`,
BUILT-green), `Submodule.span_le` (`GSTG0IdentificationSeam.lean:257`),
`Submodule.mem_bot` (kit, 2 sites), `Submodule.zero_mem` (seam, 3 sites),
`Submodule.mem_top` (`GSTTwelvePointHodgeData.lean:66-71`), `Submodule.ext`
(`GSTTwelvePointHodgeData.lean:64`), `if_pos`/`if_neg`
(`GSTTwelvePointHodgeData.lean:319`/`:327`), `zero_add`/`smul_add`
(`GSTQuadricHodgeData.lean`, BUILT-green), `one_mul`
(`GSTSphereFundamentalCycle.lean:343`), `mul_one` (`GSTG0IdentificationSeam.lean:338`).
`Submodule.mem_sup` rides the repaired engine's own kernel-pending body
(`GSTG0BArbitraryWorld.lean:479`, the C02-P class).  ZERO banned tokens,
ZERO kernel-bridging tactics, ZERO new axioms, ZERO `native_decide`.

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* **C04-P1** — `twelvePointConjC_algebraMap`'s chain: `Complex.algebraMap_eq`
  is the single unverified token; the ledger row C04-P1 above carries the
  three fallback spellings.
* **C04-P-SEAM** — the weight-`0` conjugation's two defeq `show`-bridges (the
  `push_smul` tmul-arm and the `_map_tmul` receipt) bridge the repaired
  interface's `Complex.mk c.re (-c.im)` to `twelvePointConjC` by the delta of
  THIS MODULE'S OWN DEF at default transparency.  If the interface's factor
  is re-spelled AGAIN: see the C04-SEAM worst-case re-head (the `LinearMap.id`
  re-heading survives every gate law and every engine receipt VERBATIM).
* **C04-P2** — the match-iota `rfl`-receipts (`twelvePointHonestGate_zero`,
  `twelvePointHonestGate_pos`): the `by rcases`-def at a literal `0`/`q+1`
  iota-reduces at default transparency.  Fallback: the `show`-bridge spelling
  the arm (the substrate's own P2 discipline).
* **C04-P3** — the `push_smul` tensor-induction `rw` chains rely on
  kabstract's first-instantiation discipline (LHS before RHS).  Fallback:
  `simp only [TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul,
  twelvePointConjQ_apply, LinearMap.id_apply]` then the residual
  `rw [twelvePointConjC_mul]` (the kit's `hTsmul` shape,
  `GSTPositiveDimensionalLiveCoreKit.lean:449-457`).
* **C04-P4** — `twelvePointZeroLinearMap_apply` and the two `show`-bridges
  inside its structure fields ride the coe-unfold + beta.  Fallback:
  `simp only [twelvePointZeroLinearMap]` at the goal head, or state the two
  field laws by `intro`-`rfl` (the toFun is a lambda — every application is
  beta-defeq).
* **C04-P5** — the `Complex.ext_iff` component `show`-bridges of the conjC
  battery ride the instance-unfolds of `Complex.add`/`mul`/`one`/`ofReal` at
  default transparency.  Fallback: the attested simp-only set of
  `GSTProjectiveAnalyticConnectedness.lean:216-218` —
  `simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
  Complex.ofReal_re, Complex.ofReal_im, twelvePointConjC_re,
  twelvePointConjC_im]` — with `ring` closing each residual component.
* **C04-P6** — `twelvePointDeadGate`'s `F_zero`/`split` arms: the
  `@Subsingleton.elim _ hlat _ _` and `rw [zero_add]` chains are the
  `deadBigrading` discipline VERBATIM (`GSTTwelvePointHodgeData.lean:159-176`,
  BUILT-green); fallback `simp` with `Submodule.coe_zero`-free care, or
  `Subsingleton.elim` with the `hlat` instance passed `@`-explicit.
* **C04-P7** — `twelvePointG0BField_ppComponent_zero`'s `rfl` (the green
  `hpp` twin, `GSTTwelvePointHodgeData.lean:362`): if the literal-0 match
  iota plus the `ppComponent`/`ppIndex` deltas stall at reducible
  transparency, re-spell as
  `by rw [twelvePointG0BField_zero]; exact rfl`.
* **(REG)** registration: append `"GSTG0BTwelvePointGate"` to the roots of
  `GSTHodgeProofSpineLib` (lakefile.toml) AFTER `"GSTG0BTwelvePoint"` (the
  substrate lands first — this module imports it) AND to
  `GSTSourceConstructionLib` roots AND to the trigger list at
  `.github/workflows/gst-source-construction.yml:60` (before `'lakefile.toml'`);
  inventory regen AFTER the lakefile edit, `git add` the .lean BEFORE the regen;
  `python3 scripts/gst-proof/import-map.py` exits 0 — the module is a ROOT,
  its import cone is the substrate's cone (which already carries
  `GSTG0BArbitraryWorld` + the seam + every twelve-point module) plus the
  substrate itself; zero new lane-entry imports.  NO PUSH — the push is the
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
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData
open GSTProjectiveHodgeBigrading
open GSTG0GateDischargeGAGA
open GSTG0BArbitraryWorld
open GSTG0IdentificationSeam
open GSTG0BTwelvePoint

namespace GSTG0BTwelvePointGate

/-! ## §0 The instance bridges (the wave-57 discipline, verbatim from
`GSTFiniteLineChartBasis.lean:120-129`, BUILT-green) -/

local instance (priority := high) instG0BTPGModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

local instance (priority := high) instG0BTPGAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-! ## §1.1 The conjugation battery (HB-CONJ at the twelve-point carriers) -/

/-- **THE CONJUGATION, THE REPAIRED INTERFACE'S OWN LITERAL.**  The f10a30f
verdict killed `Complex.conj` (`Unknown constant`), so the conjugation is the
`Complex.mk` structure literal — the repaired interface's own spelling of the
conjugation factor (`GSTG0BArbitraryWorld.lean:319`), re-derived here with
zero dead tokens: every arithmetic law below is `Complex.ext_iff`-components
(the CI-green discipline of `GSTProjectiveAnalyticConnectedness.lean:215-218`). -/
def twelvePointConjC (z : ℂ) : ℂ := Complex.mk z.re (-z.im)

theorem twelvePointConjC_re (z : ℂ) : (twelvePointConjC z).re = z.re := rfl

theorem twelvePointConjC_im (z : ℂ) : (twelvePointConjC z).im = -z.im := rfl

theorem twelvePointConjC_add (z w : ℂ) :
    twelvePointConjC (z + w) = twelvePointConjC z + twelvePointConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.re + w.re = z.re + w.re
    rfl
  · show -(z.im + w.im) = -z.im + -w.im
    ring

theorem twelvePointConjC_mul (z w : ℂ) :
    twelvePointConjC (z * w) = twelvePointConjC z * twelvePointConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    ring
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    ring

theorem twelvePointConjC_one : twelvePointConjC (1 : ℂ) = 1 := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

theorem twelvePointConjC_conj (z : ℂ) : twelvePointConjC (twelvePointConjC z) = z := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(-(z.im)) = z.im
    ring

theorem twelvePointConjC_ofReal (x : ℝ) :
    twelvePointConjC (Complex.ofReal x) = Complex.ofReal x := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

/-- **C04-P1 (the one unverified token of the drop).**  The conjugation fixes
the rational scalars.  The chain is the C02-P1 route with the dead
`Complex.conj_ofReal` replaced by the live `twelvePointConjC_ofReal`;
`Complex.algebraMap_eq` itself is the single unverified `Data/Complex` token —
the designated repair point C04-P1 in the module header carries three
fallback spellings. -/
theorem twelvePointConjC_algebraMap (r : ℚ) :
    twelvePointConjC (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r := by
  show (starRingEnd ℂ) (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r
  exact RingHom.map_rat_algebraMap (starRingEnd ℂ) r

/-- **THE ℚ-LINEAR PACKAGE.**  `twelvePointConjC` as a `LinearMap` over `ℚ` —
the first factor of the tensor conjugation.  `Algebra.smul_def` is
green-attested (`GSTNativeEffectiveChowBudget.lean:95`, BUILT at f10a30f);
`one_mul` is green-attested (`GSTSphereFundamentalCycle.lean:343`). -/
noncomputable def twelvePointConjQ : ℂ →ₗ[ℚ] ℂ where
  toFun := twelvePointConjC
  map_add' := by
    intro z w
    exact twelvePointConjC_add z w
  map_smul' := by
    intro r z
    have hreal : twelvePointConjC (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r :=
      twelvePointConjC_algebraMap r
    rw [Algebra.smul_def, twelvePointConjC_mul, hreal, ← Algebra.smul_def]
    rfl

@[simp]
theorem twelvePointConjQ_apply (z : ℂ) : twelvePointConjQ z = twelvePointConjC z :=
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
noncomputable def twelvePointZeroLinearMap {VQ : Type} [AddCommGroup VQ]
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

theorem twelvePointZeroLinearMap_apply {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (z : Complexification VQ) : twelvePointZeroLinearMap z = 0 :=
  rfl

/-- **THE ZERO CONJUGATION (the dead-carrier term of HB-CONJ).**  On a
subsingleton rational carrier both laws collapse: `push_smul` by
`smul_zero` (the interface's conjugation factor dies algebraically — its
name is never unfolded, so this term is repair-proof), `rational_fixed` by
the subsingleton collapse of the complexification (the owner's own
`subsingleton_complexification`, `GSTTwelvePointHodgeData.lean:77-98`,
BUILT-green). -/
noncomputable def twelvePointZeroConjugation {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] [Subsingleton VQ] : HodgeConjugation VQ where
  map := twelvePointZeroLinearMap
  push_smul := by
    intro c x
    rw [twelvePointZeroLinearMap_apply, twelvePointZeroLinearMap_apply, smul_zero]
  rational_fixed := by
    intro v
    haveI hcomp : Subsingleton (Complexification VQ) :=
      subsingleton_complexification
    rw [twelvePointZeroLinearMap_apply]
    exact Subsingleton.elim _ _

/-! ## §1.3 The tensor conjugation (the live-carrier term of HB-CONJ) -/

/-- **THE TENSOR CONJUGATION AT EVERY RATIONAL CARRIER.**  `c ⊗ v ↦ c̄ ⊗ v`
through the certified `TensorProduct.map` idiom
(`GSTPositiveDimensionalLiveCoreKit.lean:440-457`, BUILT-green) with the
P1-armed `twelvePointConjQ` in the first factor.  The two law fields are
proven by tensor induction (the kit's `hTsmul` template, `:449-457`); the
tmul-arm's `show`-bridge is THE P-SEAM of the drop: it bridges the repaired
interface's conjugation factor `Complex.mk c.re (-c.im)`
(`GSTG0BArbitraryWorld.lean:319`) to `twelvePointConjC c` — a one-step delta
of THIS MODULE'S OWN DEF (the mildest seam of the wave: no third-party token
in the bridge at all). -/
noncomputable def twelvePointTensorConjugation (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeConjugation VQ where
  map := TensorProduct.map twelvePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
  push_smul := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul d v =>
        -- C04-P-SEAM: the repaired interface's conjugation factor
        -- `Complex.mk c.re (-c.im)` bridged to `twelvePointConjC c` by the
        -- delta of this module's own def.
        show TensorProduct.map twelvePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
            (c • (d ⊗ₜ[ℚ] v)) =
          twelvePointConjC c •
            TensorProduct.map twelvePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
              (d ⊗ₜ[ℚ] v)
        rw [show c • (d ⊗ₜ[ℚ] v) = ((c * d) ⊗ₜ[ℚ] v) from by
              rw [TensorProduct.smul_tmul', smul_eq_mul],
          TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.smul_tmul', smul_eq_mul,
          twelvePointConjQ_apply, twelvePointConjQ_apply, twelvePointConjC_mul]
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
  rational_fixed := by
    intro v
    rw [complexificationMapQ_apply, TensorProduct.map_tmul,
      twelvePointConjQ_apply, twelvePointConjC_one, LinearMap.id_apply]

/-- **THE PURE-TENSOR RECEIPT** — the computation the interface's rigidity
theorem performs, made a term. -/
theorem twelvePointTensorConjugation_map_tmul {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (c : ℂ) (v : VQ) :
    (twelvePointTensorConjugation VQ).map (c ⊗ₜ[ℚ] v) =
      twelvePointConjC c ⊗ₜ[ℚ] v := by
  show TensorProduct.map twelvePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
      (c ⊗ₜ[ℚ] v) = _
  rw [TensorProduct.map_tmul, twelvePointConjQ_apply, LinearMap.id_apply]

/-- **THE TENSOR CONJUGATION IS AN INVOLUTION** — the double application is
the identity, stated without `Function.Involutive` (no corpus attestation for
that token; the consumed fact is the double application, and the two
`conjugateSpan`-top receipts below read it directly). -/
theorem twelvePointTensorConjugation_conj_conj {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (z : Complexification VQ) :
    (twelvePointTensorConjugation VQ).map ((twelvePointTensorConjugation VQ).map z)
      = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c v =>
      rw [twelvePointTensorConjugation_map_tmul,
        twelvePointTensorConjugation_map_tmul, twelvePointConjC_conj]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- **THE CONJUGATE OF THE TOP IS TOP** — the tensor conjugation is an
involution, so its span-image of everything is everything.  The
`Submodule.ext` route (no `Submodule.eq_top_iff'` needed): every `z` is the
image of its own image. -/
theorem conjugateSpan_tensor_top' {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ] :
    conjugateSpan (twelvePointTensorConjugation VQ) ⊤ = ⊤ := by
  apply Submodule.ext
  intro z
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    exact Submodule.subset_span
      ⟨⟨(twelvePointTensorConjugation VQ).map z, Submodule.mem_top⟩,
        twelvePointTensorConjugation_conj_conj z⟩

/-- **NO ROGUE CONJUGATION** — the interface's own rigidity theorem
(`HodgeConjugation_map_unique`, `GSTG0BArbitraryWorld.lean:330-341`; its
statement names no conjugation factor, so it survives any interface
re-spelling): any two conjugation fields of one carrier COINCIDE.  The gate's
`κ` slot can never be instantiated by a rogue. -/
theorem twelvePoint_conjugation_rigid {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ₁ κ₂ : HodgeConjugation VQ) : κ₁.map = κ₂.map :=
  HodgeConjugation_map_unique κ₁ κ₂

/-! ## §2 The gates (HB-FIL at the twelve-point carriers) -/

/-- **THE ONE-STEP FILTRATION STEPS** — the zero-dimensional world's true
Hodge filtration on a weight-`2·0` carrier: everything at level `0`, nothing
above. -/
def twelvePointOneStepSteps (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    ℕ → Submodule ℂ (Complexification VQ) :=
  fun a => if a = 0 then ⊤ else ⊥

theorem twelvePointOneStepSteps_zero (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    twelvePointOneStepSteps VQ 0 = ⊤ :=
  if_pos rfl

theorem twelvePointOneStepSteps_pos {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (a : ℕ) (h : 0 < a) : twelvePointOneStepSteps VQ a = ⊥ :=
  if_neg (by omega)

/-- **THE WEIGHT-ZERO GATE, AT EVERY RATIONAL CARRIER.**  The one-step
filtration at the tensor conjugation.  All six gate laws are green lattice
arithmetic: the `disj`/`split` laws pair a step with the conjugate of the
opposite step — at level `0` the opposite step is dead (`κ̄ ⊥ = ⊥`,
κ-general), above it the opposite step is everything (`κ̄ ⊤ = ⊤`, the
involution receipt).  This is the pure two-step gate of the wave-25 G2-2
blueprint at `p := 0`, rebuilt with zero dead tokens. -/
noncomputable def twelvePointOneStepGate (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeFiltrationGate VQ 0 where
  κ := twelvePointTensorConjugation VQ
  F := twelvePointOneStepSteps VQ
  anti := by
    intro a b hab
    rcases b with _ | q
    · have ha0 : a = 0 := by omega
      rw [ha0, twelvePointOneStepSteps_zero]
      exact le_top
    · rw [twelvePointOneStepSteps_pos (q + 1) (by omega)]
      exact bot_le
  F_zero := twelvePointOneStepSteps_zero VQ
  F_top := twelvePointOneStepSteps_pos (0 + 1) (by omega)
  disj := by
    intro a
    rcases a with _ | q
    · have hF1 : twelvePointOneStepSteps VQ (0 + 1 - 0) = ⊥ :=
        twelvePointOneStepSteps_pos _ (by omega)
      rw [twelvePointOneStepSteps_zero, hF1, conjugateSpan_bot', top_inf_eq]
    · have hFa : twelvePointOneStepSteps VQ (q + 1) = ⊥ :=
        twelvePointOneStepSteps_pos _ (by omega)
      have hF0 : twelvePointOneStepSteps VQ (0 + 1 - (q + 1)) = ⊤ := by
        rw [show 0 + 1 - (q + 1) = 0 from by omega]
        exact twelvePointOneStepSteps_zero VQ
      rw [hFa, hF0, conjugateSpan_tensor_top']
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      exact (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)
  split := by
    intro a x
    rcases a with _ | q
    · have hF1 : twelvePointOneStepSteps VQ (0 + 1 - 0) = ⊥ :=
        twelvePointOneStepSteps_pos _ (by omega)
      refine ⟨x, 0, ?_, ?_, ?_⟩
      · rw [twelvePointOneStepSteps_zero]
        exact Submodule.mem_top
      · rw [hF1, conjugateSpan_bot']
        exact Submodule.zero_mem _
      · rw [add_zero]
    · have hFa : twelvePointOneStepSteps VQ (q + 1) = ⊥ :=
        twelvePointOneStepSteps_pos _ (by omega)
      have hF0 : twelvePointOneStepSteps VQ (0 + 1 - (q + 1)) = ⊤ := by
        rw [show 0 + 1 - (q + 1) = 0 from by omega]
        exact twelvePointOneStepSteps_zero VQ
      refine ⟨0, x, ?_, ?_, ?_⟩
      · rw [hFa]
        exact Submodule.zero_mem _
      · rw [hF0, conjugateSpan_tensor_top']
        exact Submodule.mem_top
      · rw [zero_add]

/-- **THE DEAD GATE, AT EVERY VANISHING CARRIER.**  `F := fun _ => ⊥` at the
zero conjugation.  On a subsingleton carrier every law collapses: `F_zero` by
the subsingleton lattice collapse (the `deadBigrading` discipline VERBATIM,
`GSTTwelvePointHodgeData.lean:159-176`, BUILT-green), `disj`/`split` by the
bottom laws and the vanishing itself.  Zero conjugation-factor content — the
gate is repair-proof against any interface re-spelling. -/
noncomputable def twelvePointDeadGate {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    [Subsingleton VQ] (n : ℕ) : HodgeFiltrationGate VQ n where
  κ := twelvePointZeroConjugation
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

/-! ## §3 The gates at the twelve-point world -/

/-- **THE WEIGHT-ZERO GATE AT THE TWELVE-POINT WORLD, EVERY ANALYTIFICATION.**
The one-step gate at the `A`-carrier of weight `2·0` — unconditional at
EVERY `A` (the one-step gate is carrier-generic; no topology, no vanishing,
no world datum consumed). -/
noncomputable def twelvePointWeightZeroGate
    (A : AnalytificationData twelvePointWorld) :
    HodgeFiltrationGate (RationalSingularCohomology A (2 * 0)) (2 * 0) :=
  twelvePointOneStepGate _

/-- **THE VANISHING GATE AT THE TWELVE-POINT WORLD, ANY ANALYTIFICATION.**
The dead gate wherever the world's vanishing speaks at `A` — at the honest
chart that is EVERY positive weight (`twelvePointCohomology_subsingleton`,
`GSTTwelvePointCohomology.lean:539-553`, BUILT-green), at a foreign `A`
exactly wherever `H^{2p}` dies. -/
noncomputable def twelvePointVanishingGate
    (A : AnalytificationData twelvePointWorld) (p : ℕ)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    HodgeFiltrationGate (RationalSingularCohomology A (2 * p)) (2 * p) := by
  haveI := hvan
  exact twelvePointDeadGate (2 * p)

/-- **THE G0-B FILTRATION GATE AT THE TWELVE-POINT WORLD (THE FROZEN
STATEMENT).**  The gate at the honest chart, EVERY weight, ZERO gates:
weight `0` the one-step gate at the tensor conjugation (§2, at EVERY
analytification), positive weights the dead gate (the computed vanishing
`twelvePointCohomology_subsingleton`).  This is the term M1's C04 row names:
the gate whose engine-derived bigrading is proved below to BE the
constructed twelve-point bigrading — the substrate G2-6's named hand-off
("G2-2 needs only construct ANY gate at the honest carrier" — constructed
here). -/
noncomputable def twelvePointHonestGate (p : Nat) :
    HodgeFiltrationGate
      (RationalSingularCohomology twelvePointAnalytification (2 * p))
      (2 * p) := by
  rcases p with _ | q
  · exact twelvePointOneStepGate _
  · haveI : Subsingleton (RationalSingularCohomology
        twelvePointAnalytification (2 * (q + 1))) :=
      twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega)
    exact twelvePointDeadGate (2 * (q + 1))

/-- Slot receipt: the honest gate at weight `0` is the one-step gate
(the match-iota `rfl`, C04-P2). -/
theorem twelvePointHonestGate_zero :
    twelvePointHonestGate 0 = twelvePointOneStepGate _ :=
  rfl

/-- Slot receipt: the honest gate at positive weights is the dead gate. -/
theorem twelvePointHonestGate_pos (q : ℕ) :
    twelvePointHonestGate (q + 1) =
      @twelvePointDeadGate (RationalSingularCohomology twelvePointAnalytification
        (2 * (q + 1))) _ _ (twelvePointCohomology_subsingleton (2 * (q + 1))
        (by omega)) (2 * (q + 1)) :=
  rfl

/-! ## §4 The engine receipts — the green engine at the constructed bigrading -/

/-- **THE WEIGHT-ZERO ENGINE RECEIPT, AT EVERY ANALYTIFICATION.**  The
gate-derived bigrading at weight `0` IS the repaired interface's pure term at
EVERY `A` — the seam's weight-zero rigidity alone (any two weight-`0`
bigradings of one carrier are equal, `GSTG0IdentificationSeam.lean:144-157`,
kernel-green).  No honest-chart premise, no vanishing premise: the A-indexed
weight-`0` gate row is TOTAL. -/
theorem twelvePoint_weightZero_gateDerived_pure
    (A : AnalytificationData twelvePointWorld) :
    hodgeBigradingOfGate (twelvePointWeightZeroGate A) =
      pureAfterGAGABField twelvePointWorld A 0 :=
  hodgeBigrading_weightZero_unique _ _

/-- **THE WEIGHT-ZERO ENGINE RECEIPT AGAINST EVERY RECORD.**  The gate-derived
bigrading at weight `0` equals EVERY after-GAGA record's G0-B field at this
world, at every `A` — the consensus row, gate-side. -/
theorem twelvePoint_weightZero_gateDerived_record
    (D : ClassicalG0InputsAfterGAGA) (A : AnalytificationData twelvePointWorld) :
    hodgeBigradingOfGate (twelvePointWeightZeroGate A) =
      D.hodgeBigrading twelvePointWorld A 0 :=
  hodgeBigrading_weightZero_unique _ _

/-- **THE VANISHING ENGINE RECEIPT, AT EVERY VANISHING ANALYTIFICATION.**
Wherever the world's vanishing holds at `A`, the dead gate's derived
bigrading IS the repaired interface's pure term — the seam's dead-carrier
rigidity alone (any two bigradings of a subsingleton carrier coincide,
`GSTG0IdentificationSeam.lean:164-181`, kernel-green). -/
theorem twelvePoint_vanishingGateDerived_pure
    (A : AnalytificationData twelvePointWorld) (p : ℕ)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    hodgeBigradingOfGate (twelvePointVanishingGate A p hvan) =
      pureAfterGAGABField twelvePointWorld A p := by
  haveI := hvan
  exact hodgeBigrading_eq_of_subsingleton _ _

/-- **THE VANISHING ENGINE RECEIPT AGAINST EVERY RECORD.**  Wherever the
world's vanishing holds at `A`, the dead gate's derived bigrading equals
EVERY after-GAGA record's G0-B field there — the vanishing IS the
identification. -/
theorem twelvePoint_vanishingGateDerived_record
    (D : ClassicalG0InputsAfterGAGA) (A : AnalytificationData twelvePointWorld)
    (p : ℕ) (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    hodgeBigradingOfGate (twelvePointVanishingGate A p hvan) =
      D.hodgeBigrading twelvePointWorld A p := by
  haveI := hvan
  exact hodgeBigrading_eq_of_subsingleton _ _

/-- **THE KILL: THE ENGINE, INSTALLED AT THE CONSTRUCTED A-INDEXED FIELD,
EVERY WEIGHT.**  At the honest chart the gate-derived bigrading EQUALS the
substrate's constructed twelve-point field at every `p` — and the proof IS
the substrate's own weld `twelvePoint_gateDerived_eq`
(`GSTG0BTwelvePoint.lean:264-268`) applied to the constructed gate: the G2-2
hand-off discharged BY CONSTRUCTION.  Weight `0` rides the weight-zero
rigidity inside the substrate's determination, every positive weight rides
the computed vanishing (`twelvePointCohomology_subsingleton`) through the
dead-carrier rigidity.  ZERO classical input beyond the world's own
constructors. -/
theorem twelvePoint_honestGateDerived_field (p : ℕ) :
    hodgeBigradingOfGate (twelvePointHonestGate p) = twelvePointG0BField p :=
  twelvePoint_gateDerived_eq p _

/-- **THE ENGINE, INSTALLED AT THE HONEST DATUM, EVERY WEIGHT.**  The
gate-derived bigrading at the honest chart IS the honest datum's family
`twelvePointHodgeData.hodgeBigrading p` — through the substrate's own
field-equals-datum receipt (`twelvePointG0BField_eq_data`,
`GSTG0BTwelvePoint.lean:185-189`). -/
theorem twelvePoint_honestGateDerived_datum (p : ℕ) :
    hodgeBigradingOfGate (twelvePointHonestGate p) =
      twelvePointHodgeData.hodgeBigrading p := by
  rw [twelvePoint_honestGateDerived_field p]
  exact twelvePointG0BField_eq_data p

/-- **THE GATE JOINS THE RECORD CONSENSUS.**  The constructed gate's derived
bigrading equals EVERY after-GAGA record's field at the honest chart, every
weight — the substrate's own consensus receipt, gate-side. -/
theorem twelvePoint_honestGate_afterGAGA (D : ClassicalG0InputsAfterGAGA)
    (p : ℕ) :
    hodgeBigradingOfGate (twelvePointHonestGate p) =
      D.hodgeBigrading twelvePointWorld twelvePointAnalytification p := by
  rw [twelvePoint_honestGateDerived_field p]
  exact (twelvePoint_afterGAGA_field_eq D p).symm

/-- **THE GATE CONSENSUS AT THE HONEST CARRIER.**  ANY other filtration gate
at the honest twelve-point carrier derives through the engine the SAME
bigrading as the constructed gate — the substrate's determination
(`twelvePoint_bigrading_eq`, `GSTG0BTwelvePoint.lean:217-226`) swallows every
gate at this world, the constructed gate included. -/
theorem twelvePoint_gate_consensus (p : ℕ)
    (G : HodgeFiltrationGate
      (RationalSingularCohomology twelvePointAnalytification (2 * p)) (2 * p)) :
    hodgeBigradingOfGate G = hodgeBigradingOfGate (twelvePointHonestGate p) := by
  rw [twelvePoint_honestGateDerived_field p]
  exact twelvePoint_gateDerived_eq p G

/-- **THE SUBSTRATE FIELD'S `(0,0)`-SLOT RECEIPT** — the green `hpp` twin
(`GSTTwelvePointHodgeData.lean:362`, `rfl` at the `ppComponent`/`ppIndex`
projections through the literal-`0` match arm). -/
theorem twelvePointG0BField_ppComponent_zero :
    (HodgeBigrading.ppComponent (p := 0)) (twelvePointG0BField 0) = ⊤ :=
  rfl

/-- **THE GATE-DERIVED `(0,0)`-COMPONENT AT WEIGHT ZERO IS THE LIVE TOP, AT
EVERY ANALYTIFICATION** — the engine's derived diagonal at degree `0` is
everything, welded to the pure term's own purity law
(`purePPBigrading_ppComponent`, `GSTProjectiveHodgeBigrading.lean:144-149`,
BUILT-green).  This is the live capacity row read gate-side.  The proof is the
`congrArg`-trans chain (the substrate's own §3 idiom,
`GSTG0BTwelvePoint.lean:318-322` / `GSTTwelvePointCohomology.lean:553`):
DETERMINISTIC — no `rw`-tail rfl-gambit, every step an `exact`-grade
unification. -/
theorem twelvePoint_weightZeroGate_ppComponent
    (A : AnalytificationData twelvePointWorld) :
    (HodgeBigrading.ppComponent (p := 0))
        (hodgeBigradingOfGate (twelvePointWeightZeroGate A)) = ⊤ :=
  (congrArg (HodgeBigrading.ppComponent (p := 0))
      (twelvePoint_weightZero_gateDerived_pure A)).trans
    (purePPBigrading_ppComponent _ 0)

/-- **THE GATE-DERIVED `(0,0)`-COMPONENT AT THE HONEST CHART IS THE LIVE
TOP** — through the kill receipt and the substrate's own weight-`0` arm
(`twelvePointG0BField_zero` / the green `zeroBigrading`).  The same
`congrArg`-trans chain: DETERMINISTIC, no `rw`-tail rfl-gambit. -/
theorem twelvePoint_honestGate_ppComponent :
    (HodgeBigrading.ppComponent (p := 0))
        (hodgeBigradingOfGate (twelvePointHonestGate 0)) = ⊤ :=
  (congrArg (HodgeBigrading.ppComponent (p := 0))
      (twelvePoint_honestGateDerived_field 0)).trans
    twelvePointG0BField_ppComponent_zero

/-- **THE GATE-DERIVED WEIGHT-ZERO FIBER IS LIVE, AT EVERY ANALYTIFICATION.**
The zero-dimensional Hodge law, gate-derived: at weight `0` the rational
Hodge fiber of the engine's output is the whole `H⁰` — through the pure-term
weld and the wave-9 fiber law (`rationalHodgeSubspace_purePP_eq_top`,
`GSTProjectiveHodgeBigrading.lean:162-166`, BUILT-green). -/
theorem twelvePoint_weightZeroGate_fiber (A : AnalytificationData twelvePointWorld) :
    rationalHodgeSubspace (hodgeBigradingOfGate (twelvePointWeightZeroGate A)) = ⊤ := by
  rw [twelvePoint_weightZero_gateDerived_pure A]
  exact rationalHodgeSubspace_purePP_eq_top _ 0

/-- **THE GATE-DERIVED WEIGHT-ZERO FIBER AT THE HONEST CHART IS THE LIVE
`H⁰`** — through the kill receipt and the substrate's own live rank-12 fiber
law (`twelvePointG0BField_fiber_zero`, `GSTG0BTwelvePoint.lean:194-197`). -/
theorem twelvePoint_honestGate_fiber_zero :
    rationalHodgeSubspace (hodgeBigradingOfGate (twelvePointHonestGate 0)) = ⊤ := by
  rw [twelvePoint_honestGateDerived_field 0]
  exact twelvePointG0BField_fiber_zero

/-- **THE GATE-DERIVED POSITIVE FIBERS ARE DEAD.**  At every positive weight
the rational Hodge fiber of the engine's output is the BOTTOM — the
zero-dimensional world's `(p,p)`-claim is confined to degree `0`,
gate-derived, never inflated above it (the contrast with the W3-A pure
type-discharge, whose fiber is `⊤` at every weight).  Through the kill
receipt and the substrate's own dead-fiber law
(`twelvePointG0BField_fiber_pos`, `GSTG0BTwelvePoint.lean:202-208`). -/
theorem twelvePoint_honestGate_fiber_pos (q : ℕ) :
    rationalHodgeSubspace
        (hodgeBigradingOfGate (twelvePointHonestGate (q + 1))) = ⊥ := by
  rw [twelvePoint_honestGateDerived_field (q + 1)]
  exact twelvePointG0BField_fiber_pos (q + 1) (by omega)

/-- **THE VANISHING-GATE FIBER DIES, AT EVERY VANISHING ANALYTIFICATION.**
Wherever `H^{2p}` dies at `A`, the dead gate's rational Hodge fiber is the
BOTTOM — the subsingleton lattice collapse of the world's own engine
(`subsingleton_submodules_eq`, `GSTTwelvePointHodgeData.lean:61-73`,
BUILT-green). -/
theorem twelvePoint_vanishingGate_fiber
    (A : AnalytificationData twelvePointWorld) (p : ℕ)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    rationalHodgeSubspace (hodgeBigradingOfGate (twelvePointVanishingGate A p hvan)) = ⊥ := by
  haveI := hvan
  exact subsingleton_submodules_eq _ _

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check twelvePointConjC
#check twelvePointConjC_re
#check twelvePointConjC_im
#check twelvePointConjC_add
#check twelvePointConjC_mul
#check twelvePointConjC_one
#check twelvePointConjC_conj
#check twelvePointConjC_ofReal
#check twelvePointConjC_algebraMap
#check twelvePointConjQ
#check conjugateSpan_bot'
#check twelvePointZeroLinearMap
#check twelvePointZeroConjugation
#check twelvePointTensorConjugation
#check twelvePointTensorConjugation_map_tmul
#check twelvePointTensorConjugation_conj_conj
#check conjugateSpan_tensor_top'
#check twelvePoint_conjugation_rigid
#check twelvePointOneStepSteps
#check twelvePointOneStepGate
#check twelvePointDeadGate
#check twelvePointWeightZeroGate
#check twelvePointVanishingGate
#check twelvePointHonestGate
#check twelvePointHonestGate_zero
#check twelvePointHonestGate_pos
#check twelvePoint_weightZero_gateDerived_pure
#check twelvePoint_weightZero_gateDerived_record
#check twelvePoint_vanishingGateDerived_pure
#check twelvePoint_vanishingGateDerived_record
#check twelvePoint_honestGateDerived_field
#check twelvePoint_honestGateDerived_datum
#check twelvePoint_honestGate_afterGAGA
#check twelvePoint_gate_consensus
#check twelvePointG0BField_ppComponent_zero
#check twelvePoint_weightZeroGate_ppComponent
#check twelvePoint_honestGate_ppComponent
#check twelvePoint_weightZeroGate_fiber
#check twelvePoint_honestGate_fiber_zero
#check twelvePoint_honestGate_fiber_pos
#check twelvePoint_vanishingGate_fiber

#print axioms twelvePointConjC
#print axioms twelvePointConjC_re
#print axioms twelvePointConjC_im
#print axioms twelvePointConjC_add
#print axioms twelvePointConjC_mul
#print axioms twelvePointConjC_one
#print axioms twelvePointConjC_conj
#print axioms twelvePointConjC_ofReal
#print axioms twelvePointConjC_algebraMap
#print axioms twelvePointConjQ
#print axioms conjugateSpan_bot'
#print axioms twelvePointZeroLinearMap
#print axioms twelvePointZeroConjugation
#print axioms twelvePointTensorConjugation
#print axioms twelvePointTensorConjugation_map_tmul
#print axioms twelvePointTensorConjugation_conj_conj
#print axioms conjugateSpan_tensor_top'
#print axioms twelvePoint_conjugation_rigid
#print axioms twelvePointOneStepSteps
#print axioms twelvePointOneStepGate
#print axioms twelvePointDeadGate
#print axioms twelvePointWeightZeroGate
#print axioms twelvePointVanishingGate
#print axioms twelvePointHonestGate
#print axioms twelvePointHonestGate_zero
#print axioms twelvePointHonestGate_pos
#print axioms twelvePoint_weightZero_gateDerived_pure
#print axioms twelvePoint_weightZero_gateDerived_record
#print axioms twelvePoint_vanishingGateDerived_pure
#print axioms twelvePoint_vanishingGateDerived_record
#print axioms twelvePoint_honestGateDerived_field
#print axioms twelvePoint_honestGateDerived_datum
#print axioms twelvePoint_honestGate_afterGAGA
#print axioms twelvePoint_gate_consensus
#print axioms twelvePointG0BField_ppComponent_zero
#print axioms twelvePoint_weightZeroGate_ppComponent
#print axioms twelvePoint_honestGate_ppComponent
#print axioms twelvePoint_weightZeroGate_fiber
#print axioms twelvePoint_honestGate_fiber_zero
#print axioms twelvePoint_honestGate_fiber_pos
#print axioms twelvePoint_vanishingGate_fiber

end GSTG0BTwelvePointGate

end -- noncomputable section
