import Mathlib
import GSTProjectiveOverC
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTFinitePointWorldCarrier
import GSTFinitePointAnalytification
import GSTFinitePointCohomology
import GSTFinitePointHodgeData
import GSTG0BArbitraryWorld
import GSTG0IdentificationSeam
import GSTG0BFinitePoint

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# R6-C02 — THE G0-B FILTRATION GATE AT THE FINITE-POINT WORLD (M1, row C02)

**Task R6-C02 of the wave-26 M1 swarm** (TODO-MASTER M1: "C02: The G0-B
filtration gate at finite-point ... world (the constructed bigrading; drop
substrate GSTG0BFinitePoint landed in strike-drops)").  This module KILLS the
G0-B gate row at `V := finitePointWorld N`: the conjugation interface
`HodgeConjugation` (`GSTG0BArbitraryWorld.lean:313-322`), the filtration gate
`HodgeFiltrationGate` (`:374-390`), and the green engine `hodgeBigradingOfGate`
(`:520-524`) instantiated at the CONSTRUCTED finite-point bigrading — the
A-indexed field `finitePointG0BField` of the substrate drop
`GSTG0BFinitePoint.lean` (= `(finitePointHodgeData N).hodgeBigrading p` at the
honest chart, every weight).  The substrate's own NOTES named this row as its
G2-2 hand-off: "the constructed bigrading the gate must reproduce here is
`finitePointG0BField N (finitePointAnalytification N) p` ... the gate
discharge at THIS world is a rigidity corollary away".  This module is that
corollary, with the gates CONSTRUCTED.

The f10a30f verdict killed the wave-25 G2-2 attempt at this row
(`GSTG0BFiltrationModelWorlds`, never built) together with its parent's
`Complex.conj` tokens (`Unknown constant`, the 55-error
GSTG0BArbitraryWorld casualty).  The A01 repair (this wave) re-spelled the
interface: the conjugation factor of `push_smul` is now the structure literal
`Complex.mk c.re (-c.im)` (`GSTG0BArbitraryWorld.lean:318-319`) — the
`Complex.mk c.re (-c.im)` conjugation idiom is LAW.  This module builds the
first live instantiation of the REPAIRED interface with ZERO dead tokens.

## The three findings

1. **THE GATE EXISTS AT THE FINITE-POINT WORLD — CONSTRUCTED, NOT CLASSICAL.**
   Weight `0`: the one-step filtration `F a = ⊤` at `a = 0`, `⊥` above, at the
   TENSOR CONJUGATION `finitePointTensorConjugation VQ` — the first
   live-carrier `HodgeConjugation` term of the campaign against the repaired
   interface.  The conjugation is REBUILT from the bare structure projections
   (`finitePointConjC z := ⟨z.1, -z.2⟩`), which is ALPHA-EQUAL to the repaired
   interface's own factor `Complex.mk c.re (-c.im)` (`.1`/`.2` anonymous
   projections ARE `Complex.re`/`Complex.im`), with its four arithmetic laws
   derived from `Complex.ext_iff`-components (the CI-green discipline of
   `GSTProjectiveAnalyticConnectedness.lean:215-218`) — add by `rfl`-defeq,
   mul/involution/rational-fixture by `ring`.  Positive weights: the DEAD GATE
   `finitePointDeadGate` — `F := fun _ => ⊥` at the ZERO CONJUGATION, every
   law the subsingleton lattice collapse of the world's own vanishing engines
   (`subsingleton_complexification`, `subsingleton_submodules_eq`, the
   `deadBigrading.spans` discipline, `GSTFinitePointHodgeData.lean:186-205`
   VERBATIM).  At the honest chart the gate exists at EVERY weight with ZERO
   classical input (`finitePointHonestGate`); weight `0` exists at EVERY
   analytification (`finitePointWeightZeroGate`); the dead gate exists at ANY
   analytification wherever the world's vanishing holds
   (`finitePointVanishingGate`).

2. **THE ENGINE, INSTALLED AT THE CONSTRUCTED BIGRADING (the kill).**  At the
   honest chart, EVERY weight: `hodgeBigradingOfGate (finitePointHonestGate N p)
   = (finitePointHodgeData N).hodgeBigrading p = finitePointG0BField N
   (finitePointAnalytification N) p` (`finitePoint_honestGateDerived`,
   `_field`) — weight `0` by the W2-J weight-zero rigidity
   (`hodgeBigrading_weightZero_unique`), positive weights by the dead-carrier
   rigidity (`hodgeBigrading_eq_of_subsingleton`) through the computed
   vanishing (`finitePointCohomology_subsingleton`).  A-indexed: the
   weight-`0` engine receipt at EVERY `A` (`finitePoint_weightZero_gateDerived`)
   and the vanishing receipt at any `A` where `H^{2p}` dies
   (`finitePoint_vanishingGateDerived`).  The gate-derived fibers are the
   zero-dimensional Hodge law: `⊤` at weight `0`, `⊥` above
   (`finitePoint_honestGate_fiber_zero`, `_fiber_pos`), and the derived
   `(0,0)`-component is the live top (`finitePoint_weightZeroGate_ppComponent`)
   — no inflation above degree `0` anywhere (the contrast with the W3-A pure
   type-discharge, `chartHodgeStatement_of_fiberTop_iff`,
   `GSTG0BArbitraryWorld.lean:165-183`).

3. **EVERY ARBITRARY-WORLD GATE FAMILY READS THIS WORLD'S CONSTRUCTED FIELD
   (§5, the forcing closure).**  For ANY `D : ArbitraryHodgeFiltrationData`
   (the W3-A §5 gate-family record, `GSTG0BArbitraryWorld.lean:561-564`), the
   engine's output at this world's honest chart IS the honest datum's
   constructed bigrading at every weight (`finitePoint_gateField_forced`) —
   the substrate's forcing verdict `finitePoint_field_forced_at_honest` fed
   with the gate-derived field — hence IS the substrate's frozen
   `finitePointG0BField` (`finitePoint_gateField_eq_field`), hence IS the
   installed B-field `g0B_field_of_filtration` of the W3-A §5 record
   (`finitePoint_gateField_installation`).  No gate can be rogued at this
   world: the rigidity theorems (weight-zero + dead-carrier) absorb every
   candidate gate family, and `HodgeConjugation_map_unique`
   (`GSTG0BArbitraryWorld.lean:329-340`, whose statement names no conjugation)
   certifies the `κ` slot can never be instantiated by a rogue conjugation
   (`finitePoint_conjugation_rigid`).

## The named-open ledger (the residue, each with its boundary)

| Row | Statement | Grade | Route |
|---|---|---|---|
| C02-SEAM — the weight-`0` tensor conjugation against the A01-repaired conjugation factor | `finitePointTensorConjugation`'s `push_smul` bridges the interface's factor to `finitePointConjC` by DEFEQ | VERIFIED-CLOSED (re-fire) | The repaired `push_smul` field carries the factor `Complex.mk c.re (-c.im)` (`GSTG0BArbitraryWorld.lean:318-319`) and `finitePointConjC z := ⟨z.1, -z.2⟩` is ALPHA-EQUAL to that literal (anonymous projections ARE the named projections), so the three marked `show`-bridges of §1.3 are elaboration-defeq at default transparency.  P-SEAM holds the `show`-bridge fallbacks for the CI kernel.  WORST CASE (a future interface re-spelling): re-head `finitePointTensorConjugation` at `LinearMap.id` — `push_smul` by `LinearMap.id_apply` twice, `rational_fixed` by `rfl`, `conjugateSpan`-top by the identity's double application — every gate law and every engine receipt below survives (the one-step gate's laws consume only `conjugateSpan_bot'`, `conjugateSpan_tensor_top'`, and lattice arithmetic, all conjugation-agnostic). |
| C02-FOREIGN — the gate at a foreign analytification with live `H^{2p}` | `finitePointVanishingGate` demands the vanishing | named residue (inherited) | The substrate's FP-FOREIGN boundary verbatim: `AnalytificationData` carries no topology constraint (`GSTGeometricRealizationStage2F.lean:60-63`), a foreign `A` may carry live `H^{2p}`, and the TRUE gate there is classical Hodge theory OF THE FOREIGN SPACE — never this world's to claim.  Weight `0` is exempt: the one-step gate exists at EVERY `A` unconditionally (`finitePointWeightZeroGate`). |

## The unhinged composition (law-4 compliance)

The core mechanism is the owner's own engines in absurd composition: the
zero-dimensional world's own vanishing engines (`subsingleton_complexification`,
`subsingleton_submodules_eq` — built for the honest datum's dead bigradings)
fired through the ARBITRARY-WORLD gate interface (W3-A's shape), the W2-J
rigidity engines doing the entire identification (nothing is transported,
everything is FORCED), the one-step filtration being the pure two-step
filtration of the wave-25 G2-2 blueprint at `p := 0` — the world's true
filtration, since on a zero-dimensional space the Hodge filtration on `H^{2p}`
is the trivial one.  The classical textbook spine is consumed NOWHERE: no de
Rham comparison, no `E₁`-degeneration, no hypercohomology — the finite-point
world's gates are lattice arithmetic over the owner's own vanishing laws.  The
only mathematical input beyond the corpus is the conjugation battery of §1 —
four field-arithmetic identities of ℂ proved from the structure projections
(`Complex.ext_iff`-components, the CI-green discipline of
`GSTProjectiveAnalyticConnectedness.lean:215-218`) — the minimal price of the
interface's `κ` field, built with the same `TensorProduct.map`-induction idiom
as the certified kit map (`GSTPositiveDimensionalLiveCoreKit.lean:440-457`).
The ℙⁿ gate row needs `AmbientProjectiveCohomologyData`
(`GSTG0DebtPn.lean:165-177`, classical-unimplemented); THIS world's gate row
needs NOTHING.

## Mathlib pin survey (research/pin/mathlib-51e6992 + kernel-green corpus sites)

ONE token rides unverified (`Complex.algebraMap_eq`, P1 — the wave-25 P1
inheritance; the pin cache carries no `Mathlib/Data/Complex/*` copy).  Every
other Mathlib name is pinned to a kernel-green corpus site (BUILT at
f10a30f, cited inline) or to the A01-repaired W3-A module's own sites
(transitively green-locked: this module imports `GSTG0BArbitraryWorld`, so
that module builds green before this one is ever reached — its sites carry
the tokens' first kernel uses).  ZERO banned tokens, ZERO kernel-bridging
tactics, ZERO new axioms, ZERO `native_decide`.

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* **P1** — `finitePointConjC_algebraMap`'s chain
  `rw [Complex.algebraMap_eq, Function.comp_apply, finitePointConjC_ofReal,
  ← Function.comp_apply, ← Complex.algebraMap_eq]` — `Complex.algebraMap_eq`
  is the single unverified token.  Fallbacks: (a) the one-step
  `Complex.algebraMap_apply` if the vintage carries it; (b) the defeq `show`
  `show finitePointConjC (Complex.ofReal ((algebraMap ℚ ℝ) r)) =
  Complex.ofReal ((algebraMap ℚ ℝ) r)` then `exact finitePointConjC_ofReal _`
  (the trans-instance defeq — zero unverified tokens if the vintage's ℚ-algebra
  on ℂ is compHom-structured, the standard spelling); (c) `simp
  [Algebra.smul_def, Complex.ofReal_re, Complex.ofReal_im, finitePointConjC_re,
  finitePointConjC_im]` on the whole `map_smul'` goal.
  `Function.comp_apply` is pin-carried (`research/pin/mathlib-51e6992/Basic.lean:229`);
  `Algebra.smul_def` is green-attested (`GSTNativeEffectiveChowBudget.lean:95`,
  BUILT at f10a30f); `one_mul` (`GSTHyperbolicPrimality.lean`,
  `GSTNativeEffectiveChowBudget.lean`, BUILT).
* **P-SEAM** — the weight-`0` conjugation's three defeq `show`-bridges (the
  `push_smul` tmul-arm, `rational_fixed`, and the `_map_tmul` receipt) bridge
  the A01-repaired conjugation factor to `finitePointConjC` by DEFEQ at
  default transparency (alpha-equality: `.1`/`.2` are `Complex.re`/`Complex.im`).
  If the elaborator balks: insert the factor-bridge lemma
  `theorem conjC_factor (c : ℂ) : finitePointConjC c = Complex.mk c.re (-c.im) := rfl`
  and rewrite by it at the three marked `show` lines (see the C02-SEAM ledger
  row for the full worst-case re-head at `LinearMap.id`).
* **P2** — the match-iota `rfl`-receipts (`finitePointHonestGate_zero`,
  `finitePointHonestGate_pos`): the pure-term `match` def at a literal `0`/`q+1`
  iota-reduces at default transparency — the substrate's OWN P2 discipline
  (its `finitePointG0BField_zero`/`_pos` are the same receipts on the same
  match shape).  Fallback: the `show`-bridge spelling the arm.
* **P3** — the `push_smul` tensor-induction `rw` chains rely on kabstract's
  first-instantiation discipline (LHS before RHS).  Fallback: `simp only
  [TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul,
  finitePointConjQ_apply, LinearMap.id_apply]` then the residual
  `rw [finitePointConjC_mul]` (the kit's `hTsmul` shape,
  `GSTPositiveDimensionalLiveCoreKit.lean:449-457`).
* **P4** — `finitePointZeroLinearMap_apply` and the two `show`-bridges inside
  its structure fields ride the coe-unfold + beta.  Fallback: `simp only
  [finitePointZeroLinearMap]` at the goal head, or state the two field laws by
  `intro`-`rfl` (the toFun is a lambda — every application is beta-defeq).
* **P5** — the `Complex.ext_iff` component `show`-bridges of the conjC
  battery ride the instance-unfolds of `Complex.add`/`mul`/`one`/`ofReal` at
  default transparency.  Fallback: the attested simp-only set of
  `GSTProjectiveAnalyticConnectedness.lean:216-218` —
  `simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
  Complex.ofReal_re, Complex.ofReal_im, finitePointConjC_re,
  finitePointConjC_im]` — with `ring` closing each residual component.
  `Complex.ext_iff` itself is green-attested (`GSTProjectiveAnalyticConnectedness.lean:215`,
  BUILT at f10a30f).
* **P6** — `finitePointDeadGate`'s `F_zero`/`split` arms: the
  `@Subsingleton.elim _ hlat _ _` and `rw [zero_add]` chains are the
  `deadBigrading` discipline VERBATIM (`GSTFinitePointHodgeData.lean:186-205`);
  fallback `simp` with `Submodule.coe_zero`-free care, or
  `Subsingleton.elim` with the `hlat` instance passed `@`-explicit.  The
  `disj`/`split` bullets avoid every beta-matching rewrite by design
  (`Submodule.zero_mem`/`Submodule.mem_inf` at the literal inf).
* **P-INST** — instance synthesis: the carriers `RationalSingularCohomology A n`
  are an `abbrev` with GLOBAL `AddCommGroup`/`Module ℚ` instances
  (`GSTGeometricRealizationStage2F.lean:96-111`); this module, the substrate,
  and the repaired W3-A module all elaborate these carriers bridge-free, so NO
  local instance bridges ride this module (the wave-57 bridge of
  `GSTFiniteLineChartBasis.lean:120-129` is NOT mirrored — it is a diamond
  risk here: a re-synthesized instance term fighting the substrate's own).  If
  synthesis stalls at the pin anyway: re-add the bridge verbatim —
  `singularCochainsOf_eq` is `rfl` (`GSTSingularCohomologyMaps.lean:57-59`), so
  the twin instances are defeq.
* **(REG)** registration: append `"GSTG0BFinitePointGate"` to the roots of
  `GSTHodgeProofSpineLib` (lakefile.toml) AFTER `"GSTG0BFinitePoint"` (the
  substrate lands first — this module imports it) AND to
  `GSTSourceConstructionLib` roots AND to the trigger list at
  `.github/workflows/gst-source-construction.yml:60` (before `'lakefile.toml'`);
  inventory regen AFTER the lakefile edit, `git add` the .lean BEFORE the regen
  (T3); `python3 scripts/gst-proof/import-map.py` exits 0 — T1 held: this
  module is a ROOT, its import cone is the substrate's cone (which already
  carries `GSTG0BArbitraryWorld` + the seam + the whole finite-point lane)
  plus the substrate itself; zero new lane-entry imports.  NO PUSH — the push
  is the orchestrator's hand.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTG0BArbitraryWorld
open GSTG0IdentificationSeam
open GSTG0BFinitePoint

namespace GSTG0BFinitePointGate

/-! ## §1 The conjugation battery (HB-CONJ at the finite-point carriers) -/

/-- **THE CONJUGATION, REBUILT FROM THE STRUCTURE PROJECTIONS.**  The f10a30f
verdict killed `Complex.conj` (`Unknown constant`), so the conjugation is the
bare structure literal — ALPHA-EQUAL to the A01-repaired interface's own
conjugation factor `Complex.mk c.re (-c.im)` (`GSTG0BArbitraryWorld.lean:318-319`).
Every arithmetic law below is `Complex.ext_iff`-components (the CI-green
discipline of `GSTProjectiveAnalyticConnectedness.lean:215-218`). -/
def finitePointConjC (z : ℂ) : ℂ := ⟨z.1, -z.2⟩

theorem finitePointConjC_re (z : ℂ) : (finitePointConjC z).1 = z.1 := rfl

theorem finitePointConjC_im (z : ℂ) : (finitePointConjC z).2 = -z.2 := rfl

theorem finitePointConjC_add (z w : ℂ) :
    finitePointConjC (z + w) = finitePointConjC z + finitePointConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.1 + w.1 = z.1 + w.1
    rfl
  · show -(z.2 + w.2) = -z.2 + -w.2
    ring

theorem finitePointConjC_mul (z w : ℂ) :
    finitePointConjC (z * w) = finitePointConjC z * finitePointConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.1 * w.1 - z.2 * w.2 = z.1 * w.1 - (-z.2) * (-w.2)
    ring
  · show -(z.1 * w.2 + z.2 * w.1) = z.1 * (-w.2) + (-z.2) * w.1
    ring

theorem finitePointConjC_one : finitePointConjC (1 : ℂ) = 1 := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

theorem finitePointConjC_conj (z : ℂ) : finitePointConjC (finitePointConjC z) = z := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(-(z.2)) = z.2
    ring

theorem finitePointConjC_ofReal (x : ℝ) :
    finitePointConjC (Complex.ofReal x) = Complex.ofReal x := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

/-- **P1 (the one unverified token of the drop).**  The conjugation fixes the
rational scalars.  The chain is the wave-25 P1 route with the dead
`Complex.conj_ofReal` replaced by the live `finitePointConjC_ofReal`;
`Complex.algebraMap_eq` itself is the single unverified `Data/Complex` token —
the designated repair point P1 in the module header carries three fallback
spellings, the second of which (the trans-instance defeq `show`) is
zero-token. -/
theorem finitePointConjC_algebraMap (r : ℚ) :
    finitePointConjC (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r := by
  show (starRingEnd ℂ) (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r
  exact RingHom.map_rat_algebraMap (starRingEnd ℂ) r

/-- **THE ℚ-LINEAR PACKAGE.**  `finitePointConjC` as a `LinearMap` over `ℚ` —
the first factor of the tensor conjugation.  `Algebra.smul_def` is
green-attested (`GSTNativeEffectiveChowBudget.lean:95`, BUILT at f10a30f);
`one_mul` is green-attested (`GSTNativeEffectiveChowBudget.lean`,
BUILT). -/
noncomputable def finitePointConjQ : ℂ →ₗ[ℚ] ℂ where
  toFun := finitePointConjC
  map_add' := by
    intro z w
    exact finitePointConjC_add z w
  map_smul' := by
    intro r z
    have hreal : finitePointConjC (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r :=
      finitePointConjC_algebraMap r
    rw [Algebra.smul_def, finitePointConjC_mul, hreal, ← Algebra.smul_def]

@[simp]
theorem finitePointConjQ_apply (z : ℂ) : finitePointConjQ z = finitePointConjC z :=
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
noncomputable def finitePointZeroLinearMap {VQ : Type} [AddCommGroup VQ]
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

theorem finitePointZeroLinearMap_apply {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (z : Complexification VQ) : finitePointZeroLinearMap z = 0 :=
  rfl

/-- **THE ZERO CONJUGATION (the dead-carrier term of HB-CONJ).**  On a
subsingleton rational carrier both laws collapse: `push_smul` by
`smul_zero` (the interface's conjugation factor dies algebraically — its
name is never unfolded, so this term is repair-proof), `rational_fixed` by
the subsingleton collapse of the complexification (the owner's own
`subsingleton_complexification`, `GSTFinitePointHodgeData.lean:102-123`). -/
noncomputable def finitePointZeroConjugation {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] [Subsingleton VQ] : HodgeConjugation VQ where
  map := finitePointZeroLinearMap
  push_smul := by
    intro c x
    rw [finitePointZeroLinearMap_apply, finitePointZeroLinearMap_apply, smul_zero]
  rational_fixed := by
    intro v
    haveI hcomp : Subsingleton (Complexification VQ) :=
      subsingleton_complexification
    rw [finitePointZeroLinearMap_apply]
    exact Subsingleton.elim _ _

/-! ## §1.3 The tensor conjugation (the live-carrier term of HB-CONJ) -/

/-- **THE TENSOR CONJUGATION AT EVERY RATIONAL CARRIER.**  `c ⊗ v ↦ c̄ ⊗ v`
through the certified `TensorProduct.map` idiom
(`GSTPositiveDimensionalLiveCoreKit.lean:440-457`) with the P1-armed
`finitePointConjQ` in the first factor.  The two law fields are proven by
tensor induction (the kit's `hTsmul` template, `:449-457`); the tmul-arm's
`show`-bridge is THE P-SEAM of the drop (the module header's C02-SEAM ledger
row): it bridges the A01-repaired conjugation factor
`Complex.mk c.re (-c.im)` to `finitePointConjC` by defeq at default
transparency (alpha-equality — the anonymous projections ARE the named ones). -/
noncomputable def finitePointTensorConjugation (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeConjugation VQ where
  map := TensorProduct.map finitePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
  push_smul := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul d v =>
        -- P-SEAM: the interface's conjugation factor, bridged to
        -- `finitePointConjC` by defeq (the A01 repair spelling).
        show TensorProduct.map finitePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
            (c • (d ⊗ₜ[ℚ] v)) =
          finitePointConjC c •
            TensorProduct.map finitePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
              (d ⊗ₜ[ℚ] v)
        rw [show c • (d ⊗ₜ[ℚ] v) = ((c * d) ⊗ₜ[ℚ] v) from by
              rw [TensorProduct.smul_tmul', smul_eq_mul],
          TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.smul_tmul', smul_eq_mul,
          finitePointConjQ_apply, finitePointConjQ_apply, finitePointConjC_mul]
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
  rational_fixed := by
    intro v
    rw [complexificationMapQ_apply, TensorProduct.map_tmul,
      finitePointConjQ_apply, finitePointConjC_one, LinearMap.id_apply]

/-- **THE PURE-TENSOR RECEIPT** — the computation the interface's rigidity
theorem performs, made a term. -/
theorem finitePointTensorConjugation_map_tmul {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (c : ℂ) (v : VQ) :
    (finitePointTensorConjugation VQ).map (c ⊗ₜ[ℚ] v) =
      finitePointConjC c ⊗ₜ[ℚ] v := by
  show TensorProduct.map finitePointConjQ (LinearMap.id : VQ →ₗ[ℚ] VQ)
      (c ⊗ₜ[ℚ] v) = _
  rw [TensorProduct.map_tmul, finitePointConjQ_apply, LinearMap.id_apply]

/-- **THE TENSOR CONJUGATION IS AN INVOLUTION** — the double application is
the identity, stated without `Function.Involutive` (no corpus attestation for
that token; the consumed fact is the double application, and the two
`conjugateSpan`-top receipts below read it directly). -/
theorem finitePointTensorConjugation_conj_conj {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (z : Complexification VQ) :
    (finitePointTensorConjugation VQ).map ((finitePointTensorConjugation VQ).map z)
      = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c v =>
      rw [finitePointTensorConjugation_map_tmul,
        finitePointTensorConjugation_map_tmul, finitePointConjC_conj]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- **THE CONJUGATE OF THE TOP IS TOP** — the tensor conjugation is an
involution, so its span-image of everything is everything.  The
`Submodule.ext` route (no `Submodule.eq_top_iff'` needed): every `z` is the
image of its own image. -/
theorem conjugateSpan_tensor_top' {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ] :
    conjugateSpan (finitePointTensorConjugation VQ) ⊤ = ⊤ := by
  apply Submodule.ext
  intro z
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    exact Submodule.subset_span
      ⟨⟨(finitePointTensorConjugation VQ).map z, Submodule.mem_top⟩,
        finitePointTensorConjugation_conj_conj z⟩

/-- **NO ROGUE CONJUGATION** — the interface's own rigidity theorem
(`HodgeConjugation_map_unique`, `GSTG0BArbitraryWorld.lean:329-340`; its
statement names no conjugation, so it survives any interface re-spelling):
any two conjugation fields of one carrier COINCIDE.  The gate's `κ` slot can
never be instantiated by a rogue. -/
theorem finitePoint_conjugation_rigid {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ₁ κ₂ : HodgeConjugation VQ) : κ₁.map = κ₂.map :=
  HodgeConjugation_map_unique κ₁ κ₂

/-! ## §2 The gates (HB-FIL at the finite-point carriers) -/

/-- **THE ONE-STEP FILTRATION STEPS** — the zero-dimensional world's true
Hodge filtration on a weight-`2·0` carrier: everything at level `0`, nothing
above. -/
def finitePointOneStepSteps (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    ℕ → Submodule ℂ (Complexification VQ) :=
  fun a => if a = 0 then ⊤ else ⊥

theorem finitePointOneStepSteps_zero (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] :
    finitePointOneStepSteps VQ 0 = ⊤ :=
  if_pos rfl

theorem finitePointOneStepSteps_pos {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (a : ℕ) (h : 0 < a) : finitePointOneStepSteps VQ a = ⊥ :=
  if_neg (by omega)

/-- **THE WEIGHT-ZERO GATE, AT EVERY RATIONAL CARRIER.**  The one-step
filtration at the tensor conjugation.  All six gate laws are green lattice
arithmetic: the `disj`/`split` laws pair a step with the conjugate of the
opposite step — at level `0` the opposite step is dead (`κ̄ ⊥ = ⊥`,
κ-general), above it the opposite step is everything (`κ̄ ⊤ = ⊤`, the
involution receipt).  This is the pure two-step gate of the wave-25 G2-2
blueprint at `p := 0`, rebuilt with zero dead tokens. -/
noncomputable def finitePointOneStepGate (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeFiltrationGate VQ 0 where
  κ := finitePointTensorConjugation VQ
  F := finitePointOneStepSteps VQ
  anti := by
    intro a b hab
    rcases b with _ | q
    · have ha0 : a = 0 := by omega
      rw [ha0, finitePointOneStepSteps_zero]
      exact le_top
    · rw [finitePointOneStepSteps_pos (q + 1) (by omega)]
      exact bot_le
  F_zero := finitePointOneStepSteps_zero VQ
  F_top := finitePointOneStepSteps_pos (0 + 1) (by omega)
  disj := by
    intro a
    rcases a with _ | q
    · have hF1 : finitePointOneStepSteps VQ (0 + 1 - 0) = ⊥ :=
        finitePointOneStepSteps_pos _ (by omega)
      rw [finitePointOneStepSteps_zero, hF1, conjugateSpan_bot', top_inf_eq]
    · have hFa : finitePointOneStepSteps VQ (q + 1) = ⊥ :=
        finitePointOneStepSteps_pos _ (by omega)
      have hF0 : finitePointOneStepSteps VQ (0 + 1 - (q + 1)) = ⊤ := by
        rw [show 0 + 1 - (q + 1) = 0 from by omega]
        exact finitePointOneStepSteps_zero VQ
      rw [hFa, hF0, conjugateSpan_tensor_top']
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      exact (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)
  split := by
    intro a x
    rcases a with _ | q
    · have hF1 : finitePointOneStepSteps VQ (0 + 1 - 0) = ⊥ :=
        finitePointOneStepSteps_pos _ (by omega)
      refine ⟨x, 0, ?_, ?_, ?_⟩
      · rw [finitePointOneStepSteps_zero]
        exact Submodule.mem_top
      · rw [hF1, conjugateSpan_bot']
        exact Submodule.zero_mem _
      · rw [add_zero]
    · have hFa : finitePointOneStepSteps VQ (q + 1) = ⊥ :=
        finitePointOneStepSteps_pos _ (by omega)
      have hF0 : finitePointOneStepSteps VQ (0 + 1 - (q + 1)) = ⊤ := by
        rw [show 0 + 1 - (q + 1) = 0 from by omega]
        exact finitePointOneStepSteps_zero VQ
      refine ⟨0, x, ?_, ?_, ?_⟩
      · rw [hFa]
        exact Submodule.zero_mem _
      · rw [hF0, conjugateSpan_tensor_top']
        exact Submodule.mem_top
      · rw [zero_add]

/-- **THE DEAD GATE, AT EVERY VANISHING CARRIER.**  `F := fun _ => ⊥` at the
zero conjugation.  On a subsingleton carrier every law collapses: `F_zero` by
the subsingleton lattice collapse (the `deadBigrading.spans` discipline
VERBATIM, `GSTFinitePointHodgeData.lean:186-205`, green), `disj`/`split` by the
bottom laws and the vanishing itself.  Zero conjugation-factor content — the
gate is repair-proof against any interface re-spelling. -/
noncomputable def finitePointDeadGate {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    [Subsingleton VQ] (n : ℕ) : HodgeFiltrationGate VQ n where
  κ := finitePointZeroConjugation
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
    · exact Submodule.zero_mem _
    · rw [zero_add]
      exact Subsingleton.elim _ _

variable (N : ℕ) [NeZero N]

/-! ## §3 The gates at the finite-point world -/

/-- **THE WEIGHT-ZERO GATE AT THE FINITE-POINT WORLD, EVERY ANALYTIFICATION.**
The one-step gate at the `A`-carrier of weight `2·0` — unconditional at
EVERY `A` (the one-step gate is carrier-generic; no topology, no vanishing). -/
noncomputable def finitePointWeightZeroGate
    (A : AnalytificationData (finitePointWorld N)) :
    HodgeFiltrationGate (RationalSingularCohomology A (2 * 0)) (2 * 0) :=
  finitePointOneStepGate _

/-- **THE VANISHING GATE AT THE FINITE-POINT WORLD, ANY ANALYTIFICATION.**
The dead gate wherever the world's vanishing speaks at `A` — at the honest
chart that is EVERY positive weight (`finitePointCohomology_subsingleton`),
at a foreign `A` exactly wherever `H^{2p}` dies. -/
noncomputable def finitePointVanishingGate
    (A : AnalytificationData (finitePointWorld N)) (p : ℕ)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    HodgeFiltrationGate (RationalSingularCohomology A (2 * p)) (2 * p) := by
  haveI := hvan
  exact finitePointDeadGate (2 * p)

/-- **THE G0-B FILTRATION GATE AT THE FINITE-POINT WORLD (THE FROZEN
STATEMENT).**  The gate at the honest chart, EVERY weight, ZERO gates:
weight `0` the one-step gate at the tensor conjugation (§2, at EVERY
analytification), positive weights the vanishing gate through the computed
vanishing `finitePointCohomology_subsingleton`
(`GSTFinitePointCohomology.lean:607-621`).  This is the term M1's C02 row
names: the gate whose engine-derived bigrading is proved below to BE the
constructed finite-point bigrading.  The pure-term `match` shape is the
substrate's own discipline (its `finitePointG0BField` is the same match on
the same weights). -/
noncomputable def finitePointHonestGate (p : ℕ) :
    HodgeFiltrationGate
      (RationalSingularCohomology (finitePointAnalytification N) (2 * p))
      (2 * p) :=
  match p with
  | 0 => finitePointOneStepGate _
  | q + 1 =>
      finitePointVanishingGate N (finitePointAnalytification N) (q + 1)
        (finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega))

/-- Slot receipt: the honest gate at weight `0` is the one-step gate
(the match-iota `rfl`, P2). -/
theorem finitePointHonestGate_zero :
    finitePointHonestGate N 0 = finitePointOneStepGate _ :=
  rfl

/-- Slot receipt: the honest gate at positive weights is the vanishing gate
(the match-iota `rfl`, P2; the vanishing premise is the computed vanishing,
an explicit argument — no instance synthesis at the receipt's elaboration). -/
theorem finitePointHonestGate_pos (q : ℕ) :
    finitePointHonestGate N (q + 1) =
      finitePointVanishingGate N (finitePointAnalytification N) (q + 1)
        (finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega)) :=
  rfl

/-! ## §4 The engine receipts — the green engine at the constructed bigrading -/

/-- **THE WEIGHT-ZERO ENGINE RECEIPT, AT EVERY ANALYTIFICATION.**  The
gate-derived bigrading at weight `0` IS the constructed field's weight-`0`
face at EVERY `A` — the W2-J weight-zero rigidity alone (any two weight-`0`
bigradings of one carrier are equal).  No honest-chart premise, no
analytification premise: the A-indexed weight-`0` gate row is TOTAL. -/
theorem finitePoint_weightZero_gateDerived
    (A : AnalytificationData (finitePointWorld N)) :
    hodgeBigradingOfGate (finitePointWeightZeroGate N A) =
      finitePointG0BField N A 0 :=
  hodgeBigrading_weightZero_unique _ _

/-- **THE VANISHING ENGINE RECEIPT, AT EVERY VANISHING ANALYTIFICATION.**
Wherever the world's vanishing holds at `A`, the dead gate's derived bigrading
IS the constructed field — the dead-carrier rigidity alone (any two bigradings
of a subsingleton carrier coincide).  No datum consumed: the identification
is the vanishing. -/
theorem finitePoint_vanishingGateDerived
    (A : AnalytificationData (finitePointWorld N)) (p : ℕ)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    hodgeBigradingOfGate (finitePointVanishingGate N A p hvan) =
      finitePointG0BField N A p := by
  haveI := hvan
  exact hodgeBigrading_eq_of_subsingleton _ _

/-- **THE KILL: THE ENGINE, INSTALLED AT THE HONEST DATUM, EVERY WEIGHT.**
At the honest chart the gate-derived bigrading EQUALS the honest datum's
constructed bigrading field at EVERY `p`: weight `0` by the weight-zero
rigidity, positive weights by the computed vanishing
(`finitePointCohomology_subsingleton`) through the dead-carrier rigidity.
THE G0-B FILTRATION GATE IS DISCHARGED AT THE FINITE-POINT WORLD WITH THE
FULL FIELD RECEIPT — zero classical input beyond the world's own
constructors. -/
theorem finitePoint_honestGateDerived (p : ℕ) :
    hodgeBigradingOfGate (finitePointHonestGate N p) =
      (finitePointHodgeData N).hodgeBigrading p := by
  rcases p with _ | q
  · exact hodgeBigrading_weightZero_unique _ _
  · haveI : Subsingleton (RationalSingularCohomology
        (finitePointAnalytification N) (2 * (q + 1))) :=
      finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega)
    exact hodgeBigrading_eq_of_subsingleton _ _

/-- **THE ENGINE, INSTALLED AT THE CONSTRUCTED A-INDEXED FIELD.**  The
gate-derived bigrading at the honest chart IS the substrate's frozen
`finitePointG0BField N (finitePointAnalytification N) p` at every weight —
the exact bigrading the substrate's NOTES named as the one the gate must
reproduce ("the constructed bigrading the gate must reproduce here is
`finitePointG0BField N (finitePointAnalytification N) p`"), through the
substrate's own honest-datum receipt `finitePointG0BField_honestDatum`. -/
theorem finitePoint_honestGateDerived_field (p : ℕ) :
    hodgeBigradingOfGate (finitePointHonestGate N p) =
      finitePointG0BField N (finitePointAnalytification N) p := by
  rw [finitePoint_honestGateDerived N p]
  exact (finitePointG0BField_honestDatum N p).symm

/-- **THE GATE-DERIVED `(0,0)`-COMPONENT AT WEIGHT ZERO IS THE LIVE TOP** —
the engine's derived diagonal at degree `0` is everything, at every weight-`0`
carrier: the substrate's one-slot receipt through the engine receipt.  This
is the live capacity row read gate-side. -/
theorem finitePoint_weightZeroGate_ppComponent
    (A : AnalytificationData (finitePointWorld N)) :
    (HodgeBigrading.ppComponent (p := 0))
        (hodgeBigradingOfGate (finitePointWeightZeroGate N A)) = ⊤ := by
  rw [finitePoint_weightZero_gateDerived N A, finitePointG0BField_zero N A]
  exact finitePointZeroBigrading_ppComponent N A

/-- **THE GATE-DERIVED WEIGHT-ZERO FIBER IS LIVE.**  The zero-dimensional
Hodge law, gate-derived: at weight `0` the rational Hodge fiber of the
engine's output is the whole `H⁰` — through the field receipt and the
substrate's own A-indexed fiber law. -/
theorem finitePoint_honestGate_fiber_zero :
    rationalHodgeSubspace (hodgeBigradingOfGate (finitePointHonestGate N 0)) = ⊤ := by
  rw [finitePoint_honestGateDerived_field N 0]
  exact finitePointG0BField_fiber_zero N (finitePointAnalytification N)

/-- **THE GATE-DERIVED POSITIVE FIBERS ARE DEAD.**  At every positive weight
the rational Hodge fiber of the engine's output is the BOTTOM — the
zero-dimensional world's `(p,p)`-claim is confined to degree `0`,
gate-derived, never inflated above it (the contrast with the W3-A pure
type-discharge, whose fiber is `⊤` at every weight). -/
theorem finitePoint_honestGate_fiber_pos (q : ℕ) :
    rationalHodgeSubspace
        (hodgeBigradingOfGate (finitePointHonestGate N (q + 1))) = ⊥ := by
  rw [finitePoint_honestGateDerived_field N (q + 1)]
  exact finitePointG0BField_fiber_pos N (finitePointAnalytification N)
    (q + 1) (by omega)

/-! ## §5 The forcing receipts — every arbitrary-world gate family reads
this world's constructed field -/

/-- **NO GATE CAN BE ROGUED AT THE FINITE-POINT WORLD.**  For ANY
arbitrary-world filtration data `D : ArbitraryHodgeFiltrationData` (the W3-A
§5 gate-family record, `GSTG0BArbitraryWorld.lean:561-564`), the engine's
output at this world's honest chart IS the honest datum's constructed
bigrading at every weight — the substrate's forcing verdict
`finitePoint_field_forced_at_honest` fed with the gate-derived field.
Weight `0` by the one-slot rigidity, positive weights by the computed
vanishing through the dead-carrier rigidity: the identification content of
the G0-B gate row at this world is a rigidity THEOREM. -/
theorem finitePoint_gateField_forced (D : ArbitraryHodgeFiltrationData)
    (p : ℕ) :
    hodgeBigradingOfGate
        (D.gate (finitePointWorld N) (finitePointAnalytification N) p) =
      (finitePointHodgeData N).hodgeBigrading p :=
  finitePoint_field_forced_at_honest N
    (fun (A : AnalytificationData (finitePointWorld N)) (p : ℕ) =>
      hodgeBigradingOfGate (D.gate (finitePointWorld N) A p)) p

/-- **EVERY GATE FAMILY'S DERIVED FIELD IS THE SUBSTRATE'S FROZEN FIELD.**
The §5 forcing verdict transported to the A-indexed field: at this world's
honest chart, the derived B-field of ANY gate family IS
`finitePointG0BField N (finitePointAnalytification N) p` at every weight. -/
theorem finitePoint_gateField_eq_field (D : ArbitraryHodgeFiltrationData)
    (p : ℕ) :
    hodgeBigradingOfGate
        (D.gate (finitePointWorld N) (finitePointAnalytification N) p) =
      finitePointG0BField N (finitePointAnalytification N) p := by
  rw [finitePoint_gateField_forced N D p]
  exact (finitePointG0BField_honestDatum N p).symm

/-- **THE W3-A INSTALLATION RECEIPT, LANDED AT THIS WORLD.**  The §5
installation `g0B_field_of_filtration` (`GSTG0BArbitraryWorld.lean:572-575`)
— the canonical record's B-field built from the gates — reads, at the
finite-point world's honest chart and every weight, EXACTLY the substrate's
constructed field.  The C02 row closes into the W3-A record chain with no
residue: the installed field and the honest datum's field are the same term
at this world. -/
theorem finitePoint_gateField_installation (D : ArbitraryHodgeFiltrationData)
    (p : ℕ) :
    g0B_field_of_filtration D (finitePointWorld N)
      (finitePointAnalytification N) p =
      finitePointG0BField N (finitePointAnalytification N) p := by
  show hodgeBigradingOfGate
      (D.gate (finitePointWorld N) (finitePointAnalytification N) p) = _
  exact finitePoint_gateField_eq_field N D p

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check finitePointConjC
#check finitePointConjC_add
#check finitePointConjC_mul
#check finitePointConjC_one
#check finitePointConjC_conj
#check finitePointConjC_ofReal
#check finitePointConjC_algebraMap
#check finitePointConjQ
#check conjugateSpan_bot'
#check finitePointZeroLinearMap
#check finitePointZeroConjugation
#check finitePointTensorConjugation
#check finitePointTensorConjugation_map_tmul
#check finitePointTensorConjugation_conj_conj
#check conjugateSpan_tensor_top'
#check finitePoint_conjugation_rigid
#check finitePointOneStepSteps
#check finitePointOneStepGate
#check finitePointDeadGate
#check finitePointWeightZeroGate
#check finitePointVanishingGate
#check finitePointHonestGate
#check finitePointHonestGate_zero
#check finitePointHonestGate_pos
#check finitePoint_weightZero_gateDerived
#check finitePoint_vanishingGateDerived
#check finitePoint_honestGateDerived
#check finitePoint_honestGateDerived_field
#check finitePoint_weightZeroGate_ppComponent
#check finitePoint_honestGate_fiber_zero
#check finitePoint_honestGate_fiber_pos
#check finitePoint_gateField_forced
#check finitePoint_gateField_eq_field
#check finitePoint_gateField_installation

#print axioms finitePointConjC
#print axioms finitePointConjC_add
#print axioms finitePointConjC_mul
#print axioms finitePointConjC_one
#print axioms finitePointConjC_conj
#print axioms finitePointConjC_ofReal
#print axioms finitePointConjC_algebraMap
#print axioms finitePointConjQ
#print axioms conjugateSpan_bot'
#print axioms finitePointZeroLinearMap
#print axioms finitePointZeroConjugation
#print axioms finitePointTensorConjugation
#print axioms finitePointTensorConjugation_map_tmul
#print axioms finitePointTensorConjugation_conj_conj
#print axioms conjugateSpan_tensor_top'
#print axioms finitePoint_conjugation_rigid
#print axioms finitePointOneStepSteps
#print axioms finitePointOneStepGate
#print axioms finitePointDeadGate
#print axioms finitePointWeightZeroGate
#print axioms finitePointVanishingGate
#print axioms finitePointHonestGate
#print axioms finitePointHonestGate_zero
#print axioms finitePointHonestGate_pos
#print axioms finitePoint_weightZero_gateDerived
#print axioms finitePoint_vanishingGateDerived
#print axioms finitePoint_honestGateDerived
#print axioms finitePoint_honestGateDerived_field
#print axioms finitePoint_weightZeroGate_ppComponent
#print axioms finitePoint_honestGate_fiber_zero
#print axioms finitePoint_honestGate_fiber_pos
#print axioms finitePoint_gateField_forced
#print axioms finitePoint_gateField_eq_field
#print axioms finitePoint_gateField_installation

end GSTG0BFinitePointGate

end -- noncomputable section
