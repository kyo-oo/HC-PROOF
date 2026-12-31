/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-E12 — KILL THE R-OFF(0) AMENDMENT'S LAST ARM: THE POSITIVE-WEIGHT CHARGE AT THE AUGMENTED OFF-WORLDS

**Strike R6-E12 of the GST Hodge campaign (wave 26, the alien arm).**  The
R-OFF(0) amendment (`GSTOffWorldWeightZero.lean`, W4-D) re-landed the off-world
arm as `offWorldDatumAugmented` and closed it: the weight-`0` row through the
G0-C leaf (monogenic, cyclic at every connected-or-empty carrier), the
POSITIVE-weight rows through the stash wall (fibers `⊥`) and the BBHS
dead-chart engine (certificates free).  THE LAST ARM of that amendment is the
CHARGE CONTENT of those positive rows: the R3 correction stamp
(`GSTCorpusCorrections.lean:59-82`) demands that every consumer of the charge
condition carry the NONVANISHING conjunct — a detecting charge `delta ≠ 0`
killing the read range.  The task: kill the positive-weight charge at the
augmented off-worlds — either the detecting charge's nonvanishing row at the
augmented arm's positive weights, or the refutation receipt.

**THE CORPUS'S OWN LAWS DELIVER THE REFUTATION RECEIPT.**

* **Law 1 — THE SURJECTIVITY WALL (wave A).**  The arbitrary-world coordinate
  read `red V p ell : IntegralCycleGroup V p →+ (CodimensionPoint V.X p →₀
  ZMod ell)` is SURJECTIVE at EVERY world `V`, EVERY weight `p`, EVERY modulus
  `ell` (`GSTArbitraryWorldExactness.lean:236-238`, the constructed integral
  section `integralLift`).  A charge killing the range of a surjective read
  kills EVERYTHING: `delta = 0` by `AddMonoidHom.ext` (§1).  The corrected
  reference shape `GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing
  V p ell` is therefore REFUTED at the off-worlds (§2 — indeed at every world,
  every weight, every universe, every `ell`-torsion target).
* **Law 2 — THE STASH WALL.**  The positive-weight fibers of the augmented
  datum are `⊥` (`offWorldDatumAugmented_fiber_eq_bot`,
  `GSTOffWorldWeightZero.lean:403-406`), so every positive-weight class of the
  augmented off-world datum is ZERO (§4) — there is no nonzero geometric
  content for a detecting charge to detect.
* **Law 3 — THE CHART-SIDE CHARGE LIVES ELSEWHERE.**  The wave's detecting
  charge bank (`R6-B11/GSTChargeDetectionNonvanishing`) constructs its
  nonvanishing charge at the N-cohomology CHART (`HoleCoordinates s`, the
  channel read of the navigate·fold·navigate defect) — the corpus constructs
  no live chart at arbitrary off-worlds (the live-chart wiring lane's war).
  At the off-world READ SPACE — the layer the positive-weight charge
  condition actually addresses — only the zero charge exists.

So the positive weights of the augmented off-worlds stay FREE **BECAUSE** the
charge vanishes there — and this module proves the BECAUSE:

* **§1** — the vanishing engine: every charge killing the read range at the
  off-world is the zero charge (`offWorld_positiveWeight_charge_zero_forced`),
  hypothesis-free on the walls, universe-generic in the charge group.
* **§2** — the refutation receipt: the R3-corrected condition is REFUTED
  (`offWorld_positiveWeightChargeConditionNonvanishing_refuted`) and the
  program is closed both ways (`offWorld_positiveWeight_charge_program_closed`
  — the vacuous form holds through the zero-satisfiability stamp
  `GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable`, the
  corrected form dies).
* **§3** — THE WALL LEDGER, HONORED AND SUPERSEDED: the unique (zero) charge
  satisfies BOTH standing walls the corrections' consumer contract names — the
  tension wall (`ChargeAntisymmetry` under every endomorphism `σ`, invariance
  under every `σ`; the corpus wall `antisymmetry_vs_invariance_tension` fires
  consistently at the read space) and the carry wall (the additive carry law
  under every endomorphism `E`, with the corrected-read unchargedness
  `delta (b - E b) = 0` — the `satellite_charge_vanishes` arithmetic at the
  additive layer; the ℚ-linear wall shape is doctrinally barred at the
  `ell`-torsion read space — a `Module ℚ` typing trivializes it).  The
  surjectivity wall of §1 concludes the SAME verdict with NONE of the walls'
  hypotheses: the walls are honored and superseded.
* **§4** — THE NEGATIVE CONTROL: the positive-weight arm of the augmented
  datum is DEAD AT BOTH LAYERS (every class zero; no nonvanishing charge) and
  its freedom is FORCED — the dead-chart certificate is the ONLY route
  (`offWorldAugmented_positiveWeight_freedom_forced`).  This is the amendment's
  positive-weight negative control, the exact mirror of the weight-`0` arm's
  `noOrbitLawForZeroCycleClass` receipt (`GSTHodgeProofScope.lean:14-21`).
* **§5** — THE FAMILY-LEVEL STAMP at the amended family
  (`modelWorldAugmented_offWorld_positiveWeight_stamp` — free certificate +
  vacuous condition + refuted corrected condition at every off-world of
  `modelWorldFamilyAugmented`) and the SEAM (`offWorld_amendment_seam`): the
  amendment's two faces in one statement — the weight-`0` row LIVE (the G0-C
  leaf discharges it at connected-or-empty carriers), the positive rows FREE
  and UNDETECTABLE (the charge vanishes there by law).

HONESTY LEDGER
* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* Every receipt consumed is a LANDED corpus declaration, cited file:line;
  the refutations are THEOREMS about the landed layer (the zero-charge
  layer `offWorldChargeLayer` of §0 is the twin of the landed
  `weightZeroChargeLayer`, `GSTArbitraryChargeLayer.lean:168-174`).
* The two candidate kills were both surveyed: the detecting nonvanishing
  charge at the augmented arm's positive weights is REFUTED by Laws 1–3, and
  the corpus constructs no other route to it at the off-worlds; the
  refutation receipt is the kill the corpus's own laws deliver.
* Expected axiom set of every receipt: `[propext, Classical.choice,
  Quot.sound]`.
-/

import Mathlib
import GSTArbitraryChargeLayer
import GSTCorpusCorrections
import GSTOffWorldWeightZero
import GSTCancellerAntisymmetry

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped Classical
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
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryGeometryReturn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineAnalytification
open GSTFiniteLineHonestHodgeData
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTAmbientProjectiveChartLaw
open GSTProjectiveHodgeBigrading
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectivePointsGate
open GSTQuadricWorld
open GSTLineOneFoldSupply
open GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler
open GSTPerChartCertificate
open GSTHodgeProofSpine
open GSTModelWorldClosure
open GSTG0CArbitraryWorld
open GSTWeightZeroGateDischarge
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTArbitraryChargeLayer
open GSTOffWorldWeightZero

namespace GSTOffWorldPositiveWeightCharge

/-! ## §0 THE POSITIVE-WEIGHT CHARGE LAYER AT THE OFF-WORLD (constructed, zero)

The charge layer the R3 stamp addresses, instantiated at the arbitrary-world
lattice and read space at ANY weight `p` (the positive-weight rows included):
the wave-A read, the ZERO Bockstein, the wave-A torsion receipt, and the
definitional unchargedness of the zero homomorphism.  At `p = 0` this is
literally the landed `weightZeroChargeLayer`
(`GSTArbitraryChargeLayer.lean:168-174`); §1 proves that at EVERY weight the
zero charge is the ONLY charge on this read space. -/

/-- **THE OFF-WORLD CHARGE LAYER, CONSTRUCTED.**  The four producer
hypotheses of `ChargeLayer` at the arbitrary-world lattice and read space,
at every weight `p` (the positive-weight rows of the amendment included):
`red` is the wave-A coordinate read, `delta` is the ZERO Bockstein, `hT` is
the wave-A torsion receipt `readSpace_int_torsion`, and `hzero` is `rfl`
(the zero homomorphism is definitionally the constant-`0` map).  The twin
of the landed `weightZeroChargeLayer` at general weight. -/
def offWorldChargeLayer (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    ChargeLayer ell (GSTIntegralCycleGroup.IntegralCycleGroup V p)
      (CodimensionPoint V.X p →₀ ZMod ell) (CodimensionPoint V.X p →₀ ZMod ell) where
  red := GSTArbitraryWorldExactness.red V p ell
  delta := 0
  hT := GSTArbitraryWorldExactness.readSpace_int_torsion V p ell
  hzero := fun _ => rfl

/-- **THE CONSTRUCTED LAYER'S CHARGE IS THE ZERO CHARGE** (definitionally). -/
theorem offWorldChargeLayer_delta_eq_zero (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) :
    (offWorldChargeLayer V p ell).delta = 0 :=
  rfl

/-- **THE WEIGHT-ZERO TWIN RECEIPT.**  At weight `0` the constructed layer IS
the landed `weightZeroChargeLayer` — structure eta, field-by-field `rfl`. -/
theorem offWorldChargeLayer_weightZero_eq (V : SmoothProjectiveComplexScheme)
    (ell : ℕ) :
    offWorldChargeLayer V 0 ell = weightZeroChargeLayer V ell :=
  rfl

/-! ## §1 THE VANISHING THEOREM (the surjectivity wall)

The corpus's own wall: the wave-A read is SURJECTIVE at every world, weight
and modulus (`GSTArbitraryWorldExactness.lean:236-238`), so any additive
charge killing its range kills everything.  `AddMonoidHom.ext` promotes the
pointwise vanishing to `delta = 0`.  No wall hypotheses, no torsion law, no
2-torsion-freeness — the strongest wall in the corpus at this layer. -/

/-- **THE GENERAL VANISHING ENGINE.**  A charge killing the range of a
SURJECTIVE read is the zero charge: every `b : B` is `red a` for some `a`, and
`hzero a` evaluates the charge to `0`.  The corpus idiom
(`AddMonoidHom.ext` + the zero-application belt,
`GSTCarryLawFiniteWorld.lean:45-48` verbatim shape; `AddMonoidHom.ext` pinned
at `GSTIntegralCycleGroup.lean:228`, BUILT). -/
theorem charge_zero_forced_of_surjective {Λ B T : Type*}
    [AddCommGroup Λ] [AddCommGroup B] [AddCommGroup T]
    (red : Λ →+ B) (hsurj : Function.Surjective red)
    (delta : B →+ T) (hzero : ∀ a : Λ, delta (red a) = 0) :
    delta = 0 := by
  refine AddMonoidHom.ext fun b => ?_
  rw [AddMonoidHom.zero_apply]
  obtain ⟨a, ha⟩ := hsurj b
  rw [← ha]
  exact hzero a

/-- **THE POSITIVE-WEIGHT CHARGE AT THE OFF-WORLD VANISHES — FORCED.**  At
every world `V` (the off-worlds in particular), every weight `p` (the positive
weights of the amendment's arm in particular), every modulus `ell`, EVERY
`ell`-torsion charge group `T` and EVERY additive charge `delta` killing the
read range: `delta = 0`.  This is the surjectivity wall fired at the
off-world read space — the verdict both standing walls would give, obtained
with none of their hypotheses. -/
theorem offWorld_positiveWeight_charge_zero_forced (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) {T : Type*} [AddCommGroup T]
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T)
    (hzero : ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
      delta (GSTArbitraryWorldExactness.red V p ell a) = 0) :
    delta = 0 :=
  charge_zero_forced_of_surjective (GSTArbitraryWorldExactness.red V p ell)
    (GSTArbitraryWorldExactness.red_surjective V p ell) delta hzero

/-! ## §2 THE REFUTATION RECEIPT (the corrected condition dies at the off-world)

The R3-corrected reference shape
(`GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing`,
`GSTCorpusCorrections.lean:357-364` — the SAME existential as
`GSTArbitraryChargeLayer.PositiveWeightChargeCondition` with the conjunct
`delta ≠ 0` IN THE STATEMENT) is REFUTED at the off-world: the vanishing
theorem of §1 contradicts the nonvanishing conjunct under the corrected
condition's own unchargedness law.  The program is then closed both ways,
exactly as the R3 stamp's two-sided receipt demands: the vacuous form holds
(the zero-satisfiability stamp), the corrected form dies. -/

/-- **THE CORRECTED CONDITION IS REFUTED AT THE OFF-WORLD.**  No nonvanishing
charge killing the arbitrary-world read range exists — at any world `V`, any
weight `p` (the amendment's positive weights in particular), any modulus
`ell`, ANY universe of the charge group.  The witness destructured, the
instance on the table through the `haveI` belt (the wave's own §5 idiom), the
§1 engine forces `delta = 0`, the `delta ≠ 0` conjunct explodes.  The
detecting discharge the corrections demand at the off-world read space is
DEAD — this is the refutation receipt. -/
theorem offWorld_positiveWeightChargeConditionNonvanishing_refuted
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell := by
  rintro ⟨T, instT, delta, hT, hzero, hne⟩
  letI : AddCommGroup T := instT
  exact hne (@offWorld_positiveWeight_charge_zero_forced V p ell T instT delta hzero)

/-- **THE PROGRAM CLOSED BOTH WAYS (the R3 stamp, mirrored at the off-world).**
The vacuous condition holds at every world/weight/modulus (the landed
zero-satisfiability stamp `GSTCorpusCorrections.lean:346-349` — the zero
charge on the read space), and the corrected condition is REFUTED (§2).  The
charge layer at the off-world isolates NOTHING: a detection law consuming the
original condition there detects exactly the vanishing world. -/
theorem offWorld_positiveWeight_charge_program_closed (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) :
    GSTArbitraryChargeLayer.PositiveWeightChargeCondition V p ell ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell :=
  ⟨GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable V p ell,
    offWorld_positiveWeightChargeConditionNonvanishing_refuted V p ell⟩

/-! ## §3 THE WALL LEDGER (the standing walls, honored and superseded)

The corrections' consumer contract (`GSTCorpusCorrections.lean:79-82`) names
two standing walls every charge consumer owes: the tension wall
(`antisymmetry_vs_invariance_tension`, `GSTCancellerAntisymmetry.lean:49-61`
— antisymmetry and invariance under one endomorphism coexist only at the zero
charge) and the carry law consumed by `satellite_charge_vanishes`
(`GSTExoticSpaceConstruction.lean:29-35`).  At the off-world read space:

* the unique (zero) charge of §1 satisfies BOTH walls' hypothesis shapes,
  trivially — the vanishing world is the walls' own fixed point;
* the walls are STATABLE at the read space (in their additive forms — the
  ℚ-linear wall shape is doctrinally barred there: a `Module ℚ` typing on the
  `ell`-torsion read space trivializes it, the corpus's own coefficient
  doctrine) and they FIRE consistently;
* the surjectivity wall of §1 gives the SAME verdict with NONE of the walls'
  hypotheses — the walls are honored and superseded. -/

set_option linter.unusedVariables false in
/-- **WALL 1 HYPOTHESIS, SATISFIED AT THE UNIQUE CHARGE: ANTISYMMETRY.**  The
zero charge is antisymmetric under EVERY endomorphism `σ` of the read space —
both sides of `ChargeAntisymmetry` reduce to zero (the twin chain of
`GSTQuadricAntisymmetryDischarge.lean:162`). -/
theorem offWorld_zeroCharge_antisymmetric (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) {T : Type} [AddCommGroup T]
    (σ : (CodimensionPoint V.X p →₀ ZMod ell) →+ (CodimensionPoint V.X p →₀ ZMod ell)) :
    ChargeAntisymmetry σ (0 : (CodimensionPoint V.X p →₀ ZMod ell) →+ T) := by
  intro x
  rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, neg_zero]

set_option linter.unusedVariables false in
/-- **WALL 2 HYPOTHESIS, SATISFIED AT THE UNIQUE CHARGE: INVARIANCE.**  The
zero charge is invariant under every `σ` — definitional (the zero
homomorphism is definitionally the constant-`0` map, the landed `rfl`
receipt `weightZeroChargeLayer.hzero`, `GSTArbitraryChargeLayer.lean:174`). -/
theorem offWorld_zeroCharge_invariant (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) {T : Type} [AddCommGroup T]
    (σ : (CodimensionPoint V.X p →₀ ZMod ell) →+ (CodimensionPoint V.X p →₀ ZMod ell)) :
    ∀ x, (0 : (CodimensionPoint V.X p →₀ ZMod ell) →+ T) (σ x)
      = (0 : (CodimensionPoint V.X p →₀ ZMod ell) →+ T) x :=
  fun _ => rfl

set_option linter.unusedVariables false in
/-- **WALL 3 HYPOTHESIS, SATISFIED AT THE UNIQUE CHARGE: THE ADDITIVE CARRY
LAW.**  The zero charge carries every endomorphism `E` of the read space —
the carry hypothesis shape of `satellite_charge_vanishes`
(`GSTExoticSpaceConstruction.lean:30-31`) at the additive layer. -/
theorem offWorld_zeroCharge_carries (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) {T : Type} [AddCommGroup T]
    (E : (CodimensionPoint V.X p →₀ ZMod ell) →+ (CodimensionPoint V.X p →₀ ZMod ell)) :
    ∀ b, (0 : (CodimensionPoint V.X p →₀ ZMod ell) →+ T) (E b)
      = (0 : (CodimensionPoint V.X p →₀ ZMod ell) →+ T) b :=
  fun _ => rfl

set_option linter.unusedVariables false in
/-- **THE TENSION WALL FIRES CONSISTENTLY AT THE OFF-WORLD READ SPACE.**  At
the read space, the corpus's standing tension wall is statable and consistent:
whenever its hypotheses hold at a charge there, it concludes `delta = 0` —
the SAME verdict §1's surjectivity wall gives at every range-killing charge
with NONE of these hypotheses.  Honored and superseded. -/
theorem offWorld_tension_wall_consistent (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) {T : Type} [AddCommGroup T]
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T)
    (σ : (CodimensionPoint V.X p →₀ ZMod ell) →+ (CodimensionPoint V.X p →₀ ZMod ell))
    (hanti : ChargeAntisymmetry σ delta) (hinv : ∀ x, delta (σ x) = delta x)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) :
    delta = 0 :=
  antisymmetry_vs_invariance_tension σ delta hanti hinv htwo

set_option linter.unusedVariables false in
/-- **THE CARRY WALL FIRES CONSISTENTLY AT THE OFF-WORLD READ SPACE.**  Under
the additive carry law the corrected read `b - E b` is uncharged — the exact
arithmetic of `satellite_charge_vanishes` (`GSTExoticSpaceConstruction.lean:33-35`:
`map_sub`, `hcarry`, `sub_self`) at the additive layer.  At the zero charge
this is definitional; at every charge it is consistent with §1's verdict. -/
theorem offWorld_carry_wall_consistent (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) {T : Type*} [AddCommGroup T]
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T)
    (E : (CodimensionPoint V.X p →₀ ZMod ell) →+ (CodimensionPoint V.X p →₀ ZMod ell))
    (hcarry : ∀ b, delta (E b) = delta b) (b : CodimensionPoint V.X p →₀ ZMod ell) :
    delta (b - E b) = 0 := by
  rw [map_sub, hcarry, sub_self]

/-! ## §4 THE NEGATIVE CONTROL (the positive-weight arm is dead at both layers)

The stash wall kills the FIBER (every positive-weight class of the augmented
off-world datum is zero — `offWorldDatumAugmented_fiber_eq_bot`,
`GSTOffWorldWeightZero.lean:403-406`); the surjectivity wall kills the
CHARGE (§1–§2).  The dead-chart certificate at those weights is therefore the
FORCED route — the amendment's positive-weight negative control, mirroring the
weight-`0` arm's `noOrbitLawForZeroCycleClass` receipt. -/

/-- **EVERY POSITIVE-WEIGHT CLASS OF THE AUGMENTED OFF-WORLD DATUM IS ZERO.**
The fiber is `⊥` by the stash wall; `(Submodule.mem_bot ℚ).mp` extracts the
vanishing — the repo twin's own extraction
(`GSTOffWorldWeightZero.lean:413-420`, `Submodule.mem_bot` pinned at
`research/pin/mathlib-51e6992/Submodule_Lattice.lean:74`).  No nonzero
geometric content exists for a detecting charge to detect at these weights. -/
theorem offWorldDatumAugmented_positiveWeight_class_zero (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (hp : 0 < p)
    (x : ClassicalHodgeFiber V (offWorldDatumAugmented V) p) :
    (x : RationalSingularCohomology (offWorldDatumAugmented V).analytification (2 * p)) = 0 := by
  have hbot := offWorldDatumAugmented_fiber_eq_bot V p hp
  apply (Submodule.mem_bot ℚ).mp
  show (x : RationalSingularCohomology (offWorldDatumAugmented V).analytification (2 * p)) ∈
    (⊥ : Submodule ℚ
      (RationalSingularCohomology (offWorldDatumAugmented V).analytification (2 * p)))
  rw [← hbot]
  exact x.2

/-- **THE POSITIVE-WEIGHT ARM IS DEAD AT BOTH LAYERS.**  At every positive
weight `q + 1` of the augmented off-world datum and every modulus `ell`:
every fiber class is ZERO (the stash wall) and the R3-corrected detecting
charge condition is REFUTED (the surjectivity wall).  The detecting discharge
is dead at the cohomology layer AND at the charge layer — the two-layer
negative control the corpus demands for the amendment. -/
theorem offWorldDatumAugmented_positiveWeight_arm_dead (V : SmoothProjectiveComplexScheme)
    (q ell : ℕ) :
    (∀ x : ClassicalHodgeFiber V (offWorldDatumAugmented V) (q + 1),
      (x : RationalSingularCohomology (offWorldDatumAugmented V).analytification
          (2 * (q + 1))) = 0) ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V (q + 1) ell :=
  ⟨fun x => offWorldDatumAugmented_positiveWeight_class_zero V (q + 1) (Nat.succ_pos q) x,
    offWorld_positiveWeightChargeConditionNonvanishing_refuted V (q + 1) ell⟩

/-- **THE FREEDOM IS FORCED.**  At every positive weight of the augmented
off-world datum the cyclic certificate EXISTS (the BBHS dead-chart engine, the
landed amendment receipt `offWorldDatumAugmented_positiveWeight_certificate`,
`GSTOffWorldWeightZero.lean:431-436`) AND the detecting charge is REFUTED —
so the free certificate is the ONLY route, not a lazy one: the positive
weights stay free BECAUSE the charge vanishes there. -/
theorem offWorldAugmented_positiveWeight_freedom_forced (V : SmoothProjectiveComplexScheme)
    (q ell : ℕ) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumAugmented V) (q + 1),
        C.IsKrylovCyclic) ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V (q + 1) ell :=
  ⟨offWorldDatumAugmented_positiveWeight_certificate V (q + 1) (Nat.succ_pos q),
    offWorld_positiveWeightChargeConditionNonvanishing_refuted V (q + 1) ell⟩

/-! ## §5 THE FAMILY-LEVEL STAMP AND THE AMENDMENT SEAM -/

/-- **THE AMENDED FAMILY'S OFF-WORLD POSITIVE-WEIGHT ARM, STAMPED.**  At every
off-world `V` of `modelWorldFamilyAugmented` (`GSTOffWorldWeightZero.lean:531-550`),
every positive weight `q + 1`, every modulus `ell`: the cyclic certificate is
FREE (the dead-chart engine at the stash-dead fiber), the VACUOUS charge
condition holds (the R3 zero-satisfiability stamp), and the R3-CORRECTED
condition is REFUTED (§2).  The three-part stamp of the amendment's last arm:
free, vacuous, undetectable — the negative control the corpus demands. -/
theorem modelWorldAugmented_offWorld_positiveWeight_stamp (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n) (h₅ : V ≠ quadricWorld m)
    (q ell : ℕ) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamilyAugmented M ω n κ m Q V) (q + 1), C.IsKrylovCyclic) ∧
      GSTArbitraryChargeLayer.PositiveWeightChargeCondition V (q + 1) ell ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V (q + 1) ell := by
  have hval : modelWorldFamilyAugmented M ω n κ m Q V = offWorldDatumAugmented V := by
    simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄,
      dif_neg h₅]
  refine ⟨?_, GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable
    V (q + 1) ell, offWorld_positiveWeightChargeConditionNonvanishing_refuted V (q + 1) ell⟩
  rw [hval]
  exact offWorldDatumAugmented_positiveWeight_certificate V (q + 1) (Nat.succ_pos q)

/-- **THE AMENDMENT SEAM (the two faces of the augmented off-world arm).**  At
every connected-or-empty off-world: the weight-`0` row is LIVE — the G0-C leaf
discharges it (`offWorldDatumAugmented_weightZero_cyclic`,
`GSTOffWorldWeightZero.lean:495-506`) — while EVERY positive-weight row is
FREE and UNDETECTABLE (the dead-chart certificate plus the refuted corrected
charge condition).  The weight-`0` arm is the detecting discharge; the
positive-weight arm is the stamped vacuity.  This is the R-OFF(0) amendment
with its last arm closed as a THEOREM. -/
theorem offWorld_amendment_seam (V : SmoothProjectiveComplexScheme)
    (hsub : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (q ell : ℕ) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumAugmented V) 0,
        C.IsKrylovCyclic) ∧
      (∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumAugmented V) (q + 1),
        C.IsKrylovCyclic) ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V (q + 1) ell :=
  ⟨offWorldDatumAugmented_weightZero_cyclic V hsub,
    offWorldDatumAugmented_positiveWeight_certificate V (q + 1) (Nat.succ_pos q),
    offWorld_positiveWeightChargeConditionNonvanishing_refuted V (q + 1) ell⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTOffWorldPositiveWeightCharge.offWorldChargeLayer
#check @GSTOffWorldPositiveWeightCharge.offWorldChargeLayer_delta_eq_zero
#check @GSTOffWorldPositiveWeightCharge.offWorldChargeLayer_weightZero_eq
#check @GSTOffWorldPositiveWeightCharge.charge_zero_forced_of_surjective
#check @GSTOffWorldPositiveWeightCharge.offWorld_positiveWeight_charge_zero_forced
#check @GSTOffWorldPositiveWeightCharge.offWorld_positiveWeightChargeConditionNonvanishing_refuted
#check @GSTOffWorldPositiveWeightCharge.offWorld_positiveWeight_charge_program_closed
#check @GSTOffWorldPositiveWeightCharge.offWorld_zeroCharge_antisymmetric
#check @GSTOffWorldPositiveWeightCharge.offWorld_zeroCharge_invariant
#check @GSTOffWorldPositiveWeightCharge.offWorld_zeroCharge_carries
#check @GSTOffWorldPositiveWeightCharge.offWorld_tension_wall_consistent
#check @GSTOffWorldPositiveWeightCharge.offWorld_carry_wall_consistent
#check @GSTOffWorldPositiveWeightCharge.offWorldDatumAugmented_positiveWeight_class_zero
#check @GSTOffWorldPositiveWeightCharge.offWorldDatumAugmented_positiveWeight_arm_dead
#check @GSTOffWorldPositiveWeightCharge.offWorldAugmented_positiveWeight_freedom_forced
#check @GSTOffWorldPositiveWeightCharge.modelWorldAugmented_offWorld_positiveWeight_stamp
#check @GSTOffWorldPositiveWeightCharge.offWorld_amendment_seam

#print axioms offWorldChargeLayer
#print axioms offWorldChargeLayer_delta_eq_zero
#print axioms offWorldChargeLayer_weightZero_eq
#print axioms charge_zero_forced_of_surjective
#print axioms offWorld_positiveWeight_charge_zero_forced
#print axioms offWorld_positiveWeightChargeConditionNonvanishing_refuted
#print axioms offWorld_positiveWeight_charge_program_closed
#print axioms offWorld_zeroCharge_antisymmetric
#print axioms offWorld_zeroCharge_invariant
#print axioms offWorld_zeroCharge_carries
#print axioms offWorld_tension_wall_consistent
#print axioms offWorld_carry_wall_consistent
#print axioms offWorldDatumAugmented_positiveWeight_class_zero
#print axioms offWorldDatumAugmented_positiveWeight_arm_dead
#print axioms offWorldAugmented_positiveWeight_freedom_forced
#print axioms modelWorldAugmented_offWorld_positiveWeight_stamp
#print axioms offWorld_amendment_seam

end GSTOffWorldPositiveWeightCharge

end -- noncomputable section

/-
MODULE STATUS (Strike R6-E12 — the R-OFF(0) amendment's last arm, killed).

DELIVERED:
* §0 the constructed off-world charge layer (the zero-Bockstein twin of the
  landed `weightZeroChargeLayer`, at every weight) with its definitional
  receipts;
* §1 the vanishing engine and its firing at the off-world read space: EVERY
  range-killing charge is the zero charge (the surjectivity wall), at every
  world, weight, modulus, universe — hypothesis-free on the standing walls;
* §2 the refutation receipt: the R3-corrected condition
  `PositiveWeightChargeConditionNonvanishing` REFUTED, and the program closed
  both ways (vacuous form holds through the landed zero-satisfiability stamp,
  corrected form dies);
* §3 the wall ledger: the unique charge satisfies the tension and carry wall
  hypothesis shapes (antisymmetry, invariance, the additive carry law), both
  standing walls fire consistently at the read space, and the surjectivity
  wall supersedes them (same verdict, none of their hypotheses);
* §4 the two-layer negative control (every positive-weight class zero; the
  corrected condition refuted) and the FORCED freedom (free certificate ∧
  refuted charge);
* §5 the family-level three-part stamp at `modelWorldFamilyAugmented`'s
  off-world arm and the amendment seam (weight-`0` LIVE, positive rows FREE
  and UNDETECTABLE).

KILL VERDICT: the detecting charge's nonvanishing row at the augmented arm's
positive weights is REFUTED by the corpus's own laws (wave-A surjectivity +
the stash wall + the chart-side charge's alien residence); the delivered kill
is the REFUTATION RECEIPT — the positive weights stay free BECAUSE the
charge vanishes there, the walls honored, the vacuity stamped.

RESIDUAL: none at this layer.  The ℚ-linear wall shapes are barred at the
`ell`-torsion read space by the corpus's own coefficient doctrine (a `Module ℚ`
typing trivializes it); their additive twins are delivered.  The chart-side
nonvanishing charge (the wave's detection lane) lives at the N-cohomology
hole-coordinate charts — wiring live charts at arbitrary off-worlds is the
live-chart lane's war, and NOTHING here depends on it.

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`; the
expected receipt of every `#print axioms` above is the campaign's standard
three-entry set `[propext, Classical.choice, Quot.sound]`.

DESIGNATED CI REPAIR POINTS (no local build, by campaign law):

* (P1) The `dite` reduction `simp only [modelWorldFamilyAugmented, dif_neg h₁,
  …, dif_neg h₅]` — the repo twin's own P1 (`GSTOffWorldWeightZero.lean:577-579`,
  the landed `modelWorldFamily` idiom `GSTModelWorldClosure.lean:497-499`).
  If the def does not unfold: precede with `unfold modelWorldFamilyAugmented`
  (or `delta`), keep the `dif_neg` rewrites.
* (P2) The `rw [hval]` into the certificate type (§5 first conjunct) — the
  repo twin's own move (`GSTOffWorldWeightZero.lean:635-639`).  Fallback:
  `exact hval ▸ offWorldDatumAugmented_positiveWeight_certificate V (q + 1)
  (Nat.succ_pos q)` (direction to be read off the elaborated motive at CI).
* (P3) The universe assignment in the two conjunctions carrying
  `PositiveWeightChargeCondition` (§2 second theorem, §5 second conjunct):
  the stamp `positiveWeightChargeCondition_zero_satisfiable` fixes the
  universe at `.{0}` (the read space is `Type 0`) — `GSTCorpusCorrections`'s
  own P2.  If the elaborator generalizes the universe instead of assigning
  it, pin the def explicitly (`PositiveWeightChargeCondition.{0}`) or carry
  the witness through `ULift`.
* (P4) The `AddMonoidHom.ext` goal shape in §1 (engine): if `(0 : B →+ T) b`
  is already elaborated to `0` on the right, drop the
  `rw [AddMonoidHom.zero_apply]` belt; if it elaborates as the application,
  keep it (`GSTCancellerAntisymmetry.lean:60`'s own belt).  The `obtain`
  destructuring rides `Function.Surjective`'s core defeq (the green twin
  `GSTExoticSpaceConstruction.lean:22-24`).
* (P5) The §2 `rintro ⟨T, instT, delta, hT, hzero, hne⟩` destructuring + the
  `haveI : AddCommGroup T := instT` belt — the wave's §5 idiom (duplicate
  instance locals are harmless: `GSTPointWorldOrbitLaw.lean:189`,
  `GSTAmbientWeightZeroAugmentation.lean:326`, both BUILT).  Fallbacks, in
  order: (a) the fully-explicit firing
  `exact hne (@offWorld_positiveWeight_charge_zero_forced V p ell T instT
  delta hzero)` (every instance passed by hand — no synthesis, no belt);
  (b) `obtain` + `resetI` + the belt; (c) `unfold
  GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing` before
  the destructuring.
* (P6) The structure-eta `rfl` receipts (§0): `offWorldChargeLayer_delta_eq_zero`
  and `offWorldChargeLayer_weightZero_eq` ride eta + projection-of-literal
  (`zeroCycleClassData_degenerateFamily`, `GSTDegenerateFamilyRefutation.
  lean:132-134` precedent).  If eta stalls at a pin, rebuild the layer
  field-by-field from `ChargeLayer.mk` and close each field by `rfl`.
* (P7) `(Submodule.mem_bot ℚ).mp` + the `rw [← hbot]` fiber bridge (§4 first
  theorem) — the repo twin's own P3 (`GSTOffWorldWeightZero.lean:413-420`;
  corpus idiom `GSTModelWorldClosure.lean:184-194`,
  `GSTPositiveDimensionalLiveCoreKit.lean:248`; pin
  `research/pin/mathlib-51e6992/Submodule_Lattice.lean:74`).  Fallback:
  `(Submodule.mem_bot (R := ℚ)).mp` spelling, or `Submodule.eq_bot_iff`
  extraction.
* (P8) The zero-application defeq receipts `fun _ => rfl` (§3 invariance and
  carry at the zero charge) — the landed precedent
  `weightZeroChargeLayer.hzero` (`GSTArbitraryChargeLayer.lean:174`).  Belt
  fallback: `fun x => by rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]`.
* (REG) Registration (CI-only law): this drop lands FLAT at the repo root and
  is appended to the roots of `GSTHodgeProofSpineLib` (the verdict lib — the
  list carrying `"GSTOffWorldWeightZero"`), with the module inventory
  regenerated AFTER the lakefile edit (the sequencing law).  It imports the
  `GSTModelWorldClosure` cone through `GSTOffWorldWeightZero` and
  `GSTCorpusCorrections` — it lands as a spine-lib ROOT and is NEVER imported
  by an ACTIVE/DIAGNOSTICS lane entry (REGISTRATION-RECIPE T1: the endgame
  fires inside its own root).
-/
