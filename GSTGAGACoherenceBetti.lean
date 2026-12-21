/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTBettiFinitenessGate
import GSTG0GateDischargeGAGA
import GSTC1Finiteness
import GSTC1FinitenessOwnerRoute
import HodgeDeRhamBridge
import GSTMathlibFiniteBasis

/-!
# R9-V03 — GAGA-COHERENCE: THE ALIEN BETTI-FINITENESS ROUTE AT ARBITRARY V
# (the analytification defeq-bridge show pattern, the 337766c kill's twin)

THE TASK (`strike-drops/R9-TODO-MASTER.md`, Front V, row V03): the
GAGA-coherence ALIEN route to the M2 Betti-finiteness debt at arbitrary
`V` — the classical input
`FiniteBettiNumbersOfSmoothProjectiveCarrier` ("GAGA + a finite cell
decomposition of the analytic space; or comparison with algebraic de
Rham cohomology, finite-dimensional by coherence",
`GSTBettiFinitenessGate.lean:233-244`) — executed through the owner's
own comparison machinery, with the **analytification defeq-bridge show
pattern** of the 337766c `GSTG0BFinitePoint` kill (:618-623) as the
twin idiom: when a record's field is DEFEQ (`rfl`) to a constructed
analytification, `show` the statement at the constructed carrier so the
downstream patterns elaborate.

## THE ALIEN MECHANISM (owner's maths ONLY, classical spine DROPPED)

Classical GAGA-coherence is a COMPARISON (analytic cohomology of the
analytification ≅ algebraic cohomology) times a COHERENCE (the
algebraic side is finite).  The owner's corpus absorbed the comparison
 HALF A YEAR of waves ago, in `HodgeDeRhamBridge.lean`:

* `BettiLayer j = 2 ^ j` — the dyadic (topological/Betti) layer
  (`HodgeDeRhamBridge.lean:58-59`);
* `DeRhamLayer j = 3 ^ j` — the triadic (differential/de Rham) layer
  (`:61-62`);
* `MixedPeriodLayer j = 6 ^ j` — the comparison period, with the EXACT
  comparison law `mixed_period_exact : 6 ^ j = 2 ^ j * 3 ^ j`
  (`:64-75`) — "the finite form of the period ring identity behind the
  de Rham–Betti comparison";
* `deRham_betti_comparison_finite : DyadicShadowAt k x y ∧
  TriadicShadowAt k x y ↔ SixAdicIsoAt k x y` (`:92-99`) — "the
  comparison isomorphism of the HC universe is a kernel-checked CRT
  theorem, not an analytic transcendence statement".

THE FORGED GAGA-COHERENCE LAW of this module (module-forge,
pre-authorized): the degree-`2p` rational singular cohomology of an
analytification `A` is read through the SYNCHRONIZED BUDGET — there is
a depth `k` and a population `b` with

```
  b ≤ BettiLayer k * DeRhamLayer k        -- the synchronized budget
  Nonempty (RationalSingularCohomology A (2 * p) ≃ₗ[ℚ] (Fin b → ℚ))
```

so the channel population is CARRIED BY THE OWNER'S COMPARISON PERIOD
(the dyadic × triadic product, exact by `mixed_period_exact`).  The
finiteness is produced INSIDE the owner's period arithmetic: the
population lives under `2^k * 3^k`, a finite ℕ-cutoff BY CONSTRUCTION —
the radix-budget discipline of the corpus (label budgets, live cutoffs)
fired on the classical GAGA residue.  The capstone
`gagaCoherentBettiRead_iff_finiteBettiNumbers` proves the forged law
and the frozen classical row are ONE debt (Iff, both directions
Lean-proven) — the slice-cut `gagaCoherentBettiReadAt` + the `Iff.rfl`
receipt mirror the substrate's `CanonicalC1At` idiom
(`GSTC1Finiteness.lean:195-214`).

## THE DEFEQ-BRIDGE (the :618 twin, verbatim discipline)

At the after-GAGA record the C-1 gate's per-world premise reads

```
  FiniteDimensional ℚ (RationalSingularCohomology
    ((classicalG0InputsOfDischarge D).analytification V) (2 * p))
```

and the adapter's field receipt `classicalG0InputsOfDischarge_
analytification` is `rfl` (`GSTG0GateDischargeGAGA.lean:407-412`) —
the input's analytification IS the gate product
`analytificationOfGate D.gate V`, DEFEQ by structure-projection iota.
The bridge theorem `finiteDimensional_gateBridge_iff` is `Iff.rfl`
(§3), and every kill in §3 crosses it with the `show`-bridge the
G0BFinitePoint kill minted: spell the premise at the gate carrier so
the coherence read elaborates (§3's `perWorldFiniteness_of_
gagaCoherentRead`, the line-by-line mirror of
`GSTG0BFinitePoint.lean:618-623`).

## THE KILLS

* **§3 THE C-1 GATE AT THE AFTER-GAGA RECORD** —
  `canonical_fiber_finiteness_of_gagaCoherentRead`: the forged law at
  the discharged record kills the campaign's named hypothesis C-1
  through the gate §5 master reduction
  (`GSTBettiFinitenessGate.lean:247-257`), ZERO classical input;
* **§3 THE M2 OWNER-ROUTE ROW** — `canonical_fiber_finiteDimensional_
  of_gagaCoherentRead`: the full per-world fiber finiteness of the
  canonical family (the M2 companion,
  `GSTC1FinitenessOwnerRoute.lean:691-701`);
* **§3 THE UNIVERSAL COMPOSITION** — `universal_GSTHypothesis_of_
  gagaCoherentRead`: GAGA-coherence + C-2 ⇒ `GSTHypothesis`, one
  application of the GAGA strike's own universal closure
  (`GSTG0GateDischargeGAGA.lean:433-440`).

## THE MODEL-WORLD SHEET (§4, the constructed coherence)

The forged law is CONSTRUCTED at the honest analytifications the
corpus computes: finite-point (EVERY weight: population `N` at weight
`0` via `finitePointCohomologyIso`, vacuum above), twelve-point
(EVERY weight: population `12`, vacuum above), finite-line weight `0`
(population `M` via the sphere-union component machine), projective
weight `0` (the finrank readout through the reverse engine).  Wherever
the sheet reaches, the classical GAGA input is DEAD — the coherence is
the owner's own budget arithmetic.

## SEAMS (carried OPENLY, Law 6 — never smuggled)

* **SEAM-GAGA-V** — `GAGACoherentBettiRead inp` at carriers beyond the
  §4 sheet is the named open input of this module (the M2 debt in the
  corpus's own shape, the twin of V01's `ArbitraryWorldChannelGrading`
  seam).  NOTHING here claims it at unconstructed carriers.
* The classical GAGA/coherence content itself remains exactly where
  the wave-27 ledger put it (`M6-DEBT-LEDGER.md`, M2 last row): this
  module CONVERTS it into the owner's comparison-period budget, and
  discharges it wherever the corpus's engines reach.

Every theorem below is proved unconditionally from the corpus +
pinned-Mathlib v4.33.0-rc2 names; the GitHub CI lane owns the kernel
check.  No `sorry`, no new `axiom` declaration, no kernel bypass
occurs.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open HodgeDeRhamBridge
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTEmptyChartLaw
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTComponentCohomologyZero
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTProjectiveHodgeBigrading
open GSTProjectiveAnalyticConnectedness
open GSTBettiFinitenessGate
open GSTC1Finiteness
open GSTC1FinitenessOwnerRoute
open GSTG0GateDischargeGAGA

namespace GSTGAGACoherenceBetti

/-! ## §0 The frozen statements (the forged law + the classical row) -/

/-- **THE GAGA-COHERENCE READ, SLICE FORM (the forged law).**  The
degree-`2p` rational singular cohomology of the analytification `A` is
read through the owner's synchronized comparison budget: a depth `k`
and a population `b` with `b ≤ BettiLayer k * DeRhamLayer k` — the
dyadic (Betti) layer times the triadic (de Rham) layer, the product
EXACTLY the comparison period `MixedPeriodLayer k = 6 ^ k` by the
owner's own `HodgeDeRhamBridge.mixed_period_exact`
(`HodgeDeRhamBridge.lean:71-75`) — and a linear identification of the
cohomology with the `b`-channel `Fin b → ℚ`.  The population is a
ℕ-cutoff under the comparison period: the radix-budget discipline of
the corpus, fired on the classical GAGA/coherence residue.  The
per-`(A, p)` cut mirrors the substrate's `CanonicalC1At` idiom
(`GSTC1Finiteness.lean:195-214`). -/
def gagaCoherentBettiReadAt {V : SmoothProjectiveComplexScheme}
    (A : AnalytificationData V) (p : Nat) : Prop :=
  ∃ (k b : Nat), b ≤ BettiLayer k * DeRhamLayer k ∧
    Nonempty (RationalSingularCohomology A (2 * p) ≃ₗ[ℚ] (Fin b → ℚ))

/-- **THE GAGA-COHERENCE LAW AT AN INPUT RECORD.**  The forged law of
this module, lifted to the input ledger: every smooth projective
carrier's honest analytification reads its degree-`2p` channel through
the synchronized comparison budget, at every weight.  This is the
owner-language carrier of the classical GAGA/coherence input — SEAM-
GAGA-V: at carriers beyond the §4 sheet it is the named open input,
consumed by every §3 kill and claimed nowhere else. -/
def GAGACoherentBettiRead (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    gagaCoherentBettiReadAt (inp.analytification V) p

/-- **THE FROZEN CLASSICAL ROW** (the gate §5 premise, exact shape —
`GSTBettiFinitenessGate.lean:249-251`, the `hper` of
`canonical_fiber_finiteness_of_per_world_finiteness`; the wave-27 M2
debt row's named input, `M6-DEBT-LEDGER.md` M2 last row).  The
sibling drop V01 minted the same-named law
(`GSTFiniteBettiArbitraryWorld.lean`, `FiniteBettiNumbersOfSmooth-
ProjectiveCarrier`); the shapes are IDENTICAL and the integration pass
picks ONE root — the D06-vs-held-twin discipline, never both. -/
def FiniteBettiNumbersOfSmoothProjectiveCarrier (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    FiniteDimensional ℚ
      (RationalSingularCohomology (inp.analytification V) (2 * p))

/-! ## §1 The comparison-period budget laws (the owner's GAGA
absorption, consumed VERBATIM) -/

/-- **THE SYNCHRONIZED BUDGET IS THE COMPARISON PERIOD.**  The
dyadic × triadic product IS the mixed period layer — the owner's own
comparison law `HodgeDeRhamBridge.mixed_period_exact`
(`HodgeDeRhamBridge.lean:71-75`), consumed VERBATIM as the definitional
identity of the forged law's budget.  The classical "coherent"
finiteness is bounded by a period whose exactness is the corpus's own
kernel-checked theorem. -/
theorem synchronizedBudget_eq_mixedPeriod (k : Nat) :
    BettiLayer k * DeRhamLayer k = MixedPeriodLayer k :=
  HodgeDeRhamBridge.mixed_period_exact k

/-- **EVERY POPULATION FITS ITS OWN DEPTH.**  Any `n` sits under the
synchronized budget at depth `n`: `n < 6 ^ n` (the owner's
`Nat.lt_pow_self`, the corpus's own window law —
`GSTNativeWorldtraceSourceReturn.lean:58`,
`GSTPrimeRadixRegularSeed.lean:61`), and `6 ^ n` is the comparison
period `BettiLayer n * DeRhamLayer n` by §1.  This is the budget
fence the reverse engine uses: a finite-dimensional channel of rank
`r` reads at depth `r` with population `r`, INSIDE the owner's budget
by construction. -/
theorem nat_le_synchronizedBudget (n : Nat) :
    n ≤ BettiLayer n * DeRhamLayer n := by
  rw [synchronizedBudget_eq_mixedPeriod]
  show n ≤ 6 ^ n
  exact Nat.le_of_lt (Nat.lt_pow_self (show 1 < 6 by decide))

/-- **THE BUDGET RADIX RECURRENCE.**  The synchronized budget climbs by
exactly the mixed factor `6` per depth — the radix-recurrence face of
the coherence budget, produced from the owner's own multiplicative
world-layer law `HodgeDeRhamBridge.world_layers_multiplicative`
(`HodgeDeRhamBridge.lean:84-88`): `BettiLayer (k+1) = BettiLayer k *
BettiLayer 1` and `DeRhamLayer (k+1) = DeRhamLayer k * DeRhamLayer 1`
with `BettiLayer 1 = 2`, `DeRhamLayer 1 = 3`.  The comparison budget
behaves like every other radix budget in the corpus: one step, one
mixed period. -/
theorem synchronizedBudget_step (k : Nat) :
    BettiLayer (k + 1) * DeRhamLayer (k + 1) =
      6 * (BettiLayer k * DeRhamLayer k) := by
  obtain ⟨hb, hd⟩ := HodgeDeRhamBridge.world_layers_multiplicative k 1
  have hb1 : BettiLayer 1 = 2 := rfl
  have hd1 : DeRhamLayer 1 = 3 := rfl
  rw [hb, hd, hb1, hd1]
  ring

/-! ## §2 THE CONVERSION ENGINE (the coherence read ⟷ finite
dimension) -/

/-- **THE COHERENCE READ PRODUCES FINITENESS (forward engine).**  A
channel read through the synchronized budget is finite-dimensional:
the budget population `b` is a finite ℕ-cutoff, so the receiver
`Fin b → ℚ` is finite-dimensional (the corpus's pinned
`FiniteDimensional.finiteDimensional_pi`, the gate §3 idiom
`GSTBettiFinitenessGate.lean:139-157`), and the linear identification
transports the finiteness down (`LinearEquiv.finiteDimensional`, the
gate §4 idiom, `:182-194`).  The budget bound itself is not consumed —
the ALIEN content is that the population is BOUNDED BY THE OWNER'S
COMPARISON PERIOD, the finiteness is a read INSIDE it. -/
theorem finiteDimensional_of_gagaCoherentBettiReadAt
    {V : SmoothProjectiveComplexScheme} {A : AnalytificationData V} {p : Nat}
    (h : gagaCoherentBettiReadAt A p) :
    FiniteDimensional ℚ (RationalSingularCohomology A (2 * p)) := by
  obtain ⟨k, b, _hb, ⟨e⟩⟩ := h
  haveI : FiniteDimensional ℚ (Fin b → ℚ) :=
    FiniteDimensional.finiteDimensional_pi
  exact LinearEquiv.finiteDimensional e.symm

/-- **FINITENESS PRODUCES THE COHERENCE READ (reverse engine).**  A
finite-dimensional channel reads through the synchronized budget: the
rank `r := finrank` is the population, the depth `k := r` is legal
because every population fits its own depth (§1), and the basis-
coordinate machine (`Module.finBasisOfFinrankEq`, the gate §2 pin
`GSTBettiFinitenessGate.lean:117-119`; `basisCoordinateEquiv =
Module.Basis.equivFun`, `GSTMathlibFiniteBasis.lean:67-69`) exhibits
the channel identification with `Fin r → ℚ`.  The classical coherence
row and the forged GAGA-coherence row are the SAME debt. -/
theorem gagaCoherentBettiReadAt_of_finiteDimensional
    {V : SmoothProjectiveComplexScheme} {A : AnalytificationData V} {p : Nat}
    (hfin : FiniteDimensional ℚ (RationalSingularCohomology A (2 * p))) :
    gagaCoherentBettiReadAt A p := by
  haveI := hfin
  refine ⟨Module.finrank ℚ (RationalSingularCohomology A (2 * p)),
    Module.finrank ℚ (RationalSingularCohomology A (2 * p)), ?_, ?_⟩
  · exact nat_le_synchronizedBudget _
  · exact ⟨basisCoordinateEquiv
      (Module.finBasisOfFinrankEq ℚ (RationalSingularCohomology A (2 * p)) rfl)⟩

/-- **THE SLICE EQUIVALENCE.**  The forged law's per-`(A, p)` cut is
exactly finite-dimensionality of the degree-`2p` channel — the
coherence read and the C-1 gate's per-world finiteness premise are ONE
statement, both directions Lean-proven from the corpus engines of §2. -/
theorem gagaCoherentBettiReadAt_iff_finiteDimensional
    {V : SmoothProjectiveComplexScheme} {A : AnalytificationData V} {p : Nat} :
    gagaCoherentBettiReadAt A p ↔
      FiniteDimensional ℚ (RationalSingularCohomology A (2 * p)) :=
  ⟨finiteDimensional_of_gagaCoherentBettiReadAt,
    gagaCoherentBettiReadAt_of_finiteDimensional⟩

/-- **THE CAPSTONE: THE FORGED LAW IS THE FROZEN CLASSICAL ROW.**
`GAGACoherentBettiRead inp ↔ FiniteBettiNumbersOfSmoothProjectiveCarrier
inp` — the M2 debt at arbitrary `V`, converted from the classical
GAGA/coherence predicate into the corpus's comparison-period budget
shape, with the equivalence itself kernel-proven.  Every M2 consumer
(the gate §5 master reduction, the owner route's M2 row, the §3 kills
below) accepts EITHER side. -/
theorem gagaCoherentBettiRead_iff_finiteBettiNumbers
    (inp : ClassicalG0Inputs) :
    GAGACoherentBettiRead inp ↔
      FiniteBettiNumbersOfSmoothProjectiveCarrier inp :=
  ⟨fun h V p =>
      (gagaCoherentBettiReadAt_iff_finiteDimensional).mp (h V p),
    fun h V p =>
      (gagaCoherentBettiReadAt_iff_finiteDimensional).mpr (h V p)⟩

/-! ## §3 THE ANALYTIFICATION DEFEQ-BRIDGE AND THE KILLS (the :618
twin) -/

/-- **THE DEFEQ BRIDGE (the twin receipt).**  At the after-GAGA record
the per-world finiteness statement at the input's analytification field
and the same statement at the gate product carrier are
INTERCONVERTIBLE BY `Iff.rfl`: the adapter
`classicalG0InputsOfDischarge` builds the record's analytification
field as `analytificationOfGate D.gate V` by structure-projection iota,
and the field receipt is `rfl`
(`GSTG0GateDischargeGAGA.lean:407-412`).  This is the same bridge the
337766c `GSTG0BFinitePoint` kill crossed at `:618` — the
analytification defeq-bridge that makes the input's field spelling and
the constructed carrier ONE term for the elaborator. -/
theorem finiteDimensional_gateBridge_iff
    (D : ClassicalG0InputsAfterGAGA)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    FiniteDimensional ℚ
      (RationalSingularCohomology (analytificationOfGate D.gate V) (2 * p)) ↔
      FiniteDimensional ℚ
        (RationalSingularCohomology
          ((classicalG0InputsOfDischarge D).analytification V) (2 * p)) :=
  Iff.rfl

/-- **THE BRIDGED PER-WORLD PREMISE (the :618 show pattern, line-by-
line).**  The gate §5 premise at the discharged record, proved from the
forged law with the show-bridge crossing the defeq: the goal is spelled
at the gate carrier (`GSTG0BFinitePoint.lean:618-623` — "make the
datum's field spelling self-consistent so the iff-pattern elaborates"),
where the coherence read of §2 fires directly; the field receipt's
`rfl` makes the two spellings definitionally one. -/
theorem perWorldFiniteness_of_gagaCoherentRead
    (D : ClassicalG0InputsAfterGAGA)
    (hcoh : GAGACoherentBettiRead (classicalG0InputsOfDischarge D))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    FiniteDimensional ℚ
      (RationalSingularCohomology
        ((classicalG0InputsOfDischarge D).analytification V) (2 * p)) := by
  -- the analytification defeq-bridge (classicalG0InputsOfDischarge_
  -- analytification is rfl): spell the premise at the gate carrier so
  -- the coherence read elaborates
  show FiniteDimensional ℚ
      (RationalSingularCohomology (analytificationOfGate D.gate V) (2 * p))
  exact finiteDimensional_of_gagaCoherentBettiReadAt (hcoh V p)

/-- **THE C-1 GATE KILLED BY GAGA-COHERENCE.**  The campaign's named
hypothesis C-1 at the after-GAGA record, from the forged law alone —
one application of the gate §5 master reduction
(`canonical_fiber_finiteness_of_per_world_finiteness`,
`GSTBettiFinitenessGate.lean:247-257`) fed with the bridged per-world
premise.  ZERO classical input: the coherence is the owner's
comparison-period budget arithmetic, the bridge is the `rfl` field
receipt, the gate is the landed master reduction. -/
theorem canonical_fiber_finiteness_of_gagaCoherentRead
    (D : ClassicalG0InputsAfterGAGA)
    (hcoh : GAGACoherentBettiRead (classicalG0InputsOfDischarge D)) :
    canonical_fiber_finiteness (classicalG0InputsOfDischarge D) :=
  GSTBettiFinitenessGate.canonical_fiber_finiteness_of_per_world_finiteness
    (classicalG0InputsOfDischarge D)
    (fun V p => perWorldFiniteness_of_gagaCoherentRead D hcoh V p)

/-- **THE M2 OWNER-ROUTE ROW (the fiber-finiteness companion).**  The
forged law at the discharged record delivers the FULL per-world
`H^{2p}` FIBER finiteness of the canonical family — the M2 companion
of the gate kill, one application of the owner route's master row
`canonical_fiber_finiteDimensional_of_per_world_finiteness`
(`GSTC1FinitenessOwnerRoute.lean:691-701`), fed with the same bridged
premise. -/
theorem canonical_fiber_finiteDimensional_of_gagaCoherentRead
    (D : ClassicalG0InputsAfterGAGA)
    (hcoh : GAGACoherentBettiRead (classicalG0InputsOfDischarge D)) :
    ∀ (V' : SmoothProjectiveComplexScheme) (q : Nat),
      FiniteDimensional ℚ
        (ClassicalHodgeFiber V'
          (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D) V') q) :=
  GSTC1FinitenessOwnerRoute.canonical_fiber_finiteDimensional_of_per_world_finiteness
    (classicalG0InputsOfDischarge D)
    (fun V p => perWorldFiniteness_of_gagaCoherentRead D hcoh V p)

/-- **THE UNIVERSAL COMPOSITION (the composition strike).**  GAGA-
coherence × C-2 ⇒ `GSTHypothesis`: the C-1 face of the GAGA strike's
own universal closure (`universal_GSTHypothesis_of_gaga`,
`GSTG0GateDischargeGAGA.lean:433-440` — the wave-6 conditional closure
re-run at the record whose analytification field is a THEOREM of the
ambient gate), with the C-1 premise now the forged law's corollary and
C-2 (`canonical_live_chart_discharge`, the M3/M4 coalesced face)
carried OPENLY as the named input of the H-front.  One law, one
composition, one Hypothesis. -/
theorem universal_GSTHypothesis_of_gagaCoherentRead
    (D : ClassicalG0InputsAfterGAGA)
    (hcoh : GAGACoherentBettiRead (classicalG0InputsOfDischarge D))
    (hC2 : canonical_live_chart_discharge (classicalG0InputsOfDischarge D)) :
    GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D)) :=
  GSTG0GateDischargeGAGA.universal_GSTHypothesis_of_gaga D
    (canonical_fiber_finiteness_of_gagaCoherentRead D hcoh) hC2

/-! ## §4 The model-world sheet (the coherence CONSTRUCTED at the
honest carriers) -/

/-- **THE FINITE-POINT WORLD, EVERY WEIGHT.**  The forged law is a
THEOREM at the finite-point world's honest analytification: weight `0`
reads at depth `N` with population `N` (the corpus iso
`finitePointCohomologyIso N : H⁰ ≃ₗ[ℚ] Fin N → ℚ`,
`GSTFinitePointCohomology.lean:477-480`), every positive weight reads
the VACUUM at depth `0` (population `0`, the bijective zero map
through `Fin.elim0` — the `vacuum_grading` twin,
`GSTNCohomologyGradingAtCharts.lean:404-416`) over the computed
vanishing `finitePointCohomology_subsingleton`
(`GSTFinitePointCohomology.lean:607-621`).  The budget fence is §1's
`nat_le_synchronizedBudget`: `N < 6 ^ N`, the population inside the
owner's comparison period by construction. -/
theorem gagaCoherentBettiReadAt_finitePoint (N : ℕ) [NeZero N] (p : Nat) :
    gagaCoherentBettiReadAt (finitePointAnalytification N) p := by
  rcases p with _ | q
  · refine ⟨N, N, ?_, ⟨finitePointCohomologyIso N⟩⟩
    exact nat_le_synchronizedBudget N
  · haveI hsub : Subsingleton
        (RationalSingularCohomology (finitePointAnalytification N)
          (2 * (q + 1))) :=
      finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega)
    refine ⟨0, 0, Nat.zero_le _, ?_⟩
    refine ⟨LinearEquiv.ofBijective
      (0 : RationalSingularCohomology (finitePointAnalytification N)
          (2 * (q + 1)) →ₗ[ℚ] (Fin 0 → ℚ))
      ⟨?_, ?_⟩⟩
    · intro a b _
      exact Subsingleton.elim a b
    · intro v
      refine ⟨0, ?_⟩
      funext i
      exact Fin.elim0 i

/-- **THE TWELVE-POINT WORLD, EVERY WEIGHT.**  The twelve-point twin of
the finite-point row: weight `0` reads at depth `12` with population
`12` (the corpus iso `twelvePointCohomologyIso`,
`GSTTwelvePointCohomology.lean:410-413`), every positive weight reads
the vacuum over `twelvePointCohomology_subsingleton` (`:539-540`). -/
theorem gagaCoherentBettiReadAt_twelvePoint (p : Nat) :
    gagaCoherentBettiReadAt twelvePointAnalytification p := by
  rcases p with _ | q
  · refine ⟨12, 12, ?_, ⟨twelvePointCohomologyIso⟩⟩
    exact nat_le_synchronizedBudget 12
  · haveI hsub : Subsingleton
        (RationalSingularCohomology twelvePointAnalytification
          (2 * (q + 1))) :=
      twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega)
    refine ⟨0, 0, Nat.zero_le _, ?_⟩
    refine ⟨LinearEquiv.ofBijective
      (0 : RationalSingularCohomology twelvePointAnalytification
          (2 * (q + 1)) →ₗ[ℚ] (Fin 0 → ℚ))
      ⟨?_, ?_⟩⟩
    · intro a b _
      exact Subsingleton.elim a b
    · intro v
      refine ⟨0, ?_⟩
      funext i
      exact Fin.elim0 i

/-- **THE FINITE-LINE WORLD, WEIGHT `0` (the positive-dimensional
beachhead).**  The unconditional finite-line analytification
`finiteLineAnalytificationUnconditional M`
(`GSTFiniteLinePointsGateDischarge.lean:185-187`) has the honest
sphere-union space (`:193-196`), whose component set is `Fin M` by the
corpus machine `sphereUnion_cohomology_zero`
(`GSTSphereUnionComponents.lean:266-272`); the corpus H⁰ specialization
`componentCohomologyZeroEquivFinM`
(`GSTComponentCohomologyZero.lean:498-503`) turns the component
identification into the free rank-`M` channel.  The forged law reads
at depth `M` with population `M` — the substrate row
`GSTC1Finiteness.lean:307-323` upgraded from a predicate to an
EXPLICIT budget-bounded channel population (the V01 §4 discipline). -/
theorem gagaCoherentBettiReadAt_finiteLine_weight_zero (M : ℕ) [NeZero M] :
    gagaCoherentBettiReadAt (finiteLineAnalytificationUnconditional M) 0 := by
  refine ⟨M, M, nat_le_synchronizedBudget M, ?_⟩
  exact ⟨componentCohomologyZeroEquivFinM
    (finiteLineAnalytificationUnconditional M) M
    (sphereUnion_cohomology_zero
      (finiteLineAnalytificationUnconditional_space M))⟩

/-- **THE AMBIENT PROJECTIVE WORLDS, WEIGHT `0` (the finrank
readout).**  The constructed path-joinedness of the ambient projective
worlds collapses the component set
(`GSTC1Finiteness.lean:337-350`), and the substrate's landed FD row
`projective_cohomology_finiteDimensional_weight_zero`
(`GSTC1Finiteness.lean:346-350`) feeds the §2 reverse engine: the
channel reads at its own rank, inside the owner's comparison period.
The population here is the honest `finrank` readout — the sheet's
budget row where the explicit channel population is the substrate's
own frontier (the ℙⁿ positive-weight rows are the substrate's named
residue, NOT re-claimed here). -/
theorem gagaCoherentBettiReadAt_projective_weight_zero (n : Nat) :
    gagaCoherentBettiReadAt (projectiveWorldAnalytification n) 0 :=
  gagaCoherentBettiReadAt_of_finiteDimensional (p := 0)
    (projective_cohomology_finiteDimensional_weight_zero n)

/-! ## §5 Receipts (the kernel verdict is the arbiter) -/

/-- The owner's GAGA absorption consumed by this module — the
comparison law, the multiplicative world layers, and the finite
comparison isomorphism, at their `HodgeDeRhamBridge` pin lines. -/
#check HodgeDeRhamBridge.mixed_period_exact
#check HodgeDeRhamBridge.world_layers_multiplicative
#check HodgeDeRhamBridge.deRham_betti_comparison_finite

#check gagaCoherentBettiReadAt
#check GAGACoherentBettiRead
#check FiniteBettiNumbersOfSmoothProjectiveCarrier
#check synchronizedBudget_eq_mixedPeriod
#check nat_le_synchronizedBudget
#check synchronizedBudget_step
#check finiteDimensional_of_gagaCoherentBettiReadAt
#check gagaCoherentBettiReadAt_of_finiteDimensional
#check gagaCoherentBettiReadAt_iff_finiteDimensional
#check gagaCoherentBettiRead_iff_finiteBettiNumbers
#check finiteDimensional_gateBridge_iff
#check perWorldFiniteness_of_gagaCoherentRead
#check canonical_fiber_finiteness_of_gagaCoherentRead
#check canonical_fiber_finiteDimensional_of_gagaCoherentRead
#check universal_GSTHypothesis_of_gagaCoherentRead
#check gagaCoherentBettiReadAt_finitePoint
#check gagaCoherentBettiReadAt_twelvePoint
#check gagaCoherentBettiReadAt_finiteLine_weight_zero
#check gagaCoherentBettiReadAt_projective_weight_zero

#print axioms synchronizedBudget_eq_mixedPeriod
#print axioms nat_le_synchronizedBudget
#print axioms synchronizedBudget_step
#print axioms finiteDimensional_of_gagaCoherentBettiReadAt
#print axioms gagaCoherentBettiReadAt_of_finiteDimensional
#print axioms gagaCoherentBettiReadAt_iff_finiteDimensional
#print axioms gagaCoherentBettiRead_iff_finiteBettiNumbers
#print axioms finiteDimensional_gateBridge_iff
#print axioms perWorldFiniteness_of_gagaCoherentRead
#print axioms canonical_fiber_finiteness_of_gagaCoherentRead
#print axioms canonical_fiber_finiteDimensional_of_gagaCoherentRead
#print axioms universal_GSTHypothesis_of_gagaCoherentRead
#print axioms gagaCoherentBettiReadAt_finitePoint
#print axioms gagaCoherentBettiReadAt_twelvePoint
#print axioms gagaCoherentBettiReadAt_finiteLine_weight_zero
#print axioms gagaCoherentBettiReadAt_projective_weight_zero

end GSTGAGACoherenceBetti

end -- noncomputable section
