/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTBettiFinitenessGate
import GSTFinitePointCohomology
import GSTFinitePointAnalytification
import GSTTwelvePointCohomology
import GSTTwelvePointAnalytification
import GSTComponentCohomologyZero
import GSTSphereUnionComponents
import GSTFiniteLineChartBasis
import GSTFiniteLinePointsGateDischarge
import GSTProjectiveHodgeBigrading
import GSTProjectiveAnalyticConnectedness
import GSTQuadricHodgeData

/-!
# C-1 AT EVERY BOSS-CONSTRUCTED WORLD (G4-1 — the M2 finiteness sheet)

THE TASK (SWARM-G4, G4-1): F-1 → per-world `H^{2p}` finiteness — discharge
`canonical_fiber_finiteness` at EVERY world where the degree-`2p`
rational singular cohomology is boss-constructed: the cardinal model
family's finiteness rows plus the finite-point/finite-line Betti rows.

F-1 is the master reduction of `GSTBettiFinitenessGate`
(`fiber_finiteness_of_finite_cohomology`, `GSTBettiFinitenessGate.lean:120-135`):
finite-dimensional degree-`2p` cohomology ⇒ the C-1 gate disjunction at
that world and weight.  Its §5 residual
(`canonical_fiber_finiteness_of_per_world_finiteness`,
`GSTBettiFinitenessGate.lean:247-257`) reduces the FULL canonical gate to
one per-world premise:

```
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    FiniteDimensional ℚ
      (RationalSingularCohomology (inp.analytification V) (2 * p))
```

This module executes that premise at every world of the corpus where the
cohomology IS computed, and assembles the discharges into the canonical
rows of the gate.  THE ROWS:

* **§0 the world-slice predicate `CanonicalC1At`** — the per-world cut of
  `canonical_fiber_finiteness` (`GSTUniversalGenuineClosure.lean:237-241`),
  with the `Iff.rfl` receipt tying the slice family to the master gate;

* **§1 the two subsingleton bridges** — `finiteDimensional_of_subsingleton`
  (a subsingleton ℚ-module is finite-dimensional: pinned
  `FiniteDimensional.of_injective` through the zero map, whose injectivity
  IS the subsingleton law) and `finite_of_subsingleton` (a subsingleton
  type is finite: the `Fin 1`/`Fin 0` bijection route through pinned
  `Equiv.ofBijective` + `Finite.of_equiv`).  These convert the corpus's
  vanishing receipts into the F-1 premise;

* **§2 the fiber-level C-1 engine `fiber_c1_of_finite_fiber`** — the exact
  twin of the gate's §2 after the submodule step (finrank-zero ⇒ dead,
  else the `Fin (finrank)` basis), for the datum rows whose FIBERS are
  span-computed (the quadric sheet of §5);

* **§3 THE PER-WORLD `H^{2p}` FINITENESS ROWS** — F-1's premise at the
  boss-constructed worlds:
  - the finite-point world, EVERY weight (degree `0` via the corpus iso
    `finitePointCohomologyIso` against `Fin N → ℚ`,
    `GSTFinitePointCohomology.lean:477-480`; positive degrees dead via
    `finitePointCohomology_subsingleton`, `:607-608`);
  - the twelve-point world, EVERY weight (the twelve-point twins:
    `GSTTwelvePointCohomology.lean:410-413`, `:539-540`);
  - the finite-line world, weight `0` (the sphere-union component machine
    `sphereUnion_cohomology_zero`, `GSTSphereUnionComponents.lean:266-272`,
    composed with the corpus H⁰ machine `componentCohomologyZeroEquivFinM`,
    `GSTComponentCohomologyZero.lean:500-503`);
  - the ambient projective worlds, weight `0` (the CONSTRUCTED
    path-joinedness `ambientJoinPath`,
    `GSTProjectiveAnalyticConnectedness.lean:456-466`, through the
    subsingleton-bridges of §1: the component set is finite, hence H⁰ is
    finite-dimensional through the H⁰ machine);

* **§4 THE CANONICAL ROWS** — hypothesis C-1 discharged at the canonical
  family `canonicalGenuineFamilyOf inp` at every one of those worlds,
  under the analytification identification ALONE (the wave-24
  `hA`-alone canonical-row pattern of
  `GSTGraphLetterLiaisonModelWorlds.lean:913-933`):
  - finite-point: every `N`, every weight — dead legs at positive weights
    are datum-independent (cohomology-level vanishing kills ANY fiber),
    weight `0` rides the master reduction;
  - twelve-point: every weight (NEW — the twelve-point world had no C-1
    row);
  - finite-line: weight `0` under `hA` ALONE (NEW — the corpus row
    `canonical_finiteLine_chart_finiteness`,
    `GSTFiniteLineChartBasis.lean:818-833`, reads the compiled bases and
    needs the transported bigrading at weights `0`/`1`; the cohomology
    route needs only the G0-A field), plus the corpus row itself restated
    in the `CanonicalC1At` form;
  - projective: weight `0` at every ambient world under `hA` (NEW — the
    connectedness row `c0_ambient_connectedness_row`, :587-593, becomes
    the C-1 weight-`0` discharge through the gate's §3);

* **§5 THE QUADRIC DATUM SHEET** — the Betti face of the TAUTOLOGICAL
  stratum (the W3-G map, AUDIT-W3G §4): at the assembled quadric datum
  `quadricHodgeData`, every weight's C-1 disjunction is DERIVED from the
  front's own plug-in gates — the middle weight from the two-ruling span
  receipt (`quadricHodgeData_middleFiber`, `GSTQuadricHodgeData.lean:995-1013`,
  a two-class span: finite), every live weight from the hyperplane span
  receipt (`:1018-1035`, a singleton span), weight `0` from the monogenic
  H⁰ gate `hmono₀` (one generator ⇒ finite through the pinned
  `FiniteDimensional.of_surjective`), the dead weights from
  `quadricHodgeData_deadFiber` (`:1056-1076`).  The quadric world's
  connectedness content is NOT touched here (it stays with the scaffold
  tasks); every input consumed is one of the quadric front's own named
  gates;

* **§6 THE CARDINAL-MODEL SHEET** — the bundled receipt: under the G0-A
  identifications (and, at the line worlds, the transported bigrading),
  C-1 holds at every finite-point world, the twelve-point world, every
  finite-line world, and weight `0` of every ambient projective world.

## THE RESIDUAL (named, not hidden)

At arbitrary `V` the per-world finiteness premise is EXACTLY the named
classical input `FiniteBettiNumbersOfSmoothProjectiveCarrier` (GAGA +
finite cell decomposition, or coherence of the Hodge-to-de Rham spectral
sequence) — the gate's §5 statement, untouched here.  At the worlds NOT
covered by §3 the premise is not constructed: the finite-line world above
weight `0` (the corpus computes the FIBER bases, not the ambient
cohomology), the ambient projective worlds at positive weights (the
`AmbientProjectiveCohomologyData` gate, `GSTG0DebtPn.lean:164-172`), and
the quadric world's ambient cohomology (§5 works at the datum's fibers,
through the front's own gates).  No statement below reaches for any of
those.

Honesty ledger: every statement is proved unconditionally at its stated
scope.  Zero placeholder tokens, zero kernel-bridging tactics, zero new
axioms.  The GitHub CI lane owns the kernel check (repo law: no local
Lean, CI owns compilation).

DESIGNATED CI REPAIR POINTS (spelling seams only, no mathematical gap):

* P1 (§1 `finite_of_subsingleton`): the `Fin 1`-subsingleton haveI is the
  corpus-green idiom of `GSTFinitePointHodgeData.lean:126-127`; if `Fin.ext`
  fails to take the `omega` proof, spell the field access `a.isLt`/`b.isLt`.
* P2 (§4 dead legs): if `rw [canonicalGenuineFamilyOf_analytification, hA]`
  leaves the degree `2 * (q + 1)` unreduced, close with
  `exact ... (by omega)`-witnessed `hn` or `show` the `2 * (q+1)` form.
* P3 (§3 line row): if `componentCohomologyZeroEquivFinM`'s implicit `V`
  stalls, fall back to the two-step route `LinearEquiv.finiteDimensional
  (componentCohomologyZeroEquiv _).symm` after the `haveI : Finite
  (ZerothHomotopy ↥…)` from `Finite.of_equiv (Fin M) …`.
* P4 (§5 quadric rows): if `rw [quadricHodgeData_*Fiber …]` misses the
  coerced fiber, preface with `show FiniteDimensional ℚ ↥(Submodule.span …)`
  (the receipts are submodule equalities; `rw` fires under `↥`).
* P5 (§5 zero row): the hand-rolled scalar map's `map_smul'` — if the
  `show (r * s) • κ 0` defeq stalls, prelude `simp only [smul_eq_mul]`;
  if the `finiteDimensional_submodule` instance search does not see
  through the datum's analytification projection, first
  `haveI : FiniteDimensional ℚ
    (RationalSingularCohomology ((GSTQuadricHodgeData.quadricHodgeData m
    A κ α β Z Z_A Z_B hZne hZAB hswap).analytification) 0) := hfd`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTFinitePointWorldCarrier
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTEmptyChartLaw
open GSTComponentCohomologyZero
open GSTBettiFinitenessGate
open GSTFinitePointAnalytification
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTFiniteLinePointsGateDischarge
open GSTProjectiveHodgeBigrading
open GSTProjectiveAnalyticConnectedness

namespace GSTC1Finiteness

/-! ## §0 The world slice of the C-1 gate -/

/-- **THE C-1 GATE AT ONE WORLD.**  The per-world cut of the canonical
closure's hypothesis C-1 (`canonical_fiber_finiteness`,
`GSTUniversalGenuineClosure.lean:237-241`): at the world `V`, every weight
of the canonical genuine family's chart is either dead (subsingleton
fiber) or carries a finite rational basis indexed by `Fin (d + 1)`. -/
def CanonicalC1At (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) :
    Prop :=
  ∀ p : Nat,
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))

/-- **THE SLICE RECEIPT.**  The full canonical gate is the family of
world slices, definitionally — every per-world row of this module composes
into `canonical_fiber_finiteness inp` exactly at the worlds it names. -/
theorem canonical_fiber_finiteness_iff_canonicalC1At (inp : ClassicalG0Inputs) :
    canonical_fiber_finiteness inp ↔ ∀ V, CanonicalC1At inp V :=
  Iff.rfl

/-! ## §1 The two subsingleton bridges -/

/-- **A SUBSINGLETON ℚ-MODULE IS FINITE-DIMENSIONAL.**  The zero linear
map to `ℚ` is injective because the domain is a subsingleton, and the
pinned master lemma `FiniteDimensional.of_injective`
(`Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean:85-87` at the pinned
vintage) transports the codomain's finiteness down.  This is the engine
that converts every corpus vanishing receipt (subsingleton cohomology)
into the F-1 finiteness premise. -/
theorem finiteDimensional_of_subsingleton {M : Type*} [AddCommGroup M] [Module ℚ M]
    (hsub : Subsingleton M) : FiniteDimensional ℚ M :=
  FiniteDimensional.of_injective (0 : M →ₗ[ℚ] ℚ)
    (fun x y _ => @Subsingleton.elim M hsub x y)

/-- **A SUBSINGLETON TYPE IS FINITE.**  A nonempty subsingleton is in
bijection with `Fin 1`, an empty one with `Fin 0`; pinned
`Equiv.ofBijective` (`Mathlib/Logic/Equiv/Defs.lean:820`) builds the
equivalence and pinned `Finite.of_equiv`
(`Mathlib/Data/Finite/Defs.lean:110`) transports the index finiteness.
This fires at every path-connected world's component set. -/
theorem finite_of_subsingleton {α : Sort*} (hsub : Subsingleton α) : Finite α := by
  by_cases hn : Nonempty α
  · obtain ⟨a₀⟩ := hn
    haveI h1 : Subsingleton (Fin 1) :=
      ⟨fun a b => Fin.ext (by have := a.2; have := b.2; omega)⟩
    refine Finite.of_equiv (Fin 1)
      (Equiv.ofBijective (fun _ => (0 : Fin 1)) ⟨?_, ?_⟩).symm
    · intro a b _
      exact @Subsingleton.elim α hsub a b
    · intro b
      exact ⟨a₀, Subsingleton.elim (0 : Fin 1) b⟩
  · refine Finite.of_equiv (Fin 0)
      (Equiv.ofBijective (fun a => absurd ⟨a⟩ hn) ⟨?_, ?_⟩).symm
    · intro a
      exact absurd ⟨a⟩ hn
    · intro b
      exact absurd b.isLt (by omega)

/-! ## §2 The fiber-level C-1 engine -/

/-- **THE C-1 DISJUNCTION FROM A FINITE-DIMENSIONAL FIBER.**  The exact
twin of the gate's §2 master reduction
(`GSTBettiFinitenessGate.lean:120-135`) one step down: a finite fiber is
either rank-zero (subsingleton, `Module.finrank_zero_iff`) or carries the
`Fin (finrank)` basis (`Module.finBasisOfFinrankEq`) — the engine the
quadric sheet's span rows feed. -/
theorem fiber_c1_of_finite_fiber {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (hfin : FiniteDimensional ℚ (ClassicalHodgeFiber V H p)) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p)) := by
  haveI hamb := hfin
  by_cases h0 : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 0
  · exact Or.inl (Module.finrank_zero_iff.mp h0)
  · refine Or.inr ⟨Module.finrank ℚ (ClassicalHodgeFiber V H p) - 1, ?_⟩
    have hm : Module.finrank ℚ (ClassicalHodgeFiber V H p) =
        Module.finrank ℚ (ClassicalHodgeFiber V H p) - 1 + 1 := by omega
    exact ⟨Module.finBasisOfFinrankEq ℚ (ClassicalHodgeFiber V H p) hm⟩

/-! ## §3 The per-world `H^{2p}` finiteness rows (F-1's premise) -/

/-- **THE FINITE-POINT WORLD, EVERY WEIGHT.**  Degree `2p` of the honest
finite-point analytification is finite-dimensional for every `p`: the
corpus iso `finitePointCohomologyIso N` (`GSTFinitePointCohomology.lean:477-480`)
against `Fin N → ℚ` at `p = 0` (transported down by the pinned
`LinearEquiv.finiteDimensional`, `…/FiniteDimensional/Defs.lean:251-253`,
through `finiteDimensional_pi`), and the corpus vanishing
`finitePointCohomology_subsingleton` (`:607-608`) at every positive weight,
bridged by §1.  This is the F-1 premise at the whole finite-point family,
all `N ≥ 1`, all weights, unconditionally. -/
theorem finitePoint_cohomology_finiteDimensional (N : ℕ) [NeZero N] (p : Nat) :
    FiniteDimensional ℚ
      (RationalSingularCohomology (finitePointAnalytification N) (2 * p)) := by
  rcases p with _ | q
  · exact LinearEquiv.finiteDimensional (finitePointCohomologyIso N).symm
  · exact finiteDimensional_of_subsingleton
      (finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega))

/-- **THE TWELVE-POINT WORLD, EVERY WEIGHT.**  The twelve-point twin of
the finite-point row: the corpus iso `twelvePointCohomologyIso`
(`GSTTwelvePointCohomology.lean:410-413`) at `p = 0` and the corpus
vanishing `twelvePointCohomology_subsingleton` (`:539-540`) at every
positive weight.  The F-1 premise at the twelve-point world, all weights,
unconditionally. -/
theorem twelvePoint_cohomology_finiteDimensional (p : Nat) :
    FiniteDimensional ℚ
      (RationalSingularCohomology twelvePointAnalytification (2 * p)) := by
  rcases p with _ | q
  · exact LinearEquiv.finiteDimensional twelvePointCohomologyIso.symm
  · exact finiteDimensional_of_subsingleton
      (twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega))

/-- **THE FINITE-LINE WORLD, WEIGHT `0`.**  The unconditional
analytification `finiteLineAnalytificationUnconditional M`
(`GSTFiniteLinePointsGateDischarge.lean:185-187`) has the honest
sphere-union space (`:193-196`), whose component set is `Fin M` by the
corpus machine `sphereUnion_cohomology_zero`
(`GSTSphereUnionComponents.lean:266-272`); the corpus H⁰ specialization
`componentCohomologyZeroEquivFinM` (`GSTComponentCohomologyZero.lean:500-503`)
turns the component identification into the free rank-`M` function
space, and the pinned `LinearEquiv.finiteDimensional` transports the
finiteness down.  The F-1 premise at the finite-line world's weight-`0`
chart, every `M ≥ 1`, unconditionally. -/
theorem finiteLine_cohomology_finiteDimensional_weight_zero (M : ℕ) [NeZero M] :
    FiniteDimensional ℚ
      (RationalSingularCohomology (finiteLineAnalytificationUnconditional M) 0) :=
  LinearEquiv.finiteDimensional
    (componentCohomologyZeroEquivFinM (finiteLineAnalytificationUnconditional M) M
      (sphereUnion_cohomology_zero
        (finiteLineAnalytificationUnconditional_space M))).symm

/-- **THE AMBIENT PROJECTIVE WORLDS: THE COMPONENT SET IS FINITE.**  The
constructed path-joinedness `ambientJoinPath n`
(`GSTProjectiveAnalyticConnectedness.lean:456-466`) collapses the
zeroth homotopy by the corpus's own `subsingleton_zerothHomotopy_of_pathJoined`
(`:485-490`), and the §1 bridge converts the collapse into finiteness.
The connectedness face of the F-1 premise at every ambient world. -/
theorem projective_zerothHomotopy_finite (n : ℕ) :
    Finite (ZerothHomotopy ↥((projectiveWorldAnalytification n).space)) :=
  finite_of_subsingleton
    (subsingleton_zerothHomotopy_of_pathJoined (ambientJoinPath n))

/-- **THE AMBIENT PROJECTIVE WORLDS, WEIGHT `0`.**  With the component set
finite (the connectedness receipt above), the corpus H⁰ machine
`componentCohomologyZeroEquiv` (`GSTComponentCohomologyZero.lean:492-494`)
identifies `H⁰` with the component function space, finite-dimensional by
the pinned `finiteDimensional_pi`
(`…/FiniteDimensional/Defs.lean:96-97`).  The F-1 premise at weight `0`
of every ambient projective world — the finiteness content of the
connectedness row `c0_ambient_connectedness_row`
(`GSTProjectiveAnalyticConnectedness.lean:587-593`). -/
theorem projective_cohomology_finiteDimensional_weight_zero (n : ℕ) :
    FiniteDimensional ℚ
      (RationalSingularCohomology (projectiveWorldAnalytification n) 0) := by
  haveI hcomp := projective_zerothHomotopy_finite n
  exact LinearEquiv.finiteDimensional
    (componentCohomologyZeroEquiv (projectiveWorldAnalytification n)).symm

/-! ## §4 The canonical rows (hC1 discharged at every constructed world) -/

/-- **THE SINGLE-WORLD F-1 INSTANTIATION.**  If the record's
analytification at a world has finite-dimensional degree-`2p` cohomology
at every weight, the C-1 gate holds at that world — the gate's §5 master
reduction, cut to one world. -/
theorem canonicalC1_of_per_weight_finiteness (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (hfin : ∀ p : Nat, FiniteDimensional ℚ
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    CanonicalC1At inp V := by
  intro p
  refine fiber_finiteness_of_finite_cohomology
    (H := canonicalGenuineFamilyOf inp V) (p := p) ?_
  rw [canonicalGenuineFamilyOf_analytification]
  exact hfin p

/-- **THE DEAD LEG.**  Subsingleton degree-`2p` cohomology of the record's
analytification at a world kills the canonical fiber at that weight,
whatever the bigrading — the gate's §1 engine, cut through the canonical
field receipt. -/
theorem canonicalC1_dead_of_subsingleton (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) := by
  refine fiber_subsingleton_of_subsingleton_cohomology
    (H := canonicalGenuineFamilyOf inp V) (p := p) ?_
  rw [canonicalGenuineFamilyOf_analytification]
  exact hsub

/-- **THE FINITE-POINT CANONICAL ROW — `hA` ALONE, EVERY `N`, EVERY
WEIGHT.**  Under the G0-A identification (the record's analytification at
the finite-point world is the honest discrete one), hypothesis C-1 holds
at the canonical genuine family at every weight: positive weights are
dead at the COHOMOLOGY level (datum-independent — the corpus vanishing
kills any fiber), weight `0` rides the master reduction through §3's
finiteness row.  No bigrading identification, no class map.  The
canonical-form upgrade of the gate's §4 finite-point row (which was
stated at the corpus datum `finitePointHodgeData`). -/
theorem canonicalC1_at_finitePointWorld (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) =
      finitePointAnalytification N) :
    CanonicalC1At inp (finitePointWorld N) := by
  intro p
  rcases p with _ | q
  · refine fiber_finiteness_of_finite_cohomology
      (H := canonicalGenuineFamilyOf inp (finitePointWorld N)) (p := 0) ?_
    rw [canonicalGenuineFamilyOf_analytification, hA]
    exact finitePoint_cohomology_finiteDimensional N 0
  · refine Or.inl (canonicalC1_dead_of_subsingleton inp
      (finitePointWorld N) (q + 1) ?_)
    rw [hA]
    exact finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega)

/-- **THE TWELVE-POINT CANONICAL ROW — `hA` ALONE, EVERY WEIGHT.**  The
twelve-point twin of the finite-point canonical row, and its first C-1
statement of the campaign: under the G0-A identification, every weight
of the canonical chart at the twelve-point world is dead or finitely
based — the positive weights by the corpus's cohomology-level vanishing,
weight `0` by the master reduction through §3's finiteness row. -/
theorem canonicalC1_at_twelvePointWorld (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification) :
    CanonicalC1At inp twelvePointWorld := by
  intro p
  rcases p with _ | q
  · refine fiber_finiteness_of_finite_cohomology
      (H := canonicalGenuineFamilyOf inp twelvePointWorld) (p := 0) ?_
    rw [canonicalGenuineFamilyOf_analytification, hA]
    exact twelvePoint_cohomology_finiteDimensional 0
  · refine Or.inl (canonicalC1_dead_of_subsingleton inp
      twelvePointWorld (q + 1) ?_)
    rw [hA]
    exact twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega)

/-- **THE FINITE-LINE CANONICAL ROW AT WEIGHT `0` — `hA` ALONE.**  Under
the G0-A identification, the weight-`0` C-1 disjunction holds at the
canonical datum on the finite-line world through the sphere-union
component machine — NO bigrading identification (the master reduction
never reads the bigrading).  The corpus's full line row
(`canonical_finiteLine_chart_finiteness`) reads the compiled weight-`0`/
weight-`1` bases and needs the transported bigrading at the live weight;
this row is the pure G0-A receipt at weight `0`. -/
theorem canonicalC1_at_finiteLineWorld_weight_zero (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M) :
    Subsingleton (ClassicalHodgeFiber (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 0) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 0)) := by
  refine fiber_finiteness_of_finite_cohomology
    (H := canonicalGenuineFamilyOf inp (finiteLineWorld M)) (p := 0) ?_
  rw [canonicalGenuineFamilyOf_analytification, hA]
  exact finiteLine_cohomology_finiteDimensional_weight_zero M

/-- **THE FULL FINITE-LINE CANONICAL ROW (the corpus row restated).**  The
wave-23 restricted-C-1 row `canonical_finiteLine_chart_finiteness`
(`GSTFiniteLineChartBasis.lean:818-833`) IS the `CanonicalC1At` slice at
the finite-line world: every weight dead or finitely based, through the
compiled weight-`0`/`1` bases and the apex package's dead weights.  The
first positive-dimensional live-chart instances of the gate, restated in
the sheet's language. -/
theorem canonicalC1_at_finiteLineWorld (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M)
    (hbg : ∀ p : Nat, inp.hodgeBigrading (finiteLineWorld M) p =
      lineBigradingAlong M ω hA p) :
    CanonicalC1At inp (finiteLineWorld M) :=
  canonical_finiteLine_chart_finiteness M inp ω hω hA hbg

/-- **THE AMBIENT PROJECTIVE CANONICAL ROW AT WEIGHT `0` — `hA` ALONE.**
The constructed path-joinedness of every ambient projective world,
converted into the C-1 weight-`0` disjunction at the canonical datum
through the gate's §3 weight-`0` leg: the connectedness row
`c0_ambient_connectedness_row` becomes the first Betti receipt at the
ℙⁿ family. -/
theorem canonicalC1_at_projectiveWorld_weight_zero (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n) :
    Subsingleton (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0)) :=
  canonical_fiber_finiteness_at_weight_zero_of_finite_components inp
    (projectiveWorld n) (by rw [hA]; exact projective_zerothHomotopy_finite n)

/-! ## §5 The quadric datum sheet (the Betti face of the plug-in gates) -/

/-- **THE MIDDLE WEIGHT.**  The assembled quadric datum's middle-weight
fiber is the two-ruling span (`quadricHodgeData_middleFiber`,
`GSTQuadricHodgeData.lean:995-1013`) — a span of a `Fin 2` family, hence
finite-dimensional (pinned `FiniteDimensional.span_of_finite` +
`Set.finite_range`), hence dead or finitely based by §2. -/
theorem quadricDatum_c1_middle_weight (m : ℕ) [NeZero m]
    (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B) :
    Subsingleton (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
      (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) := by
  refine fiber_c1_of_finite_fiber ?_
  rw [GSTQuadricHodgeData.quadricHodgeData_middleFiber
    m A κ α β Z Z_A Z_B hZne hZAB hswap]
  exact FiniteDimensional.span_of_finite
    (Set.finite_range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))

/-- **THE LIVE WEIGHTS.**  At every live weight `0 < p ≤ 2m`, `p ≠ m`, the
fiber is the hyperplane singleton span (`quadricHodgeData_liveFiber`,
`GSTQuadricHodgeData.lean:1018-1035`) — one-dimensional's worth of span,
finite by the pinned `FiniteDimensional.span_of_finite` +
`Set.finite_singleton`. -/
theorem quadricDatum_c1_live_weight (m : ℕ) [NeZero m]
    (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    Subsingleton (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
      (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p)) := by
  refine fiber_c1_of_finite_fiber ?_
  rw [GSTQuadricHodgeData.quadricHodgeData_liveFiber
    m A κ α β Z Z_A Z_B hZne hZAB hswap p hp0 hple hpm]
  exact FiniteDimensional.span_of_finite (Set.finite_singleton (κ p))

/-- **THE WEIGHT-`0` ROW (the monogenic gate).**  Under the quadric
front's own weight-`0` plug-in gate — the monogenic `H⁰` of
`quadric_world_hodge_closure` (`GSTQuadricHodgeData.lean:1095-1100`: every
degree-`0` class is a rational multiple of `κ 0`, the connectedness
content) — the degree-`0` cohomology is generated by one class, hence
finite-dimensional (the scalar-surjection route through the pinned
`FiniteDimensional.of_surjective`), and every submodule of it — in
particular the forced-top weight-`0` fiber — is dead or finitely based.
The connectedness content itself is the scaffold tasks' front; here it
is consumed exactly as the front's own named gate. -/
theorem quadricDatum_c1_weight_zero (m : ℕ) [NeZero m]
    (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B) :
    Subsingleton (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
      (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) 0) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) 0)) := by
  have fmap : ℚ →ₗ[ℚ] RationalSingularCohomology A 0 :=
    { toFun := fun r => r • κ 0
      map_add' := by
        intro r s
        simp [add_smul]
      map_smul' := by
        intro r s
        show (r * s) • κ 0 = r • (s • κ 0)
        rw [smul_smul] }
  haveI hfd : FiniteDimensional ℚ (RationalSingularCohomology A 0) :=
    FiniteDimensional.of_surjective fmap (fun x => by
      obtain ⟨r, hr⟩ := hmono₀ x
      exact ⟨r, hr.symm⟩)
  exact fiber_c1_of_finite_fiber
    (FiniteDimensional.finiteDimensional_submodule
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) 0))

/-- **THE QUADRIC DATUM SHEET — EVERY WEIGHT, EVERY `m ≥ 1`.**  The Betti
face of the quadric front's TAUTOLOGICAL stratum, at the assembled datum
and at the full plug-in scope: weight `0` from the monogenic gate, the
middle weight from the two-ruling span receipt, the live weights from
the hyperplane span receipts, the dead weights from the stash receipt
`quadricHodgeData_deadFiber` (`GSTQuadricHodgeData.lean:1056-1076`).  Every
input is one of the front's own named gates; nothing new is assumed. -/
theorem quadricDatum_c1_allWeights (m : ℕ) [NeZero m]
    (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B) :
    ∀ p : Nat,
    Subsingleton (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
      (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p)) := by
  intro p
  by_cases hp0 : p = 0
  · subst hp0
    exact quadricDatum_c1_weight_zero m A κ hmono₀ α β Z hZne Z_A Z_B hZAB hswap
  · by_cases hp2m : 2 * m < p
    · exact Or.inl (GSTQuadricHodgeData.quadricHodgeData_deadFiber
        m A κ α β Z Z_A Z_B hZne hZAB hswap p hp2m)
    · by_cases hpm : p = m
      · subst hpm
        exact quadricDatum_c1_middle_weight m A κ α β Z hZne Z_A Z_B hZAB hswap
      · exact quadricDatum_c1_live_weight m A κ α β Z hZne Z_A Z_B hZAB hswap p
          (by omega) (by omega) hpm

/-! ## §6 The cardinal-model sheet (the bundled receipt) -/

/-- **THE CARDINAL-MODEL C-1 SHEET.**  Under the G0-A identifications of
the record at the cardinal model family — and, at the line worlds, the
transported bigrading identification of the wave-23 row — hypothesis C-1
holds at the canonical genuine family at:

* every finite-point world, every weight (§4);
* the twelve-point world, every weight (§4);
* every finite-line world, every weight (§4: the corpus row; its weight-`0`
  leg needs only `hA`);
* weight `0` of every ambient projective world (§4: the constructed
  connectedness converted by the gate's weight-`0` leg).

This is the M2 finiteness sheet at every world where the corpus computes
the cohomology.  The worlds beyond it are named in the module header;
none is claimed. -/
theorem canonicalC1_cardinal_model_sheet (inp : ClassicalG0Inputs)
    (hpt : ∀ N : ℕ, (hN : NeZero N) →
      inp.analytification (@finitePointWorld N hN) =
        @finitePointAnalytification N hN)
    (h12 : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hln : ∀ M : ℕ, (hM : NeZero M) →
      inp.analytification (@finiteLineWorld M hM) =
        @finiteLineAnalytificationUnconditional M hM)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hlnbg : ∀ M : ℕ, (hM : NeZero M) → ∀ p : Nat,
      inp.hodgeBigrading (@finiteLineWorld M hM) p =
        @lineBigradingAlong M hM ω (inp.analytification (@finiteLineWorld M hM))
          (hln M hM) p)
    (hpr : ∀ n : ℕ,
      inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n) :
    (∀ N : ℕ, (hN : NeZero N) → CanonicalC1At inp (@finitePointWorld N hN)) ∧
    (CanonicalC1At inp twelvePointWorld) ∧
    (∀ M : ℕ, (hM : NeZero M) → CanonicalC1At inp (@finiteLineWorld M hM)) ∧
    (∀ n : ℕ, Subsingleton (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (projectiveWorld n)
          (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0))) := by
  refine ⟨fun N hN => by
      haveI : NeZero N := hN
      exact canonicalC1_at_finitePointWorld N inp (hpt N hN),
    canonicalC1_at_twelvePointWorld inp h12,
    fun M hM => by
      haveI : NeZero M := hM
      exact canonicalC1_at_finiteLineWorld M inp ω hω (hln M hM) (hlnbg M hM),
    fun n => canonicalC1_at_projectiveWorld_weight_zero n inp (hpr n)⟩

/-! ## §7 Receipts (the kernel verdict is the arbiter) -/

#check CanonicalC1At
#check canonical_fiber_finiteness_iff_canonicalC1At
#check finiteDimensional_of_subsingleton
#check finite_of_subsingleton
#check fiber_c1_of_finite_fiber
#check finitePoint_cohomology_finiteDimensional
#check twelvePoint_cohomology_finiteDimensional
#check finiteLine_cohomology_finiteDimensional_weight_zero
#check projective_zerothHomotopy_finite
#check projective_cohomology_finiteDimensional_weight_zero
#check canonicalC1_of_per_weight_finiteness
#check canonicalC1_dead_of_subsingleton
#check canonicalC1_at_finitePointWorld
#check canonicalC1_at_twelvePointWorld
#check canonicalC1_at_finiteLineWorld_weight_zero
#check canonicalC1_at_finiteLineWorld
#check canonicalC1_at_projectiveWorld_weight_zero
#check quadricDatum_c1_middle_weight
#check quadricDatum_c1_live_weight
#check quadricDatum_c1_weight_zero
#check quadricDatum_c1_allWeights
#check canonicalC1_cardinal_model_sheet

#print axioms canonical_fiber_finiteness_iff_canonicalC1At
#print axioms finiteDimensional_of_subsingleton
#print axioms finite_of_subsingleton
#print axioms fiber_c1_of_finite_fiber
#print axioms finitePoint_cohomology_finiteDimensional
#print axioms twelvePoint_cohomology_finiteDimensional
#print axioms finiteLine_cohomology_finiteDimensional_weight_zero
#print axioms projective_zerothHomotopy_finite
#print axioms projective_cohomology_finiteDimensional_weight_zero
#print axioms canonicalC1_of_per_weight_finiteness
#print axioms canonicalC1_dead_of_subsingleton
#print axioms canonicalC1_at_finitePointWorld
#print axioms canonicalC1_at_twelvePointWorld
#print axioms canonicalC1_at_finiteLineWorld_weight_zero
#print axioms canonicalC1_at_finiteLineWorld
#print axioms canonicalC1_at_projectiveWorld_weight_zero
#print axioms quadricDatum_c1_middle_weight
#print axioms quadricDatum_c1_live_weight
#print axioms quadricDatum_c1_weight_zero
#print axioms quadricDatum_c1_allWeights
#print axioms canonicalC1_cardinal_model_sheet

end GSTC1Finiteness

end -- noncomputable section
