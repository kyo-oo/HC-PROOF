import Mathlib
import GSTG0BArbitraryWorld
import GSTG0GateDischargeGAGA
import GSTG0CArbitraryWorld
import GSTCanonicalGenuineFamily
import GSTCanonicalOrbitLaws
import GSTStratificationGate
import GSTHodgeSingleHypothesisOrbitCore
import GSTNativeCodimensionCyclePresentation
import GSTTwelvePointWorldCarrier
import GSTTwelvePointAnalytification
import GSTTwelvePointCohomology
import GSTTwelvePointHodgeData
import GSTTwelvePointLawLanding

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# G2-6 — G0-B AT THE TWELVE-POINT WORLD: THE FIELD, DETERMINED AT EVERY WEIGHT

Group-2 strike (SWARM-G2, task G2-6).  M1's G0-B row — the A-indexed genuine
Hodge-bigrading field `ClassicalG0InputsAfterGAGA.hodgeBigrading`
(`GSTG0GateDischargeGAGA.lean:366-369`) — CONSTRUCTED at the twelve-point world
(`twelvePointWorld`, `GSTTwelvePointWorldCarrier.lean:663-665`) from the owner's
own honest datum (`twelvePointHodgeData`, `GSTTwelvePointHodgeData.lean:390-402`).

## The verdict, weight by weight

| Weight | G0-B at arbitrary `V` | G0-B at `twelvePointWorld` (this module) |
|---|---|---|
| `p = 0` | classical residue (HB-FIL + HB-CONJ, the W3-A ledger) | **DETERMINED, zero input** — any two weight-`0` bigradings of the honest carrier are EQUAL (`bigrading_weightZero_unique`, `GSTG0BArbitraryWorld.lean:238-253`); the honest arm is `zeroBigrading`, a live rank-12 fiber |
| `p ≥ 1` | classical residue | **DETERMINED, zero input** — the carrier vanishes (`twelvePointCohomology_subsingleton`, `GSTTwelvePointCohomology.lean:539-540`) and on a subsingleton carrier any two bigradings coincide (`bigrading_eq_of_subsingleton`, `GSTG0BArbitraryWorld.lean:259-283`) |

## The findings

1. **THE FIELD HAS NO FREEDOM AT THIS WORLD.**  `twelvePoint_bigrading_eq`: ANY
   two bigradings of the honest twelve-point carrier at the same weight are
   equal.  Every inhabitant of the field type at
   `V := twelvePointWorld`, `A := twelvePointAnalytification` is therefore the
   honest datum's family: the after-GAGA record consensus
   (`twelvePoint_afterGAGA_field_eq`, with the live-`⊤`/dead-`⊥` fiber receipts).
   The pure type-discharge term (`pureAfterGAGABField`,
   `GSTG0BArbitraryWorld.lean:138-141`) is NOT a degenerate reading at this
   world — it IS the honest datum (`twelvePoint_pureField_eq`): W3-A's kill
   certificate (`chartHodgeStatement_pure_kill`,
   `GSTG0BArbitraryWorld.lean:190-198`) CANNOT fire here, and
   `twelvePoint_zeroCycleClass_surjective` is the reason: the owner's twelve
   point atoms generate `H⁰` through the honest degree map
   (`zeroCycleClass_point`, `GSTTwelvePointHodgeData.lean:243-247`), so no
   non-algebraic even class exists (`twelvePoint_pureReading_notKilled`), and
   the chart Hodge statement HOLDS at every weight
   (`twelvePoint_chartHodgeStatement`).

2. **THE RECORD-LEVEL `hbig` GATE IS A THEOREM HERE.**  The packaging seam's
   twelve-point identification row
   (`canonical_twelvePoint_orbitLaw_at_honestAnalytification`,
   `GSTCanonicalOrbitLaws.lean:254-266`) consumes `hbig`; this module CONSTRUCTS
   it from `hA` alone (`twelvePoint_hbig`): the twelve-point world carries NO
   live positive weight, so the finite-line world's FL-PURITY/FL-H2 gates
   (`GSTG0IdentificationSeam.lean:344-378`) have NO analogue here — weight `0`
   rides the rigidity, every positive weight rides the vanishing.  The G0-C
   face `hcl` is reduced to exactly TWELVE per-point degree pins
   (`twelvePoint_hcl_of_pointPins` — the world is disconnected, twelve
   components, so the connected-augmentation pin of
   `ArbitraryFundamentalClassData` does not apply; each pin is the honest
   degree equation of one point cycle), and the payoff row
   `canonical_twelvePoint_orbitLaw_of_g0B` fires the canonical row: `hA` plus
   the twelve pins give the canonical genuine family's single-fold orbit law
   at the twelve-point world.

3. **THE G2-2 GATE ENGINE IS WELDED TO THE HONEST DATUM HERE.**  Any filtration
   gate at the honest carrier — whatever `HodgeFiltrationGate` G2-2 manufactures
   from `twelvePointHodgeData` — derives through `hodgeBigradingOfGate`
   (`GSTG0BArbitraryWorld.lean:519-523`) a bigrading EQUAL to the honest family
   (`twelvePoint_gateDerived_eq`): the consensus swallows the gate at this
   world.

## The named-open ledger (the surviving residues, each with its route)

| Residue | Grade | Route |
|---|---|---|
| The A-indexed field at an analytification `A` NOT identified with `twelvePointAnalytification`, at `p ≥ 1` | classical residue, REAL (not formal) | `AnalytificationData` pins no topology; a twelve-point finite Alexandrov space can carry the weak homotopy type of `S²` (McCord), so `H^{2p}` can be live at an honest `A` and the bigrading there is true Hodge theory — the same class as G0-B at arbitrary `V`.  The weight-`0` face is FREE at every `A` (the universal weight-`0` rigidity). |
| The `hcl` pins (twelve per-point degree equations) | classical residue per point, honest shape | `hpins` consumed by `twelvePoint_hcl_of_pointPins`; the honest side of each pin is `zeroCycleClass_point`'s indicator vector; the record side is the G0-C row at this world (G2-3's assembly instantiates it by construction with `zeroCycleClass`). |
| G0-D spine at the twelve-point datum | G2-8's lane | the kernel-stability manufacture at the honest datums; the B- and C-fields here are the constructed inputs. |

## Mathlib pin survey (research/pin/mathlib-51e6992)

The pin cache carries 49 reference files, all algebraic geometry / commutative
algebra — every generic lemma consumed here is pinned instead to its
kernel-green corpus usage: `map_sum` rewrite chains
(`GSTDiagonalSeedUnit.lean:165`), `map_smul` rewrite chains
(`GSTQuadricHodgeData.lean:664`), `Finset.sum_congr`
(`GSTTwelvePointCohomology.lean:352`), `LinearMap.ext`
(`GSTTwelvePointCohomology.lean:344`), `Subtype.ext`
(`GSTTwelvePointAnalytification.lean:444`, `GSTQuadricHodgeData.lean:273`),
`congrArg Subtype.val` (`GSTOwnerNumericalStage2G.lean:39`), `bot_le`
(`GSTPositiveDimensionalLiveCoreKit.lean:330`), the single-vector decomposition
simp set (`GSTTwelvePointCohomology.lean:346-348`), the `symm_apply_apply`
iso-injectivity chain (`GSTTwelvePointCohomology.lean:552-553`).

## Designated CI repair points

* **P1** — `twelvePoint_zeroCycleClass_surjective`'s calc: if a `rw [map_sum]`
  mis-fires on the coerced maps, respell that step term-mode with
  `map_sum zeroCycleClass _ Finset.univ` (the corpus-green form,
  `GSTTwelvePointCohomology.lean:356-358`).
* **P2** — the `.mp` application in `twelvePoint_chartHodgeStatement_zero`: if
  the defeq bridge (`twelvePointHodgeData.cycleClass 0 ≡ zeroCycleClass`,
  `twelvePointHodgeData_analytification_eq`) stalls, respell the surjectivity
  statement at the datum's own field spelling
  (`RationalSingularCohomology twelvePointHodgeData.analytification 0`,
  `twelvePointHodgeData.cycleClass 0`).
* **P3** — the pin-transport chain in `twelvePoint_hcl_of_pointPins`: if
  `congrArg Subtype.val hi` mismatches, replace with `rw [hi]` + `rfl`
  (the `zeroCycleClass_point` `hd` pattern,
  `GSTTwelvePointHodgeData.lean:316-318`).
* **P4** — `rw [← hxt]` in the same proof: if the rewrite overshoots, replace
  with `exact hxt ▸ hpins i`.
* **P5** — the positive-weight `ext` in `twelvePoint_hcl_of_pointPins`: if `ext`
  mis-selects, respell with `refine LinearMap.ext (fun Z => ?_)`
  (`GSTTwelvePointCohomology.lean:344`).

CI-only law: NO Lean toolchain exists in this sandbox; the kernel verdict is
the arbiter (verdict run in flight on `f10a30f`).  ZERO placeholder tokens,
ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTStratificationGate
open GSTG0GateDischargeGAGA
open GSTG0BArbitraryWorld
open GSTG0CArbitraryWorld
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTHodgeSingleHypothesisConditional
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding

namespace GSTG0BTwelvePoint

/-! ## §1 The field term — the honest datum's family at the honest carrier -/

/-- **THE G0-B FIELD AT THE TWELVE-POINT WORLD.**  The A-indexed field's value at
`V := twelvePointWorld`, `A := twelvePointAnalytification`, from the honest
datum's own two constructed gradings: the honest `(0,0)`-bigrading at weight
zero (`zeroBigrading`, a live rank-12 fiber) and the vanishing-carrier grading
at every positive weight (`deadBigrading`).  This is a term of the EXACT field
type (`ClassicalG0InputsAfterGAGA.hodgeBigrading`,
`GSTG0GateDischargeGAGA.lean:366-369`) at this world. -/
noncomputable def twelvePointG0BField (p : Nat) :
    HodgeBigrading (RationalSingularCohomology twelvePointAnalytification (2 * p)) (2 * p) :=
  match p with
  | 0 => zeroBigrading
  | q + 1 => deadBigrading (q + 1) (by omega)

/-- **FIELD RECEIPT: the weight-`0` face is the honest `(0,0)`-bigrading.** -/
theorem twelvePointG0BField_zero :
    twelvePointG0BField 0 = zeroBigrading := rfl

/-- **FIELD RECEIPT: every positive-weight face is the honest dead grading.** -/
theorem twelvePointG0BField_pos (p : Nat) (hp : 0 < p) :
    twelvePointG0BField p = deadBigrading p hp := by
  rcases p with _ | q
  · exact absurd hp (by omega)
  · rfl

/-- **BRIDGE RECEIPT: the field term IS the honest datum's own family** — both
reduce to the same two arms (the datum's `hodgeBigrading` field,
`GSTTwelvePointHodgeData.lean:393-397`; proof-irrelevance eats the two
`omega`-certificates of `0 < p`). -/
theorem twelvePointG0BField_eq_data (p : Nat) :
    twelvePointG0BField p = twelvePointHodgeData.hodgeBigrading p := by
  rcases p with _ | q
  · rfl
  · rfl

/-- **THE WEIGHT-ZERO FIBER IS LIVE** — the whole `H⁰`, a rank-12 rational
carrier (the honest datum's own receipt `zeroFiber_eq_top`,
`GSTTwelvePointHodgeData.lean:356-363`). -/
theorem twelvePointG0BField_fiber_zero :
    rationalHodgeSubspace (twelvePointG0BField 0) = ⊤ := by
  rw [twelvePointG0BField_zero]
  exact zeroFiber_eq_top

/-- **EVERY POSITIVE-WEIGHT FIBER IS DEAD** — on the vanishing carrier the fiber
collapses to `⊥` (the subsingleton lattice collapse: any two submodules of a
vanishing module coincide, `GSTTwelvePointHodgeData.lean:61-73`). -/
theorem twelvePointG0BField_fiber_pos (p : Nat) (hp : 0 < p) :
    rationalHodgeSubspace (twelvePointG0BField p) = ⊥ := by
  haveI hsub : Subsingleton
      (RationalSingularCohomology twelvePointAnalytification (2 * p)) :=
    twelvePointCohomology_subsingleton (2 * p) (by omega)
  rw [twelvePointG0BField_pos p hp]
  exact subsingleton_submodules_eq _ _

/-! ## §2 The determination — any two bigradings of this carrier agree -/

/-- **THE G0-B DETERMINATION AT THE TWELVE-POINT WORLD.**  ANY two bigradings
of the honest twelve-point carrier at the SAME weight are EQUAL: weight `0` by
the universal weight-`0` rigidity, every positive weight by the vanishing of
the carrier.  The field's value at this world is therefore not a choice and not
a debt — the field type has exactly one reading here. -/
theorem twelvePoint_bigrading_eq (p : Nat)
    (b₁ b₂ : HodgeBigrading
      (RationalSingularCohomology twelvePointAnalytification (2 * p)) (2 * p)) :
    b₁ = b₂ := by
  rcases p with _ | q
  · exact bigrading_weightZero_unique b₁ b₂
  · haveI hsub : Subsingleton
        (RationalSingularCohomology twelvePointAnalytification (2 * (q + 1))) :=
      twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega)
    exact bigrading_eq_of_subsingleton b₁ b₂

/-- **THE AFTER-GAGA RECORD CONSENSUS.**  EVERY after-GAGA record's G0-B field
at the twelve-point world is the honest datum's family — no gate, no choice,
at every weight. -/
theorem twelvePoint_afterGAGA_field_eq (D : ClassicalG0InputsAfterGAGA) (p : Nat) :
    D.hodgeBigrading twelvePointWorld twelvePointAnalytification p =
      twelvePointG0BField p :=
  twelvePoint_bigrading_eq p _ _

/-- **THE WEIGHT-ZERO FIBER OF EVERY RECORD IS THE LIVE `H⁰`.** -/
theorem twelvePoint_afterGAGA_fiber_zero (D : ClassicalG0InputsAfterGAGA) :
    rationalHodgeSubspace
      (D.hodgeBigrading twelvePointWorld twelvePointAnalytification 0) = ⊤ := by
  rw [twelvePoint_afterGAGA_field_eq D 0]
  exact twelvePointG0BField_fiber_zero

/-- **EVERY POSITIVE-WEIGHT FIBER OF EVERY RECORD IS DEAD.** -/
theorem twelvePoint_afterGAGA_fiber_pos (D : ClassicalG0InputsAfterGAGA)
    (p : Nat) (hp : 0 < p) :
    rationalHodgeSubspace
      (D.hodgeBigrading twelvePointWorld twelvePointAnalytification p) = ⊥ := by
  rw [twelvePoint_afterGAGA_field_eq D p]
  exact twelvePointG0BField_fiber_pos p hp

/-- **THE PURE TYPE-DISCHARGE IS THE HONEST READING AT THIS WORLD.**  W3-A's
degenerate pure term (`pureAfterGAGABField`, every class declared of type
`(p,p)`) EQUALS the honest datum's family at the twelve-point world: there is
no non-algebraic even class here to separate them (§3 proves why). -/
theorem twelvePoint_pureField_eq (p : Nat) :
    pureAfterGAGABField twelvePointWorld twelvePointAnalytification p =
      twelvePointG0BField p :=
  twelvePoint_bigrading_eq p _ _

/-- **THE G2-2 GATE WELD.**  Whatever filtration gate is installed at the honest
carrier, the engine's derived bigrading (`hodgeBigradingOfGate`,
`GSTG0BArbitraryWorld.lean:519-523`) EQUALS the honest datum's family — the
§2 determination swallows the gate at this world. -/
theorem twelvePoint_gateDerived_eq (p : Nat)
    (G : HodgeFiltrationGate
      (RationalSingularCohomology twelvePointAnalytification (2 * p)) (2 * p)) :
    hodgeBigradingOfGate G = twelvePointG0BField p :=
  twelvePoint_bigrading_eq p _ _

/-! ## §3 The no-non-algebraic-class certificate — the kill cannot fire -/

/-- **THE SINGLE-VECTOR DECOMPOSITION** — every rational coordinate vector is
its weighted sum of the twelve indicator vectors (the
`fin12DualEquiv.left_inv` decomposition, `GSTTwelvePointCohomology.lean:344-348`,
stated as a lemma for reuse). -/
theorem twelvePoint_single_span (c : Fin 12 → ℚ) :
    c = ∑ i, c i • (Pi.single i (1 : ℚ) : Fin 12 → ℚ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **THE HONEST DEGREE MAP IS SURJECTIVE.**  Every class of `H⁰` is the class
of a genuine zero-cycle: the owner's twelve point atoms
(`twelvePointEquiv`/`twelvePointPt`) generate `H⁰` through the honest degree map
— the class of the `i`-th point cycle is the `i`-th indicator vector
(`zeroCycleClass_point`).  THIS is the reason the pure reading carries no lie
at the twelve-point world: there is no non-algebraic even class for
`chartHodgeStatement_pure_kill` to eat. -/
theorem twelvePoint_zeroCycleClass_surjective :
    ∀ x : RationalSingularCohomology twelvePointAnalytification 0,
      ∃ Z : codimensionCycles twelvePointWorld.X 0,
        zeroCycleClass Z = x := by
  intro x
  -- WAVE 28 (run-323 :295/:298/:302/:305/:309/:320 — name-level): this
  -- file opens BOTH `GSTTwelvePointHodgeData` (`def twelvePointPt`, :227)
  -- and `GSTTwelvePointLawLanding` (`abbrev twelvePointPt`, :117), so the
  -- bare name was ambiguous at every witness/calc site.  Pinned to the
  -- HodgeData `def` spelling: `zeroCycleClass_point` (HodgeData.lean:243-247)
  -- is stated there, so the calc's `rw [zeroCycleClass_point]` meets the
  -- goal SYNTACTICALLY (the abbrev twin would be kabstract-dead at
  -- instances transparency), and the record-side consumers resolve the
  -- same one (`GSTRecordAtModelWorldsAssembly.lean:826-833` — only the
  -- HodgeData namespace is opened there).
  refine ⟨∑ i, (twelvePointCohomologyIso x i) •
      codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i), ?_⟩
  have key : twelvePointCohomologyIso
      (zeroCycleClass (∑ i, (twelvePointCohomologyIso x i) •
        codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i))) =
      twelvePointCohomologyIso x := by
    calc twelvePointCohomologyIso
          (zeroCycleClass (∑ i, (twelvePointCohomologyIso x i) •
            codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i)))
        = ∑ i, twelvePointCohomologyIso
            (zeroCycleClass ((twelvePointCohomologyIso x i) •
              codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i))) := by
            rw [map_sum, map_sum]
      _ = ∑ i, (twelvePointCohomologyIso x i) • twelvePointCohomologyIso
            (zeroCycleClass
              (codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, map_smul]
      _ = ∑ i, (twelvePointCohomologyIso x i) •
            (Pi.single i (1 : ℚ) : Fin 12 → ℚ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [zeroCycleClass_point]
      _ = twelvePointCohomologyIso x := by
            rw [← twelvePoint_single_span (twelvePointCohomologyIso x)]
  exact (twelvePointCohomologyIso.symm_apply_apply
      (zeroCycleClass (∑ i, (twelvePointCohomologyIso x i) •
        codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i)))).symm.trans
    ((congrArg twelvePointCohomologyIso.symm key).trans
      (twelvePointCohomologyIso.symm_apply_apply x))

/-- **THE KILL PREMISE IS DEAD AT WEIGHT ZERO.**  W3-A's kill certificate
consumes a non-algebraic even class (`hx : ∀ Z, cl Z ≠ x`); at the twelve-point
world every `x` of `H⁰` IS hit — the certificate has no witness here. -/
theorem twelvePoint_pureReading_notKilled :
    ∀ x : RationalSingularCohomology twelvePointAnalytification 0,
      ¬ (∀ Z : codimensionCycles twelvePointWorld.X 0, zeroCycleClass Z ≠ x) := by
  intro x hcontra
  obtain ⟨Z, hZ⟩ := twelvePoint_zeroCycleClass_surjective x
  exact hcontra Z hZ

/-- **THE CHART HODGE STATEMENT AT THE LIVE WEIGHT.**  At weight zero the fiber
is `⊤` and the degree map surjects: under the inflation certificate
(`chartHodgeStatement_of_fiberTop_iff`,
`GSTG0BArbitraryWorld.lean:165-183`) the chart statement is full surjectivity —
and it HOLDS. -/
theorem twelvePoint_chartHodgeStatement_zero :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData 0 := by
  have htop : rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0) = ⊤ := by
    rw [twelvePointHodgeData_bigrading_zero]
    exact zeroFiber_eq_top
  -- WAVE 28 (run-323 :344 — rw-orientation flip): the inflation certificate
  -- `chartHodgeStatement_of_fiberTop_iff` (GSTG0BArbitraryWorld.lean:165-170)
  -- is `ChartHodgeStatement V H p ↔ ∀ x, ∃ Z, H.cycleClass p Z = x`, so the
  -- GOAL is the `.mpr` face; `.mp` mapped the wrong way and the whole refine
  -- reported the ∀-surjectivity type against the goal.  The `exact` tail
  -- needs no P2 respell: the datum's `cycleClass 0`/`analytification`
  -- projections reduce to `zeroCycleClass`/`twelvePointAnalytification` at
  -- default transparency (the two `rfl` receipts
  -- `twelvePointHodgeData_cycleClass_zero` / `..._analytification_eq`,
  -- HodgeData.lean:418-422).
  refine (chartHodgeStatement_of_fiberTop_iff htop).mpr ?_
  intro x
  exact twelvePoint_zeroCycleClass_surjective x

/-- **THE CHART HODGE STATEMENT AT THE DEAD WEIGHTS.**  The positive-weight
fibers are `⊥` (the subsingleton lattice collapse), and `⊥` lies inside any
range. -/
theorem twelvePoint_chartHodgeStatement_pos (p : Nat) (hp : 0 < p) :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData p := by
  -- WAVE 28 (run-323 :360 — instance-spelling seam): the old `hfiber` spelled
  -- `deadBigrading p hp` at the `twelvePointAnalytification` instances while
  -- the first rw deposits the datum-projection instances
  -- (`twelvePointHodgeData.analytification`) — the follow-up `rw [hfiber]`
  -- pattern was kabstract-dead at instances transparency (the run-323 full
  -- error shows both instance spellings).  ROUTE (the green LawLanding twin
  -- `twelvePointSeed_hodge` :142-145 — the hoist idiom): both facts hoisted
  -- at the goal's own spellings — the Subsingleton receipt through the `rfl`
  -- bridge `twelvePointHodgeData_analytification_eq` (HodgeData.lean:421-422,
  -- the `rw [hA]` idiom of `twelvePoint_hbig_pos` :396), the fiber collapse
  -- at the projection spelling — every subsequent rewrite SYNTACTIC, the
  -- final `bot_le` unchanged.
  haveI hsub : Subsingleton
      (RationalSingularCohomology twelvePointHodgeData.analytification (2 * p)) := by
    rw [twelvePointHodgeData_analytification_eq]
    exact twelvePointCohomology_subsingleton (2 * p) (by omega)
  show rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading p) ≤
    LinearMap.range (twelvePointHodgeData.cycleClass p)
  have hfiber : rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading p) = ⊥ := by
    rw [twelvePointHodgeData_bigrading_pos p hp]
    exact subsingleton_submodules_eq _ _
  rw [hfiber]
  exact bot_le

/-- **THE CHART HODGE STATEMENT AT EVERY WEIGHT** — the twelve-point world's
G0-B field is not merely determined: the Hodge statement it feeds HOLDS at
this world, by point-cycle generation at weight zero and vanishing above. -/
theorem twelvePoint_chartHodgeStatement (p : Nat) :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData p := by
  rcases p with _ | q
  · exact twelvePoint_chartHodgeStatement_zero
  · exact twelvePoint_chartHodgeStatement_pos (q + 1) (by omega)

/-! ## §4 The record-level identification — `hbig` is a theorem here -/

/-- **THE WEIGHT-ZERO IDENTIFICATION, FREE.**  The `p = 0` face of the packaging
seam's `hbig` at the twelve-point world, for every input record, from the
analytification identification `hA` alone — the weight-`0` rigidity (the
`finiteLine_hbig_zero` twin, `GSTG0IdentificationSeam.lean:314-324`). -/
theorem twelvePoint_hbig_zero (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification) :
    inp.hodgeBigrading twelvePointWorld 0 =
      hodgeBigradingAlong twelvePointHodgeData
        (hA.trans twelvePointHodgeData_analytification_eq.symm) 0 :=
  bigrading_weightZero_unique _ _

/-- **THE POSITIVE-WEIGHT IDENTIFICATION, FREE.**  At every positive weight the
record's carrier vanishes (transported along `hA`), and on a vanishing carrier
any two bigradings coincide. -/
theorem twelvePoint_hbig_pos (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (p : Nat) (hp : 0 < p) :
    inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong twelvePointHodgeData
        (hA.trans twelvePointHodgeData_analytification_eq.symm) p := by
  haveI hvan : Subsingleton
      (RationalSingularCohomology (inp.analytification twelvePointWorld) (2 * p)) := by
    rw [hA]
    exact twelvePointCohomology_subsingleton (2 * p) (by omega)
  exact bigrading_eq_of_subsingleton _ _

/-- **THE TWELVE-POINT `hbig`, CONSTRUCTED.**  The full bigrading-field
identification of the packaging seam at the twelve-point world — every weight
at once — from `hA` and NOTHING else: weight `0` rides the rigidity, every
positive weight rides the vanishing.  No FL-PURITY, no FL-H2: the twelve-point
world has no live positive weight. -/
theorem twelvePoint_hbig (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification) :
    ∀ p : Nat, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong twelvePointHodgeData
        (hA.trans twelvePointHodgeData_analytification_eq.symm) p := by
  intro p
  rcases p with _ | q
  · exact twelvePoint_hbig_zero inp hA
  · exact twelvePoint_hbig_pos inp hA (q + 1) (by omega)

/-- **THE G0-C FACE AT THIS WORLD — THE TWELVE DEGREE PINS.**  The `hcl`
identification is a theorem of exactly twelve per-point degree equations: at
weight `0` a class map is determined by its values on the point cycles
(`cycleClass_eq_of_pointCycle_agree`,
`GSTG0CArbitraryWorld.lean:346-351`), every codimension-`0` point is one of the
owner's twelve atoms (`twelvePointEquiv`), and at every positive weight both
maps land in the vanishing carrier.  The world's twelve components are the
reason the pins are per-point: the connected-augmentation pin of
`ArbitraryFundamentalClassData` does not apply at a disconnected world. -/
theorem twelvePoint_hcl_of_pointPins (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hpins : ∀ i : Fin 12,
      inp.cycleClass twelvePointWorld 0
          (codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i)) =
        cycleClassAlong twelvePointHodgeData
          (hA.trans twelvePointHodgeData_analytification_eq.symm) 0
          (codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i))) :
    ∀ p : Nat, inp.cycleClass twelvePointWorld p =
      cycleClassAlong twelvePointHodgeData
        (hA.trans twelvePointHodgeData_analytification_eq.symm) p := by
  intro p
  rcases p with _ | q
  · apply cycleClass_eq_of_pointCycle_agree twelvePointWorld 0
    intro x
    obtain ⟨i, hi⟩ := twelvePointEquiv.surjective ⟨x.1, x.2⟩
    have h1 : (twelvePointEquiv i).1 = x.1 := congrArg Subtype.val hi
    -- WAVE 28 (run-323 :441 — name-level): the same HodgeData-pinned
    -- spelling as the `hpins` binder — the transport `rw [← hxt]` deposits
    -- it, and `exact hpins i` matches syntactically.
    have hxt : GSTTwelvePointHodgeData.twelvePointPt i = x := Subtype.ext h1
    rw [← hxt]
    exact hpins i
  · haveI hvan : Subsingleton
        (RationalSingularCohomology
          (inp.analytification twelvePointWorld) (2 * (q + 1))) := by
      rw [hA]
      exact twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega)
    refine LinearMap.ext (fun Z => ?_)
    exact Subsingleton.elim _ _

/-- **THE PAYOFF ROW: THE CANONICAL ORBIT LAW AT THE TWELVE-POINT WORLD FROM
`hA` AND THE TWELVE DEGREE PINS.**  The packaging seam's honest-analytification
row (`canonical_twelvePoint_orbitLaw_at_honestAnalytification`,
`GSTCanonicalOrbitLaws.lean:254-266`) fired at the CONSTRUCTED `hbig` of §4,
the CONSTRUCTED `hcl` from the pins, the honest datum's own law
(`twelvePoint_law`, `GSTTwelvePointLawLanding.lean:396-405`), and the datum's
own `rfl`-analytification receipt
(`twelvePointHodgeData_analytification_eq`,
`GSTTwelvePointHodgeData.lean:421-422`).  Surviving classical input: the twelve
pins — each a per-point degree equation, none mentioning algebraicity of
anything. -/
theorem canonical_twelvePoint_orbitLaw_of_g0B (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hpins : ∀ i : Fin 12,
      inp.cycleClass twelvePointWorld 0
          (codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i)) =
        cycleClassAlong twelvePointHodgeData
          (hA.trans twelvePointHodgeData_analytification_eq.symm) 0
          (codimensionPointCycle twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i))) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  canonical_twelvePoint_orbitLaw_at_honestAnalytification inp twelvePointHodgeData
    twelvePoint_law twelvePointHodgeData_analytification_eq hA
    (twelvePoint_hbig inp hA) (twelvePoint_hcl_of_pointPins inp hA hpins)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check twelvePointG0BField
#check twelvePointG0BField_zero
#check twelvePointG0BField_pos
#check twelvePointG0BField_eq_data
#check twelvePointG0BField_fiber_zero
#check twelvePointG0BField_fiber_pos
#check twelvePoint_bigrading_eq
#check twelvePoint_afterGAGA_field_eq
#check twelvePoint_afterGAGA_fiber_zero
#check twelvePoint_afterGAGA_fiber_pos
#check twelvePoint_pureField_eq
#check twelvePoint_gateDerived_eq
#check twelvePoint_single_span
#check twelvePoint_zeroCycleClass_surjective
#check twelvePoint_pureReading_notKilled
#check twelvePoint_chartHodgeStatement_zero
#check twelvePoint_chartHodgeStatement_pos
#check twelvePoint_chartHodgeStatement
#check twelvePoint_hbig_zero
#check twelvePoint_hbig_pos
#check twelvePoint_hbig
#check twelvePoint_hcl_of_pointPins
#check canonical_twelvePoint_orbitLaw_of_g0B

#print axioms twelvePointG0BField
#print axioms twelvePointG0BField_zero
#print axioms twelvePointG0BField_pos
#print axioms twelvePointG0BField_eq_data
#print axioms twelvePointG0BField_fiber_zero
#print axioms twelvePointG0BField_fiber_pos
#print axioms twelvePoint_bigrading_eq
#print axioms twelvePoint_afterGAGA_field_eq
#print axioms twelvePoint_afterGAGA_fiber_zero
#print axioms twelvePoint_afterGAGA_fiber_pos
#print axioms twelvePoint_pureField_eq
#print axioms twelvePoint_gateDerived_eq
#print axioms twelvePoint_single_span
#print axioms twelvePoint_zeroCycleClass_surjective
#print axioms twelvePoint_pureReading_notKilled
#print axioms twelvePoint_chartHodgeStatement_zero
#print axioms twelvePoint_chartHodgeStatement_pos
#print axioms twelvePoint_chartHodgeStatement
#print axioms twelvePoint_hbig_zero
#print axioms twelvePoint_hbig_pos
#print axioms twelvePoint_hbig
#print axioms twelvePoint_hcl_of_pointPins
#print axioms canonical_twelvePoint_orbitLaw_of_g0B

end GSTG0BTwelvePoint

end -- noncomputable section
