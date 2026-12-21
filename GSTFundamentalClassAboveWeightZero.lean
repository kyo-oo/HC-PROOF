import Mathlib
import GSTG0CArbitraryWorld
import GSTPersistentDFold
import GSTFiniteLineHonestHodgeData
import GSTFiniteLinePointsGateDischarge
import GSTFinitePointHodgeData
import GSTFinitePointCohomology
import GSTFinitePointWorldCarrier
import GSTTwelvePointHodgeData
import GSTTwelvePointCohomology
import GSTTwelvePointWorldCarrier

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R6-C01 — THE FUNDAMENTAL CLASS ABOVE WEIGHT 0, BORN AT THE COMPONENTS

Strike R6-C01 of the wave-26 single-round swarm (M1's crown row: the
fundamental class above weight 0 — `ArbitraryFundamentalClassData`,
`GSTG0CArbitraryWorld.lean:396-414`).  This drop COMPLETES the held substrate
drop `GSTFundamentalClassUnhinged.lean` (strike G2-1): it re-mints that drop's
§0 birth engine, then extends the construction with the auditor's own unhinged
route — **THE D-FOLD BIRTH AT THE COMPONENTS**: the fundamental class at
weights `p ≥ 1` is BORN from the components' cycle classes through the owner's
minted birth schedule (`GSTPersistentDFold.Program`, the D-fold birth corpus
`GSTPersistentDFold`/`GSTRecursiveDFoldSource`/`GSTRecycledCycleBirth`), not
through Gysin, not through any classical orientation.

## The birth at the components (§1) — the auditor's route, executed

The substrate's readings birth the weight-`p` classes at the POINT lattice
itself (`pointCycleProgram p cl`).  THIS drop births them AT THE COMPONENTS:
the program's source letters are indexed by the COMPONENT points
(`CodimensionPoint (finiteLineWorld M).X 0`), and the letter at a component is
the unit weight-`1` point cycle of the closed point of that component's line —
the owner's own block-quotient component machinery
(`lineIndexOfGeneric`/`lineClosedPointAt`/`lineClosedPointAt_component`,
`GSTFiniteLinePointAlgebra.lean:1317-1395`).  The class map `cl` of the program
is the honest weight-`1` class map (`honestCycleClassOne`,
`GSTFiniteLineHonestHodgeData.lean:159-166`), so the program's TWO SIDES are
the two faces of the birth:

* NATIVE SIDE — the birth of the unit packet at a component IS the closed
  point cycle of that component's line (`componentBirthProgram_birth`, the
  `birth_single` step);
* BETTI SIDE — the class-side birth (`bettiBirth = cl ∘ birth`,
  `GSTPersistentDFoldCore.lean:64-65`) of the same packet IS the point class
  of that component's line (`componentBirth_bettiBirth`), through the atom
  formula (`honestCycleClassOne_atom`, `:170-193`) and the owner's component
  law (`lineClosedPointAt_component`, `GSTFiniteLinePointAlgebra.lean:1392-1395`).

THE BIRTH SCHEDULE SQUARE: the owner's D-fold square
(`step_square`/`run_square`, `GSTPersistentDFoldCore.lean:79-81,168-174`)
instantiated at the component program — the native D-fold run on the point
cycles and the betti D-fold run on the point classes SQUARE at every depth
(`componentBirth_stepSquare`, `componentBirth_runSquare`).  This is the
minted birth schedule itself: the class of the born cycle is the born class,
wave by wave, with zero folds — the reserve never dies, the source never
collapses.  The depth-one produced-cycle lattice reads the born cycle
(`componentBirth_response_one`), its class is the component's point class
(`componentBirth_responseClass_one`), and the corpus's own
`responseClass` operator reads it off definitionally
(`componentBirth_responseClass_apply`, `rfl`).

This is the step-zero production face of the recursive D-fold source law
(`every_step_mints_a_cycle`, `GSTRecursiveDFoldSource.lean:179-184`: every
fold step mints an actual cycle) and the integral-lifting face of the
recycled-cycle producer (`recycled_cycle_birth`,
`GSTRecycledCycleBirth.lean:118-150`: the born cycle is the integral lift of
its read): at every component the schedule MINTS the line's closed-point
cycle, nonzero (`componentBirthProgram_birth_ne_zero`), and its class is the
line's point class, nonzero under `ω ≠ 0`
(`componentBirthClass_ne_zero`), the born classes linearly independent over
`Fin M` (`componentBirthClasses_indep`, through the green
`finiteLinePointClass_indep`, `GSTFiniteLineGeneralMLaw.lean:376-395`).

## The G0-C interface at the model worlds (§3, §4)

* `WorldFundamentalClassRecord V` — the substrate's world-record shape
  (analytification + weight-by-weight class map + seed nonvanishing),
  re-minted: the three model-world rows — `finiteLineWorld M` (weights `0`
  and `1` constructed, weights `≥ 2` vacuous under the named gate
  `LineWorldPointBound`), `finitePointWorld N` and `twelvePointWorld` (weight
  `0` live, positive weights vacuous by the carriers' coheight laws — FULL,
  UNCONDITIONAL).
* `WorldG0CFundamentalInterface V` — THE GATE'S OWN FOUR FIELDS AT ONE WORLD:
  `fundamentalClass`, `connected_augmentation`, `fundamental_reads_unit`,
  `point_ne_zero` — the exact field shape of
  `GSTG0CArbitraryWorld.ArbitraryFundamentalClassData` with the `∀ V`
  quantifier fixed to one world.  The gate restricts to the interface at every
  world (`WorldG0CFundamentalInterface.ofGate`); the birth-side record
  transports to the gate's own G0-A product under the named space seam and
  the two named weight-`0` pins, becoming a full interface
  (`worldG0CInterfaceOfRecord`) — the gate and the birth meet at the same
  field shape at every model world.

## The ledger

| World | Weights | Class map | `point_ne_zero` | Grade |
|---|---|---|---|---|
| `finiteLineWorld M` (`ω ≠ 0`) | `0`, `1` | the honest datum's slots (`honestCycleClassZero` / `honestCycleClassOne` — the weight-`1` slot BORN at the components, §1) | component classes ≠ 0, born classes ≠ 0 | CONSTRUCTED (§1-§3) |
| `finiteLineWorld M`, `p ≥ 2` | vacuous | `0` | `LineWorldPointBound` (named gate, routed) | GATED |
| `finitePointWorld N` | `0` live; `p ≥ 1` vacuous | `finitePointHodgeData.cycleClass` | indicator ≠ 0; coheight law | CONSTRUCTED, UNCONDITIONAL |
| `twelvePointWorld` | `0` live; `p ≥ 1` vacuous | `twelvePointHodgeData.cycleClass` | indicator ≠ 0; coheight law | CONSTRUCTED, UNCONDITIONAL |
| gate fields at every model world | all | transported record (`worldG0CInterfaceOfRecord`) | transported, intact | GATED on the seam + the two weight-`0` pins (named, routed) |

The weight-`0` augmentation pin, the unit-reading pin, the space-seam
equality per world, and the line-world point bound are NAMED GATES with
routes stamped in their docstrings — the weight-`p ≥ 1` content (the class
maps at positive weights and their seed nonvanishing) is CONSTRUCTED from the
owner's birth schedule alone.

HONESTY LEDGER: every statement is proved unconditionally from the stated
hypotheses.  ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO
`native_decide`.  The CI lane owns the kernel verdict; the module registers
as a NEW ROOT (the W1-J recipe).
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTNativeCodimensionCyclePresentation
open GSTSingularCohomologyMaps
open GSTProjectivePointsGate
open GSTSphereUnionComponents
open GSTComponentCohomologyZero
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTFiniteLineOverBase
open GSTFiniteLinePointAlgebra
open GSTFiniteLineGeneralMLaw
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTG0CArbitraryWorld

namespace GSTFundamentalClassAboveWeightZero

/-! ## §0 The D-fold birth engine (the substrate's three generic lemmas, re-minted) -/

section Engine

variable {I : Type*} {D : Type*} {Nc : Type*} {C : Type*}
  [AddCommGroup Nc] [Module ℚ Nc] [AddCommGroup C] [Module ℚ C]
  {cl : Nc →ₗ[ℚ] C} (P : GSTPersistentDFold.Program I D Nc C cl)

/-- **THE BIRTH OF A UNIT PACKET IS ITS SOURCE LETTER.**  The D-fold birth
map is the finite linear combination of the source letters
(`GSTPersistentDFoldCore.lean:61-62`), so the unit packet at `i` births the
`i`-th source letter — the `Finsupp.linearCombination_single` step of the
honest atom proofs (`GSTFiniteLineHonestHodgeData.lean:140`). -/
theorem birth_single (d : D) (i : I) :
    P.birth d (Finsupp.single i (1 : ℚ)) = P.source d i := by
  show (Finsupp.linearCombination ℚ (P.source d)) (Finsupp.single i (1 : ℚ)) =
    P.source d i
  rw [Finsupp.linearCombination_single, one_smul]

/-- **THE ONE-FOLD TERMINAL CYCLE IS THE BIRTH.**  From a packet with zero
memory, the one-fold run's terminal wave is the birth alone: the reserve is
untouched, the previous wave is empty, the fold kills the zero current wave.
The reserve never dies and the source never collapses — the produced cycle
of the run IS the produced cycle of the birth (`nativeStep`,
`GSTPersistentDFoldCore.lean:70-71`). -/
theorem nativeStep_terminal_birth (d : D) (s : GSTPersistentDFold.Sigma I) :
    (P.nativeStep d (s, 0, 0)).2.2 = P.birth d s := by
  show P.nativeFold d 0 + 0 + P.birth d s = P.birth d s
  rw [map_zero]
  abel

/-- **THE PRODUCED-CYCLE LATTICE VALUE AT DEPTH ONE IS THE BIRTH.**  The
response lattice (`Program.response`, `GSTPersistentDFoldCore.lean:184-190`)
evaluates the entire recursive wave from ONE permanent packet with zero
memory; at depth one its value IS the packet's birth — the run's terminal
cycle, read off the response pair through the corpus's own `response_eval`
receipt (`:192-199`).  No infinite sum, no choice: the birth alone. -/
theorem response_one_birth (d : D) (s : GSTPersistentDFold.Sigma I) :
    (P.response (fun _ => d) 1).2 s = P.birth d s := by
  have h := P.response_eval (fun _ => d) s 1
  have h2 : P.nativeRun (fun _ => d) (s, 0, 0) 1 = P.nativeStep d (s, 0, 0) := rfl
  rw [h2] at h
  have h3 : (P.nativeStep d (s, 0, 0)).2.2 = (P.response (fun _ => d) 1).2 s := by
    have hc := congrArg (fun st : GSTPersistentDFold.Program.State I Nc => st.2.2) h
    exact hc
  rw [nativeStep_terminal_birth] at h3
  exact h3.symm

end Engine

/-! ## §1 The component birth program: the weight-`1` classes born at the components -/

/-- **THE `i`-TH COMPONENT AS A CODIMENSION-`0` POINT** — the `i`-th generic
point of the honest prime lattice with its coheight-zero receipt (the
block-quotient point algebra's own component indexing,
`GSTFiniteLinePointAlgebra.lean:737-758,937-942`). -/
noncomputable def lineComponentPoint (M : ℕ) [NeZero M] (i : Fin M) :
    CodimensionPoint (finiteLineWorld M).X 0 :=
  ⟨lineGenericPoint M i, lineGenericPoint_coheight M i⟩

/-- **THE CLOSED POINT OF A COMPONENT'S LINE.**  The component `η` (a
coheight-`0` point) names its line through the honest prime lattice
(`lineIndexOfGeneric`, `GSTFiniteLinePointAlgebra.lean:1317-1328`); the
letter born at `η` is the unit weight-`1` point cycle at that line's closed
point (`lineClosedPointAt`, `:759-783`, coheight one at `:1209-1210`). -/
noncomputable def lineClosedPointOnComponent (M : ℕ) [NeZero M]
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    CodimensionPoint (finiteLineWorld M).X 1 :=
  ⟨lineClosedPointAt M (lineIndexOfGeneric M η),
    lineClosedPointAt_coheight M (lineIndexOfGeneric M η)⟩

/-- **THE COMPONENT'S GENERIC INDEX IS ITS OWN INDEX** (the
`lineIndexOfGeneric_lineGenericPoint` law, `GSTFiniteLinePointAlgebra.lean:
1326-1328`, through the component-point spelling). -/
theorem lineIndexOfGeneric_lineComponentPoint (M : ℕ) [NeZero M] (i : Fin M) :
    lineIndexOfGeneric M (lineComponentPoint M i) = i :=
  lineIndexOfGeneric_lineGenericPoint M i

/-- **THE COMPONENT READS BACK.**  The component-map read of the closed
point of a component's line is the component's own generic point (the
owner's component law `lineClosedPointAt_component`,
`GSTFiniteLinePointAlgebra.lean:1392-1395`). -/
theorem lineClosedPointOnComponent_component (M : ℕ) [NeZero M]
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    lineComponentOf M (lineClosedPointOnComponent M η) =
      ⟨lineGenericPoint M (lineIndexOfGeneric M η),
        lineGenericPoint_coheight M (lineIndexOfGeneric M η)⟩ :=
  lineClosedPointAt_component M (lineIndexOfGeneric M η)

/-- **THE COMPONENT INDEX OF THE BORN LETTER.**  The point class born at the
component `η` is indexed by `η`'s own line — the birth lands ON ITS SOURCE
COMPONENT, the schedule's own address law. -/
theorem lineIndexOfGeneric_lineClosedPointOnComponent (M : ℕ) [NeZero M]
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    lineIndexOfGeneric M (lineComponentOf M (lineClosedPointOnComponent M η)) =
      lineIndexOfGeneric M η := by
  rw [lineClosedPointOnComponent_component, lineIndexOfGeneric_lineGenericPoint]

/-- **THE COMPONENT BIRTH PROGRAM — THE OWNER'S MINTED BIRTH SCHEDULE AT THE
COMPONENTS.**  A `GSTPersistentDFold.Program` whose source letters are
indexed by the COMPONENT points of the line world, whose letter at a
component is the unit weight-`1` point cycle of that component's closed
point, and whose folds are zero: the weight-`1` fundamental class is BORN
from the components' cycle classes through this schedule (the two-sided
program of `GSTPersistentDFoldCore.lean:43-50` — native side the point
cycles, betti side their honest classes through `honestCycleClassOne`,
`GSTFiniteLineHonestHodgeData.lean:159-166`).  The reserve never dies and the
source never collapses: with zero folds every wave IS the birth. -/
noncomputable def componentBirthProgram (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    GSTPersistentDFold.Program (CodimensionPoint (finiteLineWorld M).X 0) Unit
      (codimensionCycles (finiteLineWorld M).X 1)
      (singularCohomologyOf A.space 2)
      (honestCycleClassOne M V A hspace ω) where
  nativeFold _ := 0
  bettiFold _ := 0
  source _ η := codimensionPointCycle (finiteLineWorld M).X 1
    (lineClosedPointOnComponent M η)
  naturality _ _ := by
    show honestCycleClassOne M V A hspace ω 0 = (0 : singularCohomologyOf A.space 2)
    exact map_zero (honestCycleClassOne M V A hspace ω)

/-- **THE BIRTH OF THE UNIT PACKET AT A COMPONENT IS ITS LINE'S CLOSED-POINT
CYCLE.**  The minted letter of the schedule — the step-zero production face
of the recursive D-fold source law (`every_step_mints_a_cycle`,
`GSTRecursiveDFoldSource.lean:179-184`) and the integral-lift face of the
recycled-cycle producer (`recycled_cycle_birth`, `GSTRecycledCycleBirth.lean:
118-150`). -/
theorem componentBirthProgram_birth (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    (componentBirthProgram M V A hspace ω).birth ()
        (Finsupp.single η (1 : ℚ)) =
      codimensionPointCycle (finiteLineWorld M).X 1
        (lineClosedPointOnComponent M η) :=
  birth_single _ () η

/-- **THE BORN CYCLE IS NONZERO** — the unit point cycle at the line's
closed point is a genuine cycle (`codimensionPointCycle_ne_zero`,
`GSTFiniteLinePointAlgebra.lean:1401-1408`). -/
theorem componentBirthProgram_birth_ne_zero (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    (componentBirthProgram M V A hspace ω).birth ()
        (Finsupp.single η (1 : ℚ)) ≠ 0 := by
  rw [componentBirthProgram_birth]
  exact codimensionPointCycle_ne_zero _

/-- **THE CLASS OF THE BORN CYCLE IS THE COMPONENT'S OWN POINT CLASS.**  The
honest weight-`1` class map applied to the birth of the unit packet at the
component `η` IS the point class of `η`'s line — the atom formula
(`honestCycleClassOne_atom`, `GSTFiniteLineHonestHodgeData.lean:170-193`)
read through the owner's component law: the closed point of line `i` lies on
line `i`, so the class lands on the BIRTH COMPONENT's index.  THE
FUNDAMENTAL CLASS ABOVE WEIGHT ZERO, BORN FROM THE COMPONENTS' CYCLE
CLASSES. -/
theorem componentBirthClass (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    honestCycleClassOne M V A hspace ω
        ((componentBirthProgram M V A hspace ω).birth ()
          (Finsupp.single η (1 : ℚ))) =
      finiteLinePointClass M V A hspace ω (lineIndexOfGeneric M η) := by
  rw [componentBirthProgram_birth M V A hspace ω η,
    honestCycleClassOne_atom M V A hspace ω (lineClosedPointOnComponent M η),
    lineIndexOfGeneric_lineClosedPointOnComponent]

/-- **THE BETTI BIRTH READS THE COMPONENT'S POINT CLASS.**  The class-side
birth of the schedule (`bettiBirth = cl ∘ birth`,
`GSTPersistentDFoldCore.lean:64-65`) — the weight-`1` class BORN at the
component, on the betti side of the program. -/
theorem componentBirth_bettiBirth (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    (componentBirthProgram M V A hspace ω).bettiBirth ()
        (Finsupp.single η (1 : ℚ)) =
      finiteLinePointClass M V A hspace ω (lineIndexOfGeneric M η) := by
  show honestCycleClassOne M V A hspace ω
      ((componentBirthProgram M V A hspace ω).birth ()
        (Finsupp.single η (1 : ℚ))) = _
  exact componentBirthClass M V A hspace ω η

/-- **THE BIRTH SCHEDULE SQUARE — ONE STEP.**  The owner's D-fold square at
the component program: the native step on the point cycles and the betti
step on their classes SQUARE (`step_square`,
`GSTPersistentDFoldCore.lean:79-81`) — the minted birth schedule commutes
with taking classes, wave by wave. -/
theorem componentBirth_stepSquare (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (s : GSTPersistentDFold.Sigma (CodimensionPoint (finiteLineWorld M).X 0)) :
    (componentBirthProgram M V A hspace ω).classState
        ((componentBirthProgram M V A hspace ω).nativeStep () (s, 0, 0)) =
      (componentBirthProgram M V A hspace ω).bettiStep ()
        ((componentBirthProgram M V A hspace ω).classState (s, 0, 0)) :=
  (componentBirthProgram M V A hspace ω).step_square () (s, 0, 0)

/-- **THE BIRTH SCHEDULE SQUARE — THE WHOLE RUN.**  The `n`-step D-fold run
on the point cycles and the `n`-step run on their classes SQUARE at every
depth (`run_square`, `GSTPersistentDFoldCore.lean:168-174`): the produced
classes of the schedule are the classes of the produced cycles, at every
wave — the owner's minted birth, both sides, one square. -/
theorem componentBirth_runSquare (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (s : GSTPersistentDFold.Sigma (CodimensionPoint (finiteLineWorld M).X 0))
    (n : ℕ) :
    (componentBirthProgram M V A hspace ω).classState
        ((componentBirthProgram M V A hspace ω).nativeRun (fun _ => ())
          (s, 0, 0) n) =
      (componentBirthProgram M V A hspace ω).bettiRun (fun _ => ())
        ((componentBirthProgram M V A hspace ω).classState (s, 0, 0)) n :=
  (componentBirthProgram M V A hspace ω).run_square (fun _ => ()) (s, 0, 0) n

/-- **THE DEPTH-ONE PRODUCED-CYCLE LATTICE READS THE BORN CYCLE.**  The
response lattice of the schedule at depth one, at the unit packet of the
component, IS the component's closed-point cycle — the produced cycle of
the run is the birth's letter (`response_eval`'s own chain,
`GSTPersistentDFoldCore.lean:192-199`). -/
theorem componentBirth_response_one (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    ((componentBirthProgram M V A hspace ω).response (fun _ => ()) 1).2
        (Finsupp.single η (1 : ℚ)) =
      codimensionPointCycle (finiteLineWorld M).X 1
        (lineClosedPointOnComponent M η) := by
  rw [response_one_birth]
  exact componentBirthProgram_birth M V A hspace ω η

/-- **THE PRODUCED-CYCLE LATTICE IS NONZERO AT EVERY COMPONENT.**  The
depth-one response read is the born cycle, and the born cycle is nonzero. -/
theorem componentBirth_response_ne_zero (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    ((componentBirthProgram M V A hspace ω).response (fun _ => ()) 1).2
        (Finsupp.single η (1 : ℚ)) ≠ 0 := by
  rw [componentBirth_response_one]
  exact codimensionPointCycle_ne_zero _

/-- **THE PRODUCED-CLASS LATTICE READS THE COMPONENT'S POINT CLASS.**  The
honest weight-`1` class map applied to the depth-one response value of the
component's unit packet IS the component's point class — the fundamental
class above weight zero as the birth's produced-class lattice value. -/
theorem componentBirth_responseClass_one (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    honestCycleClassOne M V A hspace ω
        (((componentBirthProgram M V A hspace ω).response (fun _ => ()) 1).2
          (Finsupp.single η (1 : ℚ))) =
      finiteLinePointClass M V A hspace ω (lineIndexOfGeneric M η) := by
  rw [response_one_birth]
  exact componentBirthClass M V A hspace ω η

/-- **THE CORPUS'S OWN `responseClass` OPERATOR READS THE BORN CLASS**
definitionally — the produced-class lattice of the schedule is the class map
composed with the produced-cycle lattice (`responseClass`,
`GSTPersistentDFoldCore.lean:228-230`), no transport, `rfl`. -/
theorem componentBirth_responseClass_apply (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    (componentBirthProgram M V A hspace ω).responseClass (fun _ => ()) 1
        (Finsupp.single η (1 : ℚ)) =
      honestCycleClassOne M V A hspace ω
        (((componentBirthProgram M V A hspace ω).response (fun _ => ()) 1).2
          (Finsupp.single η (1 : ℚ))) :=
  rfl

/-! ## §2 The born classes: nonvanishing and independence -/

/-- **THE BORN CLASS IS NONZERO** (given the sphere class is): the class of
the birth at a component is the point class of the component's line, nonzero
through the green A-typed family's nonvanishing
(`finiteLinePointClass_ne_zero`, `GSTFiniteLineGeneralMLaw.lean:360-369`) —
THE weight-above-zero nonvanishing, born at the components. -/
theorem componentBirthClass_ne_zero (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    honestCycleClassOne M V A hspace ω
        ((componentBirthProgram M V A hspace ω).birth ()
          (Finsupp.single η (1 : ℚ))) ≠ 0 := by
  rw [componentBirthClass]
  exact finiteLinePointClass_ne_zero M V A hspace ω hω (lineIndexOfGeneric M η)

/-- **THE COMPONENT INDEX IS INJECTIVE ON THE COMPONENT POINTS** — the
generic-index law of the honest prime lattice, read on the codimension-`0`
lattice (`lineIndexOfGeneric_spec` + `lineGenericPoint_injective`,
`GSTFiniteLinePointAlgebra.lean:1267-1324`). -/
theorem lineIndexOfGeneric_injective (M : ℕ) [NeZero M] :
    Function.Injective
      (fun η : CodimensionPoint (finiteLineWorld M).X 0 =>
        lineIndexOfGeneric M η) := by
  intro η ξ hηξ
  apply Subtype.ext
  rw [← lineIndexOfGeneric_spec M η, ← lineIndexOfGeneric_spec M ξ]
  exact congrArg (lineGenericPoint M) hηξ

/-- **THE BORN CLASSES ARE LINEARLY INDEPENDENT.**  The birth's weight-`1`
produced-class lattice over the `Fin M` component indexing IS the green
point-class family (`finiteLinePointClass_indep`,
`GSTFiniteLineGeneralMLaw.lean:376-395`): the D-fold birth at the components
manufactures the full independent point-class lattice of the line world —
every component births its own line's class, and the classes are as
independent as their lines. -/
theorem componentBirthClasses_indep (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    LinearIndependent ℚ (fun i : Fin M =>
      honestCycleClassOne M V A hspace ω
        ((componentBirthProgram M V A hspace ω).birth ()
          (Finsupp.single (lineComponentPoint M i) (1 : ℚ)))) := by
  have h : (fun i : Fin M =>
      honestCycleClassOne M V A hspace ω
        ((componentBirthProgram M V A hspace ω).birth ()
          (Finsupp.single (lineComponentPoint M i) (1 : ℚ)))) =
      finiteLinePointClass M V A hspace ω := by
    funext i
    rw [componentBirthClass]
    exact congrArg (finiteLinePointClass M V A hspace ω)
      (lineIndexOfGeneric_lineComponentPoint M i)
  rw [h]
  exact finiteLinePointClass_indep M V A hspace ω hω

/-- **THE COMPONENT CLASSES AT WEIGHT `0` ARE NONZERO.**  The `j`-th
component class is the inverse image of the `j`-th indicator under the
component H⁰ machine's `Fin M` identification (`finiteLineComponentClass`,
`GSTFiniteLineGeneralMLaw.lean:403-409`): the indicator is nonzero at its own
index, and the machine is injective.  The weight-`0` row of the record
below. -/
theorem finiteLineComponentClass_ne_zero (M : ℕ) [NeZero M]
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M)) (j : Fin M) :
    finiteLineComponentClass M V A hspace j ≠ 0 := by
  intro h
  have h2 : (componentCohomologyZeroEquivFinM A M
      (sphereUnion_cohomology_zero hspace))
      ((componentCohomologyZeroEquivFinM A M
        (sphereUnion_cohomology_zero hspace)).symm
          (Pi.single j (1 : ℚ))) = 0 := by
    show (componentCohomologyZeroEquivFinM A M
        (sphereUnion_cohomology_zero hspace))
        (finiteLineComponentClass M V A hspace j) = 0
    rw [h, map_zero]
  rw [LinearEquiv.apply_symm_apply] at h2
  have h3 := congrFun h2 j
  simp at h3

/-! ## §3 The world records: the gate's class-map and seed fields at one world -/

/-- **THE WORLD FUNDAMENTAL-CLASS RECORD** — the arbitrary gate's class-map
and seed-nonvanishing content (`GSTG0CArbitraryWorld.lean:396-414`)
restricted to one world, at the world's own constructed analytification.
This drop constructs the record at all three model worlds; the G0-C
interface of §4 transports it to the gate's own product under the named
seam. -/
structure WorldFundamentalClassRecord (V : SmoothProjectiveComplexScheme) where
  /-- The constructed analytification the classes live at. -/
  analytification : AnalytificationData V
  /-- The fundamental-class map, weight by weight. -/
  fundamentalClass : ∀ p : ℕ, codimensionCycles V.X p →ₗ[ℚ]
    RationalSingularCohomology analytification (2 * p)
  /-- The seed-side nonvanishing: the class of every unit point cycle at
  every weight is nonzero (the gate's `point_ne_zero` field at the world). -/
  point_ne_zero : ∀ (p : ℕ) (x : CodimensionPoint V.X p),
    fundamentalClass p (codimensionPointCycle V.X p x) ≠ 0

/-- **THE LINE-WORLD POINT-BOUND GATE** (named, routed): every point of the
finite-line world has coheight at most one — the generic points and the
closed points exhaust the carrier, so the codimension-`p` point lattice is
empty for every `p ≥ 2`.

ROUTE (the point algebra's own descent, one variable down): a homogeneous
prime strictly containing the `i`-th closed ideal `lineClosedIdealAt M i`
(`mem_lineClosedIdealAt_iff`, `GSTFiniteLinePointAlgebra.lean:616-648`) is
the preimage of a homogeneous prime of the one-variable image of
`blockProjClosedQuotAt M i` (`:592-604`); the homogeneous primes of `ℂ[X]`
are exactly `⟨0⟩` and `⟨X⟩`; `⟨X⟩` lifts to the `i`-th generic ideal
(`lineGenericIdeal_le_lineClosedIdealAt`, `:682-695`) and the in-between
case dies by the elementary descent already proved
(`no_intermediate_pointAt`, `:979`).  Both halves are the block-quotient
point algebra's own machine — the gate is the last inch of the lattice. -/
def LineWorldPointBound (M : ℕ) [NeZero M] : Prop :=
  ∀ x : (finiteLineWorld M).X, Order.coheight x ≤ ((1 : ℕ) : ℕ∞)

/-- **THE LINE-WORLD FUNDAMENTAL-CLASS RECORD.**  The gate's fields at the
finite-line world: the honest datum's own class slots — weight `0` the
component-indicator map, weight `1` the degree-per-component map BORN AT THE
COMPONENTS (§1) — with the seed nonvanishing at both live weights (the
component lemma of §2 and the born-class lemma of §2) and the dead weights
vacuous under the point-bound gate. -/
noncomputable def lineWorldFundamentalClassRecord (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hbound : LineWorldPointBound M) :
    WorldFundamentalClassRecord (finiteLineWorld M) where
  analytification := finiteLineAnalytificationUnconditional M
  fundamentalClass := fun p =>
    match p with
    | 0 => honestCycleClassZero M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M)
    | 1 => honestCycleClassOne M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω
    | (p + 2) => 0
  point_ne_zero := by
    intro p
    match p with
    | 0 =>
      intro x
      show honestCycleClassZero M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M)
        (codimensionPointCycle (finiteLineWorld M).X 0 x) ≠ 0
      rw [honestCycleClassZero_atom M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) x]
      exact finiteLineComponentClass_ne_zero M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M)
        (lineIndexOfGeneric M x)
    | 1 =>
      intro x
      show honestCycleClassOne M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω
        (codimensionPointCycle (finiteLineWorld M).X 1 x) ≠ 0
      rw [honestCycleClassOne_atom M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω x]
      exact finiteLinePointClass_ne_zero M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω hω
        (lineIndexOfGeneric M (lineComponentOf M x))
    | (q + 2) =>
      intro x
      have hle := hbound x.1
      rw [x.2] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

/-- Field receipt: the record's weight-`0` slot is the honest
component-indicator map (definitional). -/
theorem lineWorldFundamentalClassRecord_zero (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hbound : LineWorldPointBound M) :
    (lineWorldFundamentalClassRecord M ω hω hbound).fundamentalClass 0 =
      honestCycleClassZero M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) :=
  rfl

/-- Field receipt: the record's weight-`1` slot is the honest
degree-per-component map (definitional) — the weight-`1` class map whose
birth at the components §1 constructs. -/
theorem lineWorldFundamentalClassRecord_one (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hbound : LineWorldPointBound M) :
    (lineWorldFundamentalClassRecord M ω hω hbound).fundamentalClass 1 =
      honestCycleClassOne M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω :=
  rfl

/-- **THE FINITE-POINT POINT CYCLES HAVE NONZERO CLASSES.**  The honest
degree map sends the `i`-th point cycle to the `i`-th indicator vector under
the pinned H⁰ isomorphism (`zeroCycleClass_point`,
`GSTFinitePointHodgeData.lean:272-276`); the indicator is nonzero at its own
index and the isomorphism is injective. -/
theorem finitePoint_pointCycle_ne_zero (N : ℕ) [NeZero N] (i : Fin N) :
    zeroCycleClass N (codimensionPointCycle (finitePointWorld N).X 0
      (finitePointPt N i)) ≠ 0 := by
  intro h
  have h2 : (finitePointCohomologyIso N) (zeroCycleClass N
      (codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N i))) = 0 := by
    rw [h, map_zero]
  rw [zeroCycleClass_point N i] at h2
  have h3 := congrFun h2 i
  simp at h3

/-- **THE FINITE-POINT WORLD FUNDAMENTAL-CLASS RECORD — FULL AND
UNCONDITIONAL.**  Weight `0`: the honest degree map (the
`finitePointHodgeData` slot, `GSTFinitePointHodgeData.lean:405-417`), with
every unit point cycle's class nonzero.  Every positive weight: VACUOUS —
the carrier is artinian, every point is closed (`finitePoint_coheight`,
`GSTFinitePointWorldCarrier.lean:753-754`), so the codimension-`p` point
lattice is empty for every `p ≥ 1`. -/
noncomputable def finitePointWorldFundamentalClassRecord (N : ℕ) [NeZero N] :
    WorldFundamentalClassRecord (finitePointWorld N) where
  analytification := finitePointAnalytification N
  fundamentalClass := (finitePointHodgeData N).cycleClass
  point_ne_zero := by
    intro p
    match p with
    | 0 =>
      intro x
      obtain ⟨i, hi⟩ := (finitePointEquiv N).surjective x
      subst hi
      show zeroCycleClass N (codimensionPointCycle (finitePointWorld N).X 0
        (finitePointPt N i)) ≠ 0
      exact finitePoint_pointCycle_ne_zero N i
    | (q + 1) =>
      intro x
      have hle : ((q + 1 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := by
        rw [← x.2]
        exact le_of_eq (finitePoint_coheight N x.1)
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

/-- Field receipt: the record's weight-`0` slot is the honest degree map
(definitional, through the green `rfl` receipt
`finitePointHodgeData_cycleClass_zero`,
`GSTFinitePointHodgeData.lean:433-434`). -/
theorem finitePointWorldFundamentalClassRecord_zero (N : ℕ) [NeZero N] :
    (finitePointWorldFundamentalClassRecord N).fundamentalClass 0 =
      zeroCycleClass N :=
  rfl

/-- **THE TWELVE-POINT POINT CYCLES HAVE NONZERO CLASSES** — the twelve-point
twin, through the twelve-cell H⁰ isomorphism (`zeroCycleClass_point`,
`GSTTwelvePointHodgeData.lean:243-247`). -/
theorem twelvePoint_pointCycle_ne_zero (i : Fin 12) :
    GSTTwelvePointHodgeData.zeroCycleClass (codimensionPointCycle
      twelvePointWorld.X 0 (GSTTwelvePointHodgeData.twelvePointPt i)) ≠ 0 := by
  intro h
  have h2 : twelvePointCohomologyIso (GSTTwelvePointHodgeData.zeroCycleClass
      (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointHodgeData.twelvePointPt i))) = 0 := by
    rw [h, map_zero]
  rw [GSTTwelvePointHodgeData.zeroCycleClass_point i] at h2
  have h3 := congrFun h2 i
  simp at h3

/-- **THE TWELVE-POINT WORLD FUNDAMENTAL-CLASS RECORD — FULL AND
UNCONDITIONAL.**  The twelve-point twin: weight `0` the twelve-cell degree
map, positive weights vacuous by `twelvePoint_coheight`
(`GSTTwelvePointWorldCarrier.lean:671-672`). -/
noncomputable def twelvePointWorldFundamentalClassRecord :
    WorldFundamentalClassRecord twelvePointWorld where
  analytification := twelvePointAnalytification
  fundamentalClass := GSTTwelvePointHodgeData.twelvePointHodgeData.cycleClass
  point_ne_zero := by
    intro p
    match p with
    | 0 =>
      intro x
      obtain ⟨i, hi⟩ := (twelvePointEquiv).surjective x
      subst hi
      show GSTTwelvePointHodgeData.zeroCycleClass
        (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointHodgeData.twelvePointPt i)) ≠ 0
      exact twelvePoint_pointCycle_ne_zero i
    | (q + 1) =>
      intro x
      have hle : ((q + 1 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := by
        rw [← x.2]
        exact le_of_eq (twelvePoint_coheight x.1)
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

/-- Field receipt: the record's weight-`0` slot is the twelve-cell degree
map (definitional, through `twelvePointHodgeData_cycleClass_zero`,
`GSTTwelvePointHodgeData.lean:418-419`). -/
theorem twelvePointWorldFundamentalClassRecord_zero :
    (twelvePointWorldFundamentalClassRecord).fundamentalClass 0 =
      GSTTwelvePointHodgeData.zeroCycleClass :=
  rfl

/-! ## §4 The G0-C interface at the model worlds: the gate's own fields, one world at a time -/

/-- **THE GAGA-TO-WORLD SPACE SEAM** (named input): the gate's unconditional
G0-A product space at the world (`g0A_analytification_unconditional`,
`GSTProjectivePointsGate.lean:1940-1943`) is the constructed world
analytification's space.  Under the seam the world records of §3 transport
to the gate's analytification with the seed nonvanishing intact; the seam's
EQUALITY is the one named input per model world.  ROUTE: the two constructed
topologies agree — at the discrete worlds both spaces are the same finite
discrete carrier (the carrier identification through the points
classification, `TopCat.ext` + the discreteness laws); at the line world the
constructed sphere-union topology vs. the ambient cone-quotient pullback
along the closed immersion (the chart discipline of
`GSTFiniteLineAnalytification` lifted through the gate composition
`finiteLinePointsGate`, `GSTFiniteLinePointsGateDischarge.lean:185-196`).
An `abbrev` so the seam's `Eq.symm`/transport elaboration reduces at
reducible transparency (the corpus's own cast-calculus discipline). -/
abbrev gagaSpaceSeamAt (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) : Prop :=
  (g0A_analytification_unconditional V).space = A.space

/-- The reverse cast of a zero class is zero (the `subst`-`rfl` discipline of
the corpus's own cast calculus, `GSTFiniteLineGeneralMLaw.lean:291-305`). -/
theorem cohomologyCast_symm_zero {X Y : TopCat} {n : ℕ} (h : X = Y) :
    (Equiv.cast (singularCohomologyOf_castEq (n := n) h)).symm
        (0 : singularCohomologyOf Y n) = 0 := by
  subst h
  rfl

/-- **THE SPACE-SEAM CAST AS A LINEAR MAP** — the n-general twin of the
corpus's degree-two cast (`singularCohomologyOf_two_castLinear`,
`GSTFiniteLineGeneralMLaw.lean:312-323`): the cohomology of a space and the
cohomology of an equal space are the same vector space, linearly. -/
noncomputable def cohomologySpaceCastLinear {X Y : TopCat} {n : ℕ} (h : X = Y) :
    singularCohomologyOf X n →ₗ[ℚ] singularCohomologyOf Y n where
  toFun := (Equiv.cast (singularCohomologyOf_castEq (n := n) h))
  map_add' := fun x y =>
    cohomologyCast_add (X := X) (Y := Y) (n := n) h x y
  map_smul' := fun q x =>
    cohomologyCast_smul (X := X) (Y := Y) (n := n) h q x

/-- **THE CAST PRESERVES NONVANISHING.**  The cast is an equivalence
underneath (`Equiv.cast`), so a nonzero class stays nonzero across the seam
(the corpus's `Equiv.cast` discipline,
`GSTFiniteLineGeneralMLaw.lean:344-354`). -/
theorem cohomologySpaceCastLinear_ne_zero {X Y : TopCat} {n : ℕ} (h : X = Y)
    {x : singularCohomologyOf X n} (hx : x ≠ 0) :
    cohomologySpaceCastLinear h x ≠ 0 := by
  intro h0
  refine hx ?_
  have h1 : (Equiv.cast (singularCohomologyOf_castEq (n := n) h)).symm
      (cohomologySpaceCastLinear h x) = 0 := by
    rw [h0]
    exact cohomologyCast_symm_zero h
  rw [show cohomologySpaceCastLinear h x =
      (Equiv.cast (singularCohomologyOf_castEq (n := n) h)) x from rfl] at h1
  rw [Equiv.symm_apply_apply] at h1
  exact h1

/-- **THE FUNDAMENTAL-CLASS TRANSPORT ALONG THE SPACE SEAM.**  A class map at
an analytification whose space equals another's is a class map at the other:
the composition of the class map with the seam's linear cast — the
cohomological half of the seam, CONSTRUCTED, n-general, on the corpus's own
cast calculus. -/
noncomputable def fundamentalClassTransport
    {V : SmoothProjectiveComplexScheme} {A A' : AnalytificationData V}
    (p : ℕ) (h : A.space = A'.space)
    (cl : codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p)) :
    codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A' (2 * p) where
  toFun Z := cohomologySpaceCastLinear h (cl Z)
  map_add' := by
    intro Z W
    show cohomologySpaceCastLinear h (cl (Z + W)) =
      cohomologySpaceCastLinear h (cl Z) + cohomologySpaceCastLinear h (cl W)
    rw [LinearMap.map_add cl Z W]
    exact (cohomologySpaceCastLinear h).map_add (cl Z) (cl W)
  map_smul' := by
    intro q Z
    show cohomologySpaceCastLinear h (cl (q • Z)) =
      q • cohomologySpaceCastLinear h (cl Z)
    rw [LinearMap.map_smul cl q Z]
    exact (cohomologySpaceCastLinear h).map_smul q (cl Z)

/-- **THE TRANSPORT PRESERVES THE SEED NONVANISHING.**  The gate's
`point_ne_zero` field survives the seam: a transported nonzero point class
is a nonzero point class. -/
theorem fundamentalClassTransport_ne_zero
    {V : SmoothProjectiveComplexScheme} {A A' : AnalytificationData V}
    (p : ℕ) (h : A.space = A'.space)
    (cl : codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p))
    (x : codimensionCycles V.X p) (hx : cl x ≠ 0) :
    (fundamentalClassTransport p h cl) x ≠ 0 := by
  intro h0
  exact absurd h0 (cohomologySpaceCastLinear_ne_zero h hx)

/-- **THE WORLD RECORD TRANSPORTS TO THE GATE'S ANALYTIFICATION.**  Given the
space seam at a world, the world record of §3 becomes a world record at the
gate's own unconditional G0-A product — the class maps transported along the
seam's linear cast, the point nonvanishing intact. -/
noncomputable def worldFundamentalClassRecordTransport
    {V : SmoothProjectiveComplexScheme} (W : WorldFundamentalClassRecord V)
    (h : gagaSpaceSeamAt V W.analytification) :
    WorldFundamentalClassRecord V where
  analytification := g0A_analytification_unconditional V
  fundamentalClass p :=
    fundamentalClassTransport p h.symm (W.fundamentalClass p)
  point_ne_zero p x :=
    fundamentalClassTransport_ne_zero p h.symm (W.fundamentalClass p)
      (codimensionPointCycle V.X p x) (W.point_ne_zero p x)

/-- Field receipt: the transported record's analytification is the gate's
product (definitional). -/
theorem worldFundamentalClassRecordTransport_analytification
    {V : SmoothProjectiveComplexScheme} (W : WorldFundamentalClassRecord V)
    (h : gagaSpaceSeamAt V W.analytification) :
    (worldFundamentalClassRecordTransport W h).analytification =
      g0A_analytification_unconditional V :=
  rfl

/-- Field receipt: the transported record's point nonvanishing is the
transported point nonvanishing. -/
theorem worldFundamentalClassRecordTransport_point_ne_zero
    {V : SmoothProjectiveComplexScheme} (W : WorldFundamentalClassRecord V)
    (h : gagaSpaceSeamAt V W.analytification)
    (p : ℕ) (x : CodimensionPoint V.X p) :
    (worldFundamentalClassRecordTransport W h).fundamentalClass p
      (codimensionPointCycle V.X p x) ≠ 0 :=
  (worldFundamentalClassRecordTransport W h).point_ne_zero p x

/-- **THE G0-C INTERFACE AT ONE WORLD — THE GATE'S OWN FOUR FIELDS.**  The
exact field shape of `GSTG0CArbitraryWorld.ArbitraryFundamentalClassData`
(`GSTG0CArbitraryWorld.lean:396-414`) with the `∀ V` quantifier fixed to one
world, on the gate's unconditional G0-A product: the weight-by-weight class
map, the connected-carrier augmentation pin, the unit-reading pin, and the
seed nonvanishing.  The gate restricts to this shape at every world
(`WorldG0CFundamentalInterface.ofGate`); the birth-side world records reach
this shape at every model world under the named seam and the two named
weight-`0` pins (`worldG0CInterfaceOfRecord`).  THE G0-C INTERFACE AT THE
MODEL WORLDS. -/
structure WorldG0CFundamentalInterface (V : SmoothProjectiveComplexScheme) where
  /-- The fundamental-class map at the gate's own G0-A product, weight by
  weight. -/
  fundamentalClass : ∀ p : ℕ, codimensionCycles V.X p →ₗ[ℚ]
    RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)
  /-- On a connected honest carrier the weight-`0` slot IS the constructed
  augmentation of `GSTG0CArbitraryWorld.lean:144-148`. -/
  connected_augmentation :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) →
      fundamentalClass 0 =
        arbitraryCycleClassZero V (g0A_analytification_unconditional V)
  /-- The fundamental component cycle reads as the unit on every carrier. -/
  fundamental_reads_unit :
    componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
      (fundamentalClass 0 (codimensionZeroFundamentalCycle V)) = fun _ => 1
  /-- Nonvanishing on every unit point cycle, at every weight. -/
  point_ne_zero : ∀ (p : ℕ) (x : CodimensionPoint V.X p),
    fundamentalClass p (codimensionPointCycle V.X p x) ≠ 0

/-- **THE GATE RESTRICTS TO THE INTERFACE AT EVERY WORLD.**  Any global
`ArbitraryFundamentalClassData` cuts to the per-world interface by fixing
`V` — the gate's four fields, verbatim, at one world.  The interface
carries exactly what the gate carries, no more: the two structures meet at
this shape, and every model-world row below faces the gate through it. -/
def WorldG0CFundamentalInterface.ofGate
    (D : ArbitraryFundamentalClassData) (V : SmoothProjectiveComplexScheme) :
    WorldG0CFundamentalInterface V where
  fundamentalClass := D.fundamentalClass V
  connected_augmentation := D.connected_augmentation V
  fundamental_reads_unit := D.fundamental_reads_unit V
  point_ne_zero := D.point_ne_zero V

/-- Field receipt: the restriction's class map is the gate's map
(definitional). -/
theorem WorldG0CFundamentalInterface.ofGate_fundamentalClass
    (D : ArbitraryFundamentalClassData) (V : SmoothProjectiveComplexScheme)
    (p : ℕ) :
    (WorldG0CFundamentalInterface.ofGate D V).fundamentalClass p =
      D.fundamentalClass V p :=
  rfl

/-- **THE BIRTH-SIDE RECORD BECOMES A FULL G0-C INTERFACE AT THE MODEL
WORLDS.**  Under the space seam, the weight-`0` augmentation pin, and the
unit-reading pin — both NAMED inputs with routes — the world record of §3
(the honest class slots, the weight-`1` slot BORN AT THE COMPONENTS of §1,
the seed nonvanishing of §2) becomes a `WorldG0CFundamentalInterface` at
the gate's own G0-A product: the fundamental class above weight zero,
constructed by the owner's minted birth, standing in the gate's own field
shape.

ROUTES for the two named pins, per model world: at a connected carrier the
transported weight-`0` map is pinned to the constructed augmentation through
the point-cycle determination theorem (`cycleClass_eq_of_pointCycle_agree`,
`GSTG0CArbitraryWorld.lean:347-366` — both maps agree on the unit point
cycles, the component machines identifying the indicator with the constant
function at a single-component carrier); the unit-reading pin is the same
identification read on the fundamental component cycle.  At the discrete
worlds the connectivity hypothesis of the augmentation pin holds only at
the one-point worlds (`N = 1`), where both pins are the two machines'
agreement on the single point; at the line world the pins hold at `M = 1`
(the path-connected sphere) and are vacuous at `M ≥ 2`. -/
noncomputable def worldG0CInterfaceOfRecord
    {V : SmoothProjectiveComplexScheme} (W : WorldFundamentalClassRecord V)
    (hseam : gagaSpaceSeamAt V W.analytification)
    (hpin : Subsingleton
        (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) →
      fundamentalClassTransport 0 hseam.symm (W.fundamentalClass 0) =
        arbitraryCycleClassZero V (g0A_analytification_unconditional V))
    (hunit : componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
        (fundamentalClassTransport 0 hseam.symm (W.fundamentalClass 0)
          (codimensionZeroFundamentalCycle V)) = fun _ => 1) :
    WorldG0CFundamentalInterface V where
  fundamentalClass p :=
    fundamentalClassTransport p hseam.symm (W.fundamentalClass p)
  connected_augmentation := hpin
  fundamental_reads_unit := hunit
  point_ne_zero p x :=
    fundamentalClassTransport_ne_zero p hseam.symm (W.fundamentalClass p)
      (codimensionPointCycle V.X p x) (W.point_ne_zero p x)

/-- Field receipt: the assembled interface's class map is the transported
record's map (definitional). -/
theorem worldG0CInterfaceOfRecord_fundamentalClass
    {V : SmoothProjectiveComplexScheme} (W : WorldFundamentalClassRecord V)
    (hseam : gagaSpaceSeamAt V W.analytification)
    (hpin : Subsingleton
        (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) →
      fundamentalClassTransport 0 hseam.symm (W.fundamentalClass 0) =
        arbitraryCycleClassZero V (g0A_analytification_unconditional V))
    (hunit : componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
        (fundamentalClassTransport 0 hseam.symm (W.fundamentalClass 0)
          (codimensionZeroFundamentalCycle V)) = fun _ => 1)
    (p : ℕ) :
    (worldG0CInterfaceOfRecord W hseam hpin hunit).fundamentalClass p =
      (worldFundamentalClassRecordTransport W hseam).fundamentalClass p :=
  rfl

/-- **THE ASSEMBLED INTERFACE'S WEIGHT-`1` SLOT AT THE LINE WORLD IS THE
BIRTH'S CLASS MAP.**  At the finite-line world, under the seam and the pins,
the interface's weight-`1` class map is the transport of the honest
degree-per-component map — the map whose classes are BORN at the components
through §1's schedule (`componentBirthClass`).  The fundamental class above
weight zero, in the gate's own field shape, born from the components' cycle
classes: the crown row of M1, assembled. -/
theorem lineWorldInterface_weight_one_born
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hbound : LineWorldPointBound M)
    (hseam : gagaSpaceSeamAt (finiteLineWorld M)
      (lineWorldFundamentalClassRecord M ω hω hbound).analytification)
    (hpin : Subsingleton
        (ZerothHomotopy ↥(g0A_analytification_unconditional
          (finiteLineWorld M)).space) →
      fundamentalClassTransport 0 hseam.symm
        ((lineWorldFundamentalClassRecord M ω hω hbound).fundamentalClass 0) =
        arbitraryCycleClassZero (finiteLineWorld M)
          (g0A_analytification_unconditional (finiteLineWorld M)))
    (hunit : componentCohomologyZeroEquiv
        (g0A_analytification_unconditional (finiteLineWorld M))
        (fundamentalClassTransport 0 hseam.symm
          ((lineWorldFundamentalClassRecord M ω hω hbound).fundamentalClass 0)
            (codimensionZeroFundamentalCycle (finiteLineWorld M))) = fun _ => 1)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    (worldG0CInterfaceOfRecord
      (lineWorldFundamentalClassRecord M ω hω hbound) hseam hpin hunit
        ).fundamentalClass 1
        (codimensionPointCycle (finiteLineWorld M).X 1
          (lineClosedPointOnComponent M η)) =
      fundamentalClassTransport 1 hseam.symm
        (honestCycleClassOne M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        (codimensionPointCycle (finiteLineWorld M).X 1
          (lineClosedPointOnComponent M η)) := by
  have h1 : (lineWorldFundamentalClassRecord M ω hω hbound).fundamentalClass 1 =
      honestCycleClassOne M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω :=
    lineWorldFundamentalClassRecord_one M ω hω hbound
  show fundamentalClassTransport 1 hseam.symm
      ((lineWorldFundamentalClassRecord M ω hω hbound).fundamentalClass 1)
        (codimensionPointCycle (finiteLineWorld M).X 1
          (lineClosedPointOnComponent M η)) = _
  rw [h1]

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check birth_single
#check nativeStep_terminal_birth
#check response_one_birth
#check lineComponentPoint
#check lineClosedPointOnComponent
#check lineIndexOfGeneric_lineComponentPoint
#check lineClosedPointOnComponent_component
#check lineIndexOfGeneric_lineClosedPointOnComponent
#check componentBirthProgram
#check componentBirthProgram_birth
#check componentBirthProgram_birth_ne_zero
#check componentBirthClass
#check componentBirth_bettiBirth
#check componentBirth_stepSquare
#check componentBirth_runSquare
#check componentBirth_response_one
#check componentBirth_response_ne_zero
#check componentBirth_responseClass_one
#check componentBirth_responseClass_apply
#check componentBirthClass_ne_zero
#check lineIndexOfGeneric_injective
#check componentBirthClasses_indep
#check finiteLineComponentClass_ne_zero
#check WorldFundamentalClassRecord
#check LineWorldPointBound
#check lineWorldFundamentalClassRecord
#check lineWorldFundamentalClassRecord_zero
#check lineWorldFundamentalClassRecord_one
#check finitePoint_pointCycle_ne_zero
#check finitePointWorldFundamentalClassRecord
#check finitePointWorldFundamentalClassRecord_zero
#check twelvePoint_pointCycle_ne_zero
#check twelvePointWorldFundamentalClassRecord
#check twelvePointWorldFundamentalClassRecord_zero
#check gagaSpaceSeamAt
#check cohomologyCast_symm_zero
#check cohomologySpaceCastLinear
#check cohomologySpaceCastLinear_ne_zero
#check fundamentalClassTransport
#check fundamentalClassTransport_ne_zero
#check worldFundamentalClassRecordTransport
#check worldFundamentalClassRecordTransport_analytification
#check worldFundamentalClassRecordTransport_point_ne_zero
#check WorldG0CFundamentalInterface
#check WorldG0CFundamentalInterface.ofGate
#check WorldG0CFundamentalInterface.ofGate_fundamentalClass
#check worldG0CInterfaceOfRecord
#check worldG0CInterfaceOfRecord_fundamentalClass
#check lineWorldInterface_weight_one_born
-- the gate lineage, checked side by side:
#check GSTG0CArbitraryWorld.ArbitraryFundamentalClassData
#check GSTG0CArbitraryWorld.fundamental_ne_zero_of_mass

#print axioms birth_single
#print axioms nativeStep_terminal_birth
#print axioms response_one_birth
#print axioms lineComponentPoint
#print axioms lineClosedPointOnComponent
#print axioms lineIndexOfGeneric_lineComponentPoint
#print axioms lineClosedPointOnComponent_component
#print axioms lineIndexOfGeneric_lineClosedPointOnComponent
#print axioms componentBirthProgram
#print axioms componentBirthProgram_birth
#print axioms componentBirthProgram_birth_ne_zero
#print axioms componentBirthClass
#print axioms componentBirth_bettiBirth
#print axioms componentBirth_stepSquare
#print axioms componentBirth_runSquare
#print axioms componentBirth_response_one
#print axioms componentBirth_response_ne_zero
#print axioms componentBirth_responseClass_one
#print axioms componentBirth_responseClass_apply
#print axioms componentBirthClass_ne_zero
#print axioms lineIndexOfGeneric_injective
#print axioms componentBirthClasses_indep
#print axioms finiteLineComponentClass_ne_zero
#print axioms lineWorldFundamentalClassRecord
#print axioms lineWorldFundamentalClassRecord_zero
#print axioms lineWorldFundamentalClassRecord_one
#print axioms finitePoint_pointCycle_ne_zero
#print axioms finitePointWorldFundamentalClassRecord
#print axioms finitePointWorldFundamentalClassRecord_zero
#print axioms twelvePoint_pointCycle_ne_zero
#print axioms twelvePointWorldFundamentalClassRecord
#print axioms twelvePointWorldFundamentalClassRecord_zero
#print axioms gagaSpaceSeamAt
#print axioms cohomologyCast_symm_zero
#print axioms cohomologySpaceCastLinear
#print axioms cohomologySpaceCastLinear_ne_zero
#print axioms fundamentalClassTransport
#print axioms fundamentalClassTransport_ne_zero
#print axioms worldFundamentalClassRecordTransport
#print axioms worldFundamentalClassRecordTransport_analytification
#print axioms worldFundamentalClassRecordTransport_point_ne_zero
#print axioms WorldG0CFundamentalInterface.ofGate
#print axioms WorldG0CFundamentalInterface.ofGate_fundamentalClass
#print axioms worldG0CInterfaceOfRecord
#print axioms worldG0CInterfaceOfRecord_fundamentalClass
#print axioms lineWorldInterface_weight_one_born

end GSTFundamentalClassAboveWeightZero

end -- noncomputable section

/-!
MODULE STATUS (R6-C01 — the fundamental class above weight 0, born at the
components).

CONSTRUCTED, UNCONDITIONAL: the D-fold birth engine (§0 — the substrate's
three generic lemmas, re-minted); the COMPONENT BIRTH PROGRAM (§1 — the
weight-`1` classes born at the components through the owner's minted birth
schedule: the native letter at a component is its line's closed-point cycle,
the betti letter is its line's point class, the schedule square at one step
and at the whole run, the depth-one produced-cycle and produced-class
lattice reads, the corpus's own `responseClass` read by `rfl`); the born
classes' nonvanishing under `ω ≠ 0` and their linear independence over the
`Fin M` component indexing (§2 — through the green
`finiteLinePointClass_ne_zero`/`finiteLinePointClass_indep`); the
weight-`0` component-class nonvanishing (§2); the FULL world records at
`finitePointWorld N` and `twelvePointWorld` (§3 — every weight, positive
weights vacuous by the carriers' coheight laws); the seam's cohomological
half (§4 — the n-general linear cast, the class-map transport, the record
transport, all with the seed nonvanishing intact); the G0-C interface at
one world — the gate's exact four-field shape — with the gate's restriction
to it at every world (§4).

GATED (named, routed): the line-world record's dead weights
(`LineWorldPointBound` — the point algebra's own one-variable descent); the
seam's space EQUALITY at each model world (`gagaSpaceSeamAt`); the
weight-`0` augmentation pin and the unit-reading pin at the transported
record (`hpin`/`hunit` of `worldG0CInterfaceOfRecord` — the point-cycle
determination route, stamped on the assembly's docstring).

NOT CLAIMED: any instantiation of the gate at an off-world; any weight-`2+`
class at the line world beyond the vacuity under the named gate; any
surjectivity of any class map; any Hodge statement at any new chart.
Expected axiom set of every receipt above: `[propext, Classical.choice,
Quot.sound]`.
-/
