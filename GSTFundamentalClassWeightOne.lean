import Mathlib
import GSTG0CArbitraryWorld
import GSTFundamentalClassAboveWeightZero
import GSTPersistentDFold
import GSTIntegralCycleGroup
import GSTBirthFiltrationExact
import GSTCompactNativeCyclePresentation
import GSTClassicalHodgePointKernelOperatorLift
import GSTClassicalHodgeNativeCycleCosmicShadow
import GSTFiniteLineHonestHodgeData

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R9-V10 — THE FUNDAMENTAL CLASS ABOVE WEIGHT 0 AT ARBITRARY V, BORN AT THE COMPONENTS

Strike V10 of the wave-29 one-round swarm (M1's open core: the weight-`p ≥ 1`
fields of `ArbitraryFundamentalClassData`, `GSTG0CArbitraryWorld.lean:396-414`
— the NAMED GATE for the G0-C cycle-class field at weights `p ≥ 1`).
The wave-27 debt ledger graded this row "the classical orientation+Gysin
content at arbitrary `V` — or per-world manufacture à la C01/C06"
(`wave27/M/M6-DEBT-LEDGER.md`, M1 row 4).  THIS drop is the per-`V`
manufacture ENGINE, at EVERY `V`, on BOSS's unhinged route: the fundamental
class above weight 0 is BORN at the components through the owner's D-fold
source-birth machinery — `GSTPersistentDFold.Program` (the minted birth
schedule), the integral birth laws of `GSTBirthFiltrationExact` (the
coefficient law and the reflection receipt, wave-27's verified kill),
and the recursive D-fold source law (`GSTRecursiveDFoldSource` — the
production face `every_step_mints_a_cycle`) — with the classical orientation
content carried as ONE explicitly named, routed seam: the D-fold channels'
MINTING LAW.  No Gysin, no classical orientation, no Poincaré duality lemma
is consumed anywhere.

## The kill, section by section

§0 THE BIRTH ENGINE — the substrate's three generic lemmas, re-minted
(`birth_single`, `nativeStep_terminal_birth`, `response_one_birth`: the
unit packet's birth is its source letter; the one-fold run's terminal wave
is the birth alone; the depth-one produced-cycle lattice value is the
birth — `GSTPersistentDFoldCore.lean:61-62,70-71,184-199`).

§1 THE INTEGRAL BIRTH FACE — the corpus's birth laws as the engine, at
arbitrary `V`, every weight: the unit integral packet at a codimension-`p`
point REALIZES to the point's unit cycle (`realize_single`,
`GSTIntegralCycleGroup.lean:191-195`); the born cycle is NONZERO through the
wave-27-verified reflection receipt `realize_injective`
(`GSTBirthFiltrationExact.lean:169-184`); the born cycle's COEFFICIENT LAW
through `realize_coeff` (`:115-163` — the carrier multiplicity read is the
integer coefficient, so the born unit letter reads `1` at its own point);
and the birth is FAITHFUL — distinct points birth distinct cycles (the
step-zero production face of `every_step_mints_a_cycle`,
`GSTRecursiveDFoldSource.lean:179-184`, at arbitrary `V`).

§2 THE POINT-CYCLE BIRTH PROGRAM — the substrate's V-general program
(`pointCycleProgram p cl`: source letters the unit point cycles, folds
zero), with the NEW arbitrary-V minting receipt: the birth's native letter
is nonzero at every weight, through §1's integral face.

§3 THE BORN CLASS MAP — the heart of the construction: a class map is
BORN from its letters.  Given the birth letters `ℓ` (one cohomology class
per genuine codimension-`p` point), `bornCycleClass V A p ℓ` is the
ℚ-linear map that reads every cycle through its exact compact presentation
(the corpus's own cycle/presentation linear equivalence,
`compactCyclePresentationLinearEquiv`,
`GSTClassicalHodgePointKernelOperatorLift.lean:136-143`).  The ATOM LAW
(`bornCycleClass_pointCycle`: the class of a unit point cycle IS its
letter) and the DETERMINATION LAW (`bornCycleClass_eq_of_letters`: any
linear map agreeing with the letters on all unit point cycles IS the born
map — consuming the gate's own §2 theorem `cycleClass_eq_of_pointCycle_agree`,
`GSTG0CArbitraryWorld.lean:347-366`).  The construction debt at weight `p`
is therefore exactly the letters — nothing else is chosen.

§4 THE TWO-SIDED BORN SCHEDULE — the D-fold square at the born map: the
program `bornProgram V A p ℓ` (the substrate's program at the born class
map), whose BETTI BIRTH of the unit packet at a point IS the letter, whose
native and class runs SQUARE at every step and every depth
(`step_square`/`run_square`, `GSTPersistentDFoldCore.lean:79-81,168-174`),
whose depth-one produced-cycle lattice reads the point cycle and
produced-CLASS lattice reads the letter (the corpus's `responseClass`,
`:228-230`, by the engine's own `response_eval` chain).  The minted birth
schedule COMMUTES with taking born classes — wave by wave.

§5 THE COMPONENT SEED — the anchor at the components: the CONSTRUCTED
weight-`0` class of each irreducible component's unit cycle
(`arbitraryCycleClassZero`, the W3-B §1 construction,
`GSTG0CArbitraryWorld.lean:144-148`), with the NEW green mint
`componentSeedClass_ne_zero`: at every nonempty carrier every component's
constructed class is NONZERO (the augmentation reads the unit cycle's mass
`1`, `nativeCycleMass_point`, and the H⁰ machine is injective) — and the
honest collapse receipt: the constructed seeds of distinct components are
EQUAL (the gate's `augmentation_collapses_component_classes`, `:328-333`)
— the weight-`0` augmentation identifies component classes, so ALL the
separating work above weight 0 lives in the D-fold channels.

§6 THE D-FOLD BIRTH DATA AT THE COMPONENTS — THE NAMED SEAM
(`DFoldComponentBirthData V A p`): for each codimension-`p` point, the
BIRTH COMPONENT address, the D-fold CHANNEL (a linear fold operator from
the constructed weight-`0` component classes to the weight-`2p` slot), and
THE MINTING LAW: every channel MINTS a NONZERO class from its component's
constructed seed.  The letters of §3 are then BORN:
`bornLetter = channel x (componentSeedClass (address x))`, nonzero by the
minting law.  This is the entire classical residue of the weight-`p ≥ 1`
gate, stated once, in the owner's own birth language (GRADE: the
orientation/Gysin content — the ledger's named classical input; ROUTE:
the classical orientation theorem supplies, for each irreducible
codimension-`p` subvariety, its fundamental class — born from the
component by iterated divisor Gysin maps, i.e. by the owner's D-fold
channel dress; at the three model worlds the twin C01's honest datum
supplies the letters, so the seam is VACUOUS there).

§7 THE ARBITRARY-V ASSEMBLY — the gate's own field shapes at EVERY `V`:
`arbitraryWorldFundamentalClassRecord` (the twin C01's
`WorldFundamentalClassRecord` at `V`, `GSTFundamentalClassAboveWeightZero.
lean:524-533`: weight `0` the constructed augmentation — the connected pin
DEFINITIONAL — weights `p+1` the BORN maps of §3, seed nonvanishing from
the minting law) and `arbitraryWorldG0CInterface` (the twin's
`WorldG0CFundamentalInterface` at `V`, `:875-892` — the gate's EXACT four
fields at one world: the weight-`0` augmentation pin holds BY
CONSTRUCTION — an improvement over the twin's named pin — the unit-reading
pin carried as the ONE named input `hunit` (route: the classical
one-component law), the weight-`p+1` slots BORN, nonvanishing INTACT).
The fundamental class above weight zero, born at the components, standing
in the gate's own field shape at EVERY smooth projective complex scheme.

§8 THE FULL GATE TERM — the entire arbitrary-V debt, packaged:
`ArbitraryFundamentalClassBirthSupply` (the named seam bundle: the
weight-`0` slot at every `V` with its connected pin, unit pin and seed
nonvanishing — the disconnected-column residue, named, routed; plus the
D-fold birth data at every `V`, every positive weight) constructs a full
`GSTG0CArbitraryWorld.ArbitraryFundamentalClassData` — the M1 named gate
CLOSED from the birth supply alone, every weight-`p ≥ 1` field BORN at the
components.  The gate's C-0 discharges and the ℙⁿ restriction (the gate's
§4) then fire from this term unchanged.

## The ledger

| Content | Weight | Grade |
|---|---|---|
| birth engine, integral face, point-cycle program, born class map, atom + determination laws, two-sided schedule, component seed + green nonvanishing, collapse receipt | all | CONSTRUCTED, UNCONDITIONAL |
| the interface at every `V` (gate's four fields) | `0` green, `p ≥ 1` born | CONSTRUCTED from the birth data + `hunit` |
| the full gate term | all | CONSTRUCTED from the birth supply |
| the minting law (per `V`, per `p ≥ 1`) | `p ≥ 1` | NAMED SEAM (the orientation/Gysin residue, owner-dressed) |
| the unit-reading pin `hunit` | `0` | NAMED SEAM (the one-component law) |
| the weight-`0` slot's disconnected-column fields | `0` | NAMED SEAM (the ledger's FACE 2, routed on the supply) |

HONESTY LEDGER: every statement is proved unconditionally from the stated
hypotheses.  ZERO placeholder tokens of any kind, ZERO new assumptions,
ZERO kernel-bridging tactics.  The CI lane owns the kernel verdict; the
module registers as a NEW ROOT (the W1-J recipe).
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTNativeCodimensionCyclePresentation
open GSTProjectivePointsGate
open GSTComponentCohomologyZero
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTCompactNativeCyclePresentation
open GSTClassicalHodgePointKernelOperatorLift
open GSTClassicalHodgeNativeCycleCosmicShadow
open GSTIntegralCycleGroup
open GSTBirthFiltrationExact
open GSTFiniteLinePointAlgebra
open GSTG0CArbitraryWorld

namespace GSTFundamentalClassWeightOne

/-! ## §0 The D-fold birth engine (the substrate's three generic lemmas, re-minted) -/

section Engine

variable {I : Type*} {D : Type*} {Nc : Type*} {C : Type*}
  [AddCommGroup Nc] [Module ℚ Nc] [AddCommGroup C] [Module ℚ C]
  {cl : Nc →ₗ[ℚ] C} (P : GSTPersistentDFold.Program I D Nc C cl)

/-- **THE BIRTH OF A UNIT PACKET IS ITS SOURCE LETTER.**  The D-fold birth
map is the finite linear combination of the source letters
(`GSTPersistentDFoldCore.lean:61-62`), so the unit packet at `i` births the
`i`-th source letter — the `Finsupp.linearCombination_single` step of the
honest atom proofs (`GSTBlockPairLetter.lean:218`; the substrate twin
`GSTFundamentalClassUnhinged.lean:152-156`). -/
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

/-! ## §1 The integral birth face at arbitrary V (the corpus's birth laws as the engine) -/

/-- **THE BORN NATIVE LETTER IS THE INTEGRAL REALIZATION OF THE UNIT PACKET.**
The D-fold birth's native letter at a codimension-`p` point — the unit point
cycle — is the realization of the unit INTEGRAL cycle at that point (the
singleton law of the integral lattice, `GSTIntegralCycleGroup.lean:191-195`):
the birth MINTS an actual integral cycle, the coefficient doctrine's source
side, never rationalized. -/
theorem realize_unit_integralCycle (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (x : CodimensionPoint V.X p) :
    realize V p (Finsupp.single x (1 : ℤ)) = codimensionPointCycle V.X p x := by
  rw [realize_single]
  simp

/-- **THE BORN INTEGRAL CYCLE IS NONZERO — the wave-27-verified reflection
receipt as the engine.**  The integral realization is injective
(`realize_injective`, `GSTBirthFiltrationExact.lean:169-184` — the mirror
forgets coefficients, never elements), and the unit packet is nonzero in
the lattice, so its realization is a nonzero native cycle.  This is the
native production face of the recursive D-fold source law
(`every_step_mints_a_cycle`, `GSTRecursiveDFoldSource.lean:179-184`) at
arbitrary `V`: every birth MINTS a genuine cycle. -/
theorem bornIntegralCycle_ne_zero (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (x : CodimensionPoint V.X p) :
    realize V p (Finsupp.single x (1 : ℤ)) ≠ 0 := by
  intro h
  have h0 : realize V p (Finsupp.single x (1 : ℤ)) = realize V p 0 := by
    rw [h, realize_zero]
  have h1 : Finsupp.single x (1 : ℤ) = 0 := realize_injective V p h0
  have h2 := DFunLike.congr_fun h1 x
  simp [Finsupp.single_apply] at h2

/-- **THE BORN CYCLE'S COEFFICIENT LAW.**  The born unit letter reads
integer multiplicity `1` at its own genuine carrier — the coefficient law
of the wave-27-verified module (`realize_coeff`,
`GSTBirthFiltrationExact.lean:115-163`): the mirror read at a genuine
codimension-`p` point is exactly the integer multiplicity cast into ℚ.
The birth's honesty receipt — the born cycle is the unit AT ITS POINT, not
a shadow. -/
theorem bornIntegralCycle_coeff (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (x : CodimensionPoint V.X p) :
    (realize V p (Finsupp.single x (1 : ℤ)) : AlgebraicCycle V.X ℚ) x.1 =
      (1 : ℚ) := by
  have h := realize_coeff V p (Finsupp.single x (1 : ℤ)) x
  simpa [Finsupp.single_apply] using h

/-- **THE BIRTH IS FAITHFUL — distinct points birth distinct cycles.**
Through the reflection receipt (`realize_injective`) the unit packets at
distinct carriers have distinct realizations: the birth never conflates the
letters of distinct irreducible codimension-`p` subvarieties, the integral
twin of the gate's `codimensionPointCycle_ne`
(`GSTG0CArbitraryWorld.lean:304-318`). -/
theorem bornIntegralCycle_ne (V : SmoothProjectiveComplexScheme)
    (p : ℕ) {x y : CodimensionPoint V.X p} (hxy : x ≠ y) :
    realize V p (Finsupp.single x (1 : ℤ)) ≠
      realize V p (Finsupp.single y (1 : ℤ)) := by
  intro h
  have h1 : Finsupp.single x (1 : ℤ) = Finsupp.single y (1 : ℤ) :=
    realize_injective V p h
  have h2 := DFunLike.congr_fun h1 x
  simp [Finsupp.single_apply, hxy] at h2

/-! ## §2 The point-cycle birth program at arbitrary V (the substrate's V-general engine) -/

/-- **THE POINT-CYCLE BIRTH PROGRAM.**  The owner's D-fold program at the
codimension-`p` point lattice of a world: the source letters are the unit
point cycles (`codimensionPointCycle`), the folds are zero.  Its birth of
the unit packet at a point IS the point's unit cycle; its one-fold run
produces that cycle as the terminal wave; its response lattice reads it
off.  The class map `cl` is a parameter — every reading theorem
instantiates it with one of the born class maps of §3.  (The substrate
`GSTFundamentalClassUnhinged.lean:197-207`, V-general, re-minted.) -/
noncomputable def pointCycleProgram {V : SmoothProjectiveComplexScheme}
    (p : ℕ) {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : codimensionCycles V.X p →ₗ[ℚ] C) :
    GSTPersistentDFold.Program (CodimensionPoint V.X p) Unit
      (codimensionCycles V.X p) C cl where
  nativeFold _ := 0
  bettiFold _ := 0
  source _ x := codimensionPointCycle V.X p x
  naturality _ _ := by
    show cl 0 = (0 : C)
    exact map_zero cl

/-- **THE BIRTH'S TERMINAL CYCLE AT A POINT IS ITS UNIT CYCLE.** -/
theorem pointCycleProgram_birth {V : SmoothProjectiveComplexScheme}
    (p : ℕ) {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : codimensionCycles V.X p →ₗ[ℚ] C) (x : CodimensionPoint V.X p) :
    (pointCycleProgram p cl).birth () (Finsupp.single x (1 : ℚ)) =
      codimensionPointCycle V.X p x :=
  birth_single _ () x

/-- **THE PRODUCED-CYCLE LATTICE AT A POINT IS ITS UNIT CYCLE.** -/
theorem pointCycleProgram_response {V : SmoothProjectiveComplexScheme}
    (p : ℕ) {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : codimensionCycles V.X p →ₗ[ℚ] C) (x : CodimensionPoint V.X p) :
    (pointCycleProgram p cl).response (fun _ => ()) 1 |>.2
        (Finsupp.single x (1 : ℚ)) =
      codimensionPointCycle V.X p x := by
  rw [response_one_birth, pointCycleProgram_birth]

/-- **THE BIRTH'S NATIVE LETTER IS NONZERO AT EVERY WORLD, EVERY WEIGHT.**
The substrate's readings proved the letters nonzero at the model worlds
through the point-coefficient route; HERE the nonvanishing is BORN THROUGH
THE INTEGRAL FACE: the letter is the realization of the unit integral
packet (§1), and the realization is injective — the wave-27-verified birth
law, at arbitrary `V`, in the D-fold dress. -/
theorem pointCycleProgram_birth_ne_zero {V : SmoothProjectiveComplexScheme}
    (p : ℕ) {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : codimensionCycles V.X p →ₗ[ℚ] C) (x : CodimensionPoint V.X p) :
    (pointCycleProgram p cl).birth () (Finsupp.single x (1 : ℚ)) ≠ 0 := by
  rw [pointCycleProgram_birth, ← realize_unit_integralCycle]
  exact bornIntegralCycle_ne_zero V p x

/-! ## §3 The born class map: the fundamental class BORN from its letters -/

/-- **THE BORN CLASS MAP AT ARBITRARY V.**  Given the birth letters `ℓ`
(one honest cohomology class per genuine codimension-`p` point), the
ℚ-linear fundamental-class map BORN from them: every cycle is read through
its exact compact presentation — the corpus's own cycle/presentation linear
equivalence (`compactCyclePresentationLinearEquiv`,
`GSTClassicalHodgePointKernelOperatorLift.lean:136-143`, the presentation
roundtrip `GSTClassicalHodgeCompactPresentationRoundtrip.lean:43-48`) — and
realized as the finite combination of its letters.  The construction debt
at weight `p` is EXACTLY the letters (the gate's §2 determination theorem);
this map is what the letters assemble into. -/
noncomputable def bornCycleClass (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p)) :
    codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology A (2 * p) := by
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  exact (Finsupp.linearCombination ℚ ℓ).comp
    (compactCyclePresentationLinearEquiv V.X p).symm.toLinearMap

/-- **THE ATOM LAW.**  The born class of a unit point cycle IS its letter:
the presentation of a unit point cycle is the unit packet
(`presentationOfNativeCycle_point`,
`GSTCompactNativeCyclePresentation.lean:61-78`), and the combination of a
unit packet is the letter (`Finsupp.linearCombination_single`).  The
fundamental class of each irreducible codimension-`p` subvariety is its
own born letter, read by the map. -/
theorem bornCycleClass_pointCycle (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) :
    bornCycleClass V A p ℓ (codimensionPointCycle V.X p x) = ℓ x := by
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  have h1 : bornCycleClass V A p ℓ (codimensionPointCycle V.X p x) =
      (Finsupp.linearCombination ℚ ℓ)
        ((compactCyclePresentationLinearEquiv V.X p).symm
          (codimensionPointCycle V.X p x)) := rfl
  rw [h1, compactCyclePresentationLinearEquiv_symm_apply,
    presentationOfNativeCycle_point, Finsupp.linearCombination_single, one_smul]

/-- **THE SEED NONVANISHING TRANSFER.**  The born class of a unit point
cycle is nonzero exactly when its letter is: the gate's `point_ne_zero`
field at weight `p` reduces to the letters' nonvanishing, letter by
letter. -/
theorem bornCycleClass_pointCycle_ne_zero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) (hℓ : ℓ x ≠ 0) :
    bornCycleClass V A p ℓ (codimensionPointCycle V.X p x) ≠ 0 := by
  rw [bornCycleClass_pointCycle]
  exact hℓ

/-- **THE DETERMINATION LAW.**  Any ℚ-linear class map that agrees with the
letters on every unit point cycle IS the born map — the gate's own §2
point-cycle determination theorem (`cycleClass_eq_of_pointCycle_agree`,
`GSTG0CArbitraryWorld.lean:347-366`), consumed green.  The born map is
therefore not a choice: it is THE fundamental-class map carried by the
letters. -/
theorem bornCycleClass_eq_of_letters (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (cl : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology A (2 * p))
    (h : ∀ x : CodimensionPoint V.X p,
      cl (codimensionPointCycle V.X p x) = ℓ x) :
    cl = bornCycleClass V A p ℓ := by
  refine cycleClass_eq_of_pointCycle_agree V p cl (bornCycleClass V A p ℓ) ?_
  intro x
  rw [h x, bornCycleClass_pointCycle]

/-! ## §4 The two-sided born schedule: the D-fold square at the born map -/

/-- **THE TWO-SIDED BORN SCHEDULE.**  The substrate's point-cycle program at
the born class map of §3: native side the unit point cycles, betti side
their born classes.  With zero folds every wave IS the birth — the minted
birth schedule of the twin C01 (`GSTFundamentalClassAboveWeightZero.lean:
256-270`), now at arbitrary `V` and the BORN class map. -/
noncomputable def bornProgram (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p)) :
    GSTPersistentDFold.Program (CodimensionPoint V.X p) Unit
      (codimensionCycles V.X p) (RationalSingularCohomology A (2 * p))
      (bornCycleClass V A p ℓ) :=
  pointCycleProgram p (bornCycleClass V A p ℓ)

/-- **THE NATIVE LETTER OF THE SCHEDULE IS THE UNIT POINT CYCLE.** -/
theorem bornProgram_birth (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) :
    (bornProgram V A p ℓ).birth () (Finsupp.single x (1 : ℚ)) =
      codimensionPointCycle V.X p x :=
  pointCycleProgram_birth p (bornCycleClass V A p ℓ) x

/-- **THE NATIVE LETTER IS NONZERO** — the integral mint of §1, at the born
schedule. -/
theorem bornProgram_birth_ne_zero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) :
    (bornProgram V A p ℓ).birth () (Finsupp.single x (1 : ℚ)) ≠ 0 :=
  pointCycleProgram_birth_ne_zero p (bornCycleClass V A p ℓ) x

/-- **THE BETTI BIRTH READS THE LETTER.**  The class-side birth of the
schedule (`bettiBirth = cl ∘ birth`, `GSTPersistentDFoldCore.lean:64-65`)
of the unit packet at a point IS the point's letter — the weight-`2p`
class BORN on the betti side of the minted schedule. -/
theorem bornProgram_bettiBirth_letter (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) :
    (bornProgram V A p ℓ).bettiBirth () (Finsupp.single x (1 : ℚ)) = ℓ x := by
  show bornCycleClass V A p ℓ
      ((bornProgram V A p ℓ).birth () (Finsupp.single x (1 : ℚ))) = ℓ x
  rw [bornProgram_birth]
  exact bornCycleClass_pointCycle V A p ℓ x

/-- **THE BIRTH SCHEDULE SQUARE — ONE STEP.**  The owner's D-fold square at
the born schedule: the native step on the point cycles and the betti step
on their born classes SQUARE (`step_square`,
`GSTPersistentDFoldCore.lean:79-81`) — the minted birth schedule COMMUTES
with taking born classes, wave by wave. -/
theorem bornProgram_stepSquare (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (s : GSTPersistentDFold.Sigma (CodimensionPoint V.X p)) :
    (bornProgram V A p ℓ).classState
        ((bornProgram V A p ℓ).nativeStep () (s, 0, 0)) =
      (bornProgram V A p ℓ).bettiStep ()
        ((bornProgram V A p ℓ).classState (s, 0, 0)) :=
  (bornProgram V A p ℓ).step_square () (s, 0, 0)

/-- **THE BIRTH SCHEDULE SQUARE — THE WHOLE RUN.**  The `n`-step D-fold run
on the point cycles and the `n`-step run on their born classes SQUARE at
every depth (`run_square`, `GSTPersistentDFoldCore.lean:168-174`). -/
theorem bornProgram_runSquare (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (s : GSTPersistentDFold.Sigma (CodimensionPoint V.X p)) (n : ℕ) :
    (bornProgram V A p ℓ).classState
        ((bornProgram V A p ℓ).nativeRun (fun _ => ()) (s, 0, 0) n) =
      (bornProgram V A p ℓ).bettiRun (fun _ => ())
        ((bornProgram V A p ℓ).classState (s, 0, 0)) n :=
  (bornProgram V A p ℓ).run_square (fun _ => ()) (s, 0, 0) n

/-- **THE DEPTH-ONE PRODUCED-CYCLE LATTICE READS THE BORN CYCLE.** -/
theorem bornProgram_response_one (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) :
    ((bornProgram V A p ℓ).response (fun _ => ()) 1).2
        (Finsupp.single x (1 : ℚ)) =
      codimensionPointCycle V.X p x := by
  rw [response_one_birth]
  exact bornProgram_birth V A p ℓ x

/-- **THE PRODUCED-CYCLE LATTICE IS NONZERO AT EVERY LETTER.** -/
theorem bornProgram_response_ne_zero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) :
    ((bornProgram V A p ℓ).response (fun _ => ()) 1).2
        (Finsupp.single x (1 : ℚ)) ≠ 0 := by
  rw [bornProgram_response_one]
  exact codimensionPointCycle_ne_zero x

/-- **THE PRODUCED-CLASS LATTICE READS THE LETTER.**  The corpus's own
`responseClass` operator (`GSTPersistentDFoldCore.lean:228-230`) at depth
one reads the born class of the produced cycle — the letter, by the atom
law: the weight-`2p` fundamental class as the schedule's produced-CLASS
lattice value. -/
theorem bornProgram_responseClass_one (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (ℓ : CodimensionPoint V.X p → RationalSingularCohomology A (2 * p))
    (x : CodimensionPoint V.X p) :
    (bornProgram V A p ℓ).responseClass (fun _ => ()) 1
        (Finsupp.single x (1 : ℚ)) = ℓ x := by
  show bornCycleClass V A p ℓ
      (((bornProgram V A p ℓ).response (fun _ => ()) 1).2
        (Finsupp.single x (1 : ℚ))) = ℓ x
  rw [bornProgram_response_one]
  exact bornCycleClass_pointCycle V A p ℓ x

/-! ## §5 The component seed: the constructed weight-`0` anchor -/

/-- **THE CONSTRUCTED COMPONENT SEED.**  The weight-`0` class of a
component's unit cycle, as constructed at EVERY `V`, EVERY `A` by the
gate's §1 augmentation (`arbitraryCycleClassZero`,
`GSTG0CArbitraryWorld.lean:144-148`): the constant function of the cycle's
mass, read through the unconditional H⁰ machine.  The D-fold channels of
§6 mint the weight-`2p` letters FROM THESE SEEDS — the fundamental class
above weight 0 is born at the components' own constructed classes. -/
noncomputable def componentSeedClass (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (η : CodimensionPoint V.X 0) :
    RationalSingularCohomology A 0 :=
  arbitraryCycleClassZero V A (codimensionPointCycle V.X 0 η)

/-- **EVERY COMPONENT'S CONSTRUCTED SEED IS NONZERO** (NEW green mint, at
every carrier with a nonempty analytification): the augmentation reads the
unit component cycle's mass — exactly `1` (`nativeCycleMass_point`,
`GSTClassicalHodgeNativeCycleCosmicShadow.lean:82-87`) — as a constant
function (`arbitraryCycleClassZero_read`, `:154-158`), and the H⁰ machine
is injective, so the class cannot vanish at a component point.  The
weight-`0` row of the gate's seed nonvanishing, at arbitrary `V`, green. -/
theorem componentSeedClass_ne_zero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (hne : Nonempty ↥A.space)
    (η : CodimensionPoint V.X 0) :
    componentSeedClass V A η ≠ 0 := by
  intro h0
  have hz : componentCohomologyZeroEquiv A
      (arbitraryCycleClassZero V A (codimensionPointCycle V.X 0 η)) = 0 := by
    show componentCohomologyZeroEquiv A (componentSeedClass V A η) = 0
    rw [h0, map_zero]
  rw [arbitraryCycleClassZero_read] at hz
  obtain ⟨pt⟩ := hne
  have hval : nativeCycleMass V 0 (codimensionPointCycle V.X 0 η) = 0 := by
    have hfun := congrFun hz (ZerothHomotopy.mk pt)
    simpa using hfun
  rw [nativeCycleMass_point] at hval
  exact one_ne_zero hval

/-- **THE HONEST COLLAPSE RECEIPT.**  The constructed weight-`0` seeds of
DISTINCT components are EQUAL — the augmentation assigns one class to
every unit component cycle (the gate's
`augmentation_collapses_component_classes`,
`GSTG0CArbitraryWorld.lean:328-333`).  The seed side therefore carries no
separating information above weight `0`: ALL the separating work of the
fundamental classes at weights `p ≥ 1` lives in the D-fold channels —
the honest receipt of why §6's channels are per-point, not per-component. -/
theorem componentSeedClass_collapses (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (x y : CodimensionPoint V.X 0) :
    componentSeedClass V A x = componentSeedClass V A y := by
  show arbitraryCycleClassZero V A (codimensionPointCycle V.X 0 x) =
    arbitraryCycleClassZero V A (codimensionPointCycle V.X 0 y)
  exact augmentation_collapses_component_classes V A x y

/-! ## §6 The D-fold birth data at the components — THE NAMED SEAM -/

/-- **THE D-FOLD BIRTH DATA AT THE COMPONENTS** (the named seam of the
arbitrary-V fundamental class above weight zero).  For each genuine
codimension-`p` point: the BIRTH COMPONENT (the component's address at
which the point's class is born), the D-fold CHANNEL — a linear fold
operator from the constructed weight-`0` component classes to the
weight-`2p` slot (the depth-`p` betti-side response of the owner's
schedule; the depth-one form is the twin C01's
`componentBirth_bettiBirth`, `GSTFundamentalClassAboveWeightZero.lean:
327-338`) — and THE MINTING LAW: every channel MINTS a NONZERO class from
its component's CONSTRUCTED seed.

GRADE: this structure is the entire classical residue of the weight-`p ≥ 1`
gate at `V`, carried openly, in the owner's own birth language (LAW 6).
ROUTE: the classical orientation theorem — for each irreducible
codimension-`p` subvariety (the closure of the point `x`), its fundamental
class, born from the component by `p` iterated divisor Gysin maps; the
Gysin maps are linear degree-raising channels, the seed is the component's
fundamental class, and the minting law is the class's nonvanishing (the
local orientation at a smooth point).  ALTERNATIVE per-world manufacture:
at the three model worlds the twin C01's honest datum supplies the letters'
nonvanishing outright (`lineWorldFundamentalClassRecord`, the twin's §3),
and the interface there is ALREADY discharged by the twin's own rows
(`worldG0CInterfaceOfRecord`, the twin's §4) — so this seam names NO new
residue at those worlds; the channel dress there routes through the H⁰
machine's separating reads composed with the honest point-class letters.
NOTE: by the collapse receipt of §5 the constructed seeds of all
components are EQUAL, so the minting law's content is the channels'
nonvanishing on the (common) constructed seed; the ADDRESS field carries
the component structure for the honest weight-`0` slot consumers (the
twin's component-indicator records), where the seeds separate. -/
structure DFoldComponentBirthData (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) where
  /-- The birth component of each codimension-`p` point. -/
  address : CodimensionPoint V.X p → CodimensionPoint V.X 0
  /-- The point's D-fold channel: the linear fold operator from the
  constructed weight-`0` component classes to the weight-`2p` slot. -/
  channel : CodimensionPoint V.X p →
    (RationalSingularCohomology A 0 →ₗ[ℚ] RationalSingularCohomology A (2 * p))
  /-- THE MINTING LAW: every channel mints a nonzero class from its
  component's constructed weight-`0` seed. -/
  mints : ∀ x : CodimensionPoint V.X p,
    channel x (componentSeedClass V A (address x)) ≠ 0

/-- **THE BORN LETTER.**  The weight-`2p` class born at the component
through the point's D-fold channel: the channel applied to the component's
constructed seed. -/
noncomputable def bornLetter (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (data : DFoldComponentBirthData V A p) (x : CodimensionPoint V.X p) :
    RationalSingularCohomology A (2 * p) :=
  data.channel x (componentSeedClass V A (data.address x))

/-- **THE BORN LETTER, UNFOLDED** — the twin's `responseClass_apply` receipt
idiom (`GSTFundamentalClassAboveWeightZero.lean:423-433`): the born letter IS
the channel's value at the component's constructed seed, by `rfl`.  Every
born receipt below closes through this equation, syntactically. -/
theorem bornLetter_apply (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (data : DFoldComponentBirthData V A p) (x : CodimensionPoint V.X p) :
    bornLetter V A p data x =
      data.channel x (componentSeedClass V A (data.address x)) :=
  rfl

/-- **THE BORN LETTER IS NONZERO** — the minting law, read at the born
letter. -/
theorem bornLetter_ne_zero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (data : DFoldComponentBirthData V A p) (x : CodimensionPoint V.X p) :
    bornLetter V A p data x ≠ 0 :=
  data.mints x

/-! ## §7 The arbitrary-V assembly: the gate's own field shapes at every V -/

/-- **THE ARBITRARY-V WORLD FUNDAMENTAL-CLASS RECORD — the twin C01's record
at EVERY `V`, the weight-`p ≥ 1` slots BORN AT THE COMPONENTS.**  Weight
`0`: the CONSTRUCTED augmentation (W3-B §1), whose seed nonvanishing is
the green mint of §5.  Weights `p + 1`: the BORN class maps of §3 at the
born letters of §6 — the seed nonvanishing the minting law, letter by
letter.  The twin's record shape
(`GSTFundamentalClassAboveWeightZero.lean:524-533`), at the gate's own
unconditional G0-A product, with no seam, no transport, no cast: the
record's analytification IS the gate's. -/
noncomputable def arbitraryWorldFundamentalClassRecord
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1)) :
    GSTFundamentalClassAboveWeightZero.WorldFundamentalClassRecord V where
  analytification := g0A_analytification_unconditional V
  fundamentalClass := fun p =>
    match p with
    | 0 => arbitraryCycleClassZero V (g0A_analytification_unconditional V)
    | (q + 1) => bornCycleClass V (g0A_analytification_unconditional V) (q + 1)
        (bornLetter V (g0A_analytification_unconditional V) (q + 1) (birth q))
  point_ne_zero := by
    intro p
    match p with
    | 0 =>
      intro x
      exact componentSeedClass_ne_zero V (g0A_analytification_unconditional V) hne x
    | (q + 1) =>
      intro x
      exact bornCycleClass_pointCycle_ne_zero V (g0A_analytification_unconditional V)
        (q + 1) (bornLetter V (g0A_analytification_unconditional V) (q + 1) (birth q)) x
        (bornLetter_ne_zero V (g0A_analytification_unconditional V) (q + 1)
          (birth q) x)

/-- Field receipt: the record's analytification is the gate's product
(definitional). -/
theorem arbitraryWorldFundamentalClassRecord_analytification
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1)) :
    (arbitraryWorldFundamentalClassRecord V hne birth).analytification =
      g0A_analytification_unconditional V :=
  rfl

/-- Field receipt: the record's weight-`0` slot is the constructed
augmentation (definitional). -/
theorem arbitraryWorldFundamentalClassRecord_zero
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1)) :
    (arbitraryWorldFundamentalClassRecord V hne birth).fundamentalClass 0 =
      arbitraryCycleClassZero V (g0A_analytification_unconditional V) :=
  rfl

/-- Field receipt: the record's weight-`q+1` slot is the BORN class map at
the born letters (definitional). -/
theorem arbitraryWorldFundamentalClassRecord_succ
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1))
    (q : ℕ) :
    (arbitraryWorldFundamentalClassRecord V hne birth).fundamentalClass (q + 1) =
      bornCycleClass V (g0A_analytification_unconditional V) (q + 1)
        (bornLetter V (g0A_analytification_unconditional V) (q + 1) (birth q)) :=
  rfl

/-- **THE ARBITRARY-V G0-C INTERFACE — THE GATE'S OWN FOUR FIELDS AT EVERY
`V`, THE WEIGHT-`p ≥ 1` SLOTS BORN AT THE COMPONENTS.**  The twin's
interface shape (`GSTFundamentalClassAboveWeightZero.lean:875-892` — the
exact field shape of `ArbitraryFundamentalClassData` with the `∀ V`
quantifier fixed to one world), assembled at the gate's own G0-A product
from the record above:

* the weight-`0` slot IS the constructed augmentation, so the CONNECTED
  AUGMENTATION PIN holds DEFINITIONALLY (`rfl`, at every connected
  carrier) — an improvement over the twin's named pin: the birth route
  PINS weight `0` by construction;
* the UNIT-READING pin is the ONE named input (`hunit` — the classical
  one-component law at the carrier; route: a nonempty connected smooth
  carrier has one irreducible component, so the fundamental cycle's mass
  — the component count (`arbitraryFundamentalMass_eq_card`, the gate's
  `:175-177`) — is `1`);
* every weight-`p+1` slot is the BORN map, its seed nonvanishing the
  minting law.
* `hne` — the carrier's honest analytification is nonempty (the
  honest-points nonempty bridge; route: a nonempty smooth projective
  carrier over ℂ carries a complex point — a closed point of a
  positive-dimensional carrier, an Artinian ℂ-algebra's residue point at
  dimension zero), consumed by the green weight-`0` seed mint of §5.

THE FUNDAMENTAL CLASS ABOVE WEIGHT ZERO, BORN AT THE COMPONENTS, IN THE
GATE'S OWN FIELD SHAPE, AT EVERY SMOOTH PROJECTIVE COMPLEX SCHEME. -/
noncomputable def arbitraryWorldG0CInterface
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1))
    (hunit : componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
        (arbitraryCycleClassZero V (g0A_analytification_unconditional V)
          (codimensionZeroFundamentalCycle V)) = fun _ => 1) :
    GSTFundamentalClassAboveWeightZero.WorldG0CFundamentalInterface V where
  fundamentalClass :=
    (arbitraryWorldFundamentalClassRecord V hne birth).fundamentalClass
  connected_augmentation := fun _ => rfl
  fundamental_reads_unit := hunit
  point_ne_zero :=
    (arbitraryWorldFundamentalClassRecord V hne birth).point_ne_zero

/-- Field receipt: the interface's weight-`0` slot is the constructed
augmentation (definitional). -/
theorem arbitraryWorldG0CInterface_zero
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1))
    (hunit : componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
        (arbitraryCycleClassZero V (g0A_analytification_unconditional V)
          (codimensionZeroFundamentalCycle V)) = fun _ => 1) :
    (arbitraryWorldG0CInterface V hne birth hunit).fundamentalClass 0 =
      arbitraryCycleClassZero V (g0A_analytification_unconditional V) :=
  rfl

/-- **THE CONNECTED AUGMENTATION PIN HOLDS BY CONSTRUCTION.**  The
interface's pin field, discharged at every connected carrier: the
weight-`0` slot IS the constructed augmentation — `rfl`, not a named
input.  The birth route's green weight-`0` row at arbitrary `V`. -/
theorem arbitraryWorldG0CInterface_augmentation_pin
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1))
    (hunit : componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
        (arbitraryCycleClassZero V (g0A_analytification_unconditional V)
          (codimensionZeroFundamentalCycle V)) = fun _ => 1)
    (hsub : Subsingleton
      (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    (arbitraryWorldG0CInterface V hne birth hunit).fundamentalClass 0 =
      arbitraryCycleClassZero V (g0A_analytification_unconditional V) :=
  (arbitraryWorldG0CInterface V hne birth hunit).connected_augmentation hsub

/-- **THE BORN RECEIPT — THE CROWN ROW OF M1, AT ARBITRARY V.**  The
interface's weight-`q+1` class of the unit point cycle at `x` IS the class
BORN AT THE COMPONENT through the point's D-fold channel from the
component's constructed weight-`0` seed: the fundamental class above
weight zero, born at the components, read in the gate's own field shape. -/
theorem arbitraryWorldG0CInterface_weight_succ_born
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (birth : ∀ p : ℕ,
      DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1))
    (hunit : componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
        (arbitraryCycleClassZero V (g0A_analytification_unconditional V)
          (codimensionZeroFundamentalCycle V)) = fun _ => 1)
    (q : ℕ) (x : CodimensionPoint V.X (q + 1)) :
    (arbitraryWorldG0CInterface V hne birth hunit).fundamentalClass (q + 1)
        (codimensionPointCycle V.X (q + 1) x) =
      (birth q).channel x (componentSeedClass V
        (g0A_analytification_unconditional V) ((birth q).address x)) := by
  show bornCycleClass V (g0A_analytification_unconditional V) (q + 1)
      (bornLetter V (g0A_analytification_unconditional V) (q + 1) (birth q))
      (codimensionPointCycle V.X (q + 1) x) = _
  rw [bornCycleClass_pointCycle, bornLetter_apply]

/-! ## §8 The full gate term: the entire arbitrary-V debt, packaged -/

/-- **THE ARBITRARY-V FUNDAMENTAL-CLASS BIRTH SUPPLY** — the named seam
bundle from which the gate's entire debt is CONSTRUCTED:

* `zeroSlot` — the weight-`0` class map at every `V`, on the gate's honest
  analytification.  ROUTE: at connected carriers take the constructed
  augmentation (then `hpin` is definitional and `zero_ne` is the green
  mint of §5 under the honest-points nonempty bridge); at disconnected
  carriers this is the ledger's FACE 2 residue (the weight-`0` DISCONNECTED
  column — the component-separated indicator maps, the twin's
  `honestCycleClassZero` design), named here, routed there;
* `hpin` — the connected-carrier augmentation pin at every `V`;
* `hunit` — the unit-reading pin at every `V` (the classical one-component
  law read on the fundamental component cycle);
* `zero_ne` — the weight-`0` seed nonvanishing at every `V`;
* `birth` — the D-fold birth data at the components, every `V`, every
  positive weight (§6's seam: the minting-law residue).

Everything else in the gate is machinery this module constructs. -/
structure ArbitraryFundamentalClassBirthSupply where
  /-- The weight-`0` class map at every carrier, on the honest
  analytification. -/
  zeroSlot : ∀ (V : SmoothProjectiveComplexScheme),
    codimensionCycles V.X 0 →ₗ[ℚ]
      RationalSingularCohomology (g0A_analytification_unconditional V) 0
  /-- At every connected honest carrier the weight-`0` slot is the
  constructed augmentation. -/
  hpin : ∀ (V : SmoothProjectiveComplexScheme),
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) →
      zeroSlot V = arbitraryCycleClassZero V (g0A_analytification_unconditional V)
  /-- The fundamental component cycle reads as the unit on every carrier. -/
  hunit : ∀ (V : SmoothProjectiveComplexScheme),
    componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
      (zeroSlot V (codimensionZeroFundamentalCycle V)) = fun _ => 1
  /-- The weight-`0` seed nonvanishing at every carrier. -/
  zero_ne : ∀ (V : SmoothProjectiveComplexScheme)
    (x : CodimensionPoint V.X 0),
    zeroSlot V (codimensionPointCycle V.X 0 x) ≠ 0
  /-- The D-fold birth data at the components, every carrier, every
  positive weight. -/
  birth : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
    DFoldComponentBirthData V (g0A_analytification_unconditional V) (p + 1)

/-- **THE M1 NAMED GATE, CLOSED FROM THE BIRTH SUPPLY.**  From the seam
bundle above, a FULL `ArbitraryFundamentalClassData`
(`GSTG0CArbitraryWorld.lean:396-414`): the weight-`0` slot the supply's,
the connected pin and the unit pin the supply's, the seed nonvanishing at
weight `0` the supply's — and EVERY weight-`p+1` slot the BORN class map
at the BORN LETTERS, with the seed nonvanishing the MINTING LAW.  The
weight-`p ≥ 1` construction debt of M1 is thereby reduced, wholesale, to
the owner's D-fold birth data at the components.  The gate's own §4
machinery (C-0 from the pin, the record packaging, the ℙⁿ restriction)
fires from this term unchanged. -/
noncomputable def arbitraryFundamentalClassData_of_supply
    (S : ArbitraryFundamentalClassBirthSupply) :
    GSTG0CArbitraryWorld.ArbitraryFundamentalClassData where
  fundamentalClass V p :=
    match p with
    | 0 => S.zeroSlot V
    | (q + 1) => bornCycleClass V (g0A_analytification_unconditional V) (q + 1)
        (bornLetter V (g0A_analytification_unconditional V) (q + 1) (S.birth V q))
  connected_augmentation V hsub := S.hpin V hsub
  fundamental_reads_unit V := S.hunit V
  point_ne_zero := by
    intro V p
    match p with
    | 0 =>
      intro x
      exact S.zero_ne V x
    | (q + 1) =>
      intro x
      exact bornCycleClass_pointCycle_ne_zero V
        (g0A_analytification_unconditional V) (q + 1)
        (bornLetter V (g0A_analytification_unconditional V) (q + 1) (S.birth V q)) x
        (bornLetter_ne_zero V (g0A_analytification_unconditional V) (q + 1)
          (S.birth V q) x)

/-- Field receipt: the gate term's weight-`0` slot is the supply's
(definitional). -/
theorem arbitraryFundamentalClassData_of_supply_zero
    (S : ArbitraryFundamentalClassBirthSupply)
    (V : SmoothProjectiveComplexScheme) :
    (arbitraryFundamentalClassData_of_supply S).fundamentalClass V 0 =
      S.zeroSlot V :=
  rfl

/-- Field receipt: the gate term's weight-`q+1` slot is the BORN class map
at the born letters (definitional). -/
theorem arbitraryFundamentalClassData_of_supply_succ
    (S : ArbitraryFundamentalClassBirthSupply)
    (V : SmoothProjectiveComplexScheme) (q : ℕ) :
    (arbitraryFundamentalClassData_of_supply S).fundamentalClass V (q + 1) =
      bornCycleClass V (g0A_analytification_unconditional V) (q + 1)
        (bornLetter V (g0A_analytification_unconditional V) (q + 1)
          (S.birth V q)) :=
  rfl

/-- **THE BORN RECEIPT AT THE GATE.**  The gate term's weight-`q+1` class
of the unit point cycle at `x` is the class BORN AT THE COMPONENT through
the point's D-fold channel from the component's constructed seed — M1's
open core, born at the components, inside the gate's own field shape. -/
theorem arbitraryFundamentalClassData_of_supply_weight_born
    (S : ArbitraryFundamentalClassBirthSupply)
    (V : SmoothProjectiveComplexScheme) (q : ℕ)
    (x : CodimensionPoint V.X (q + 1)) :
    (arbitraryFundamentalClassData_of_supply S).fundamentalClass V (q + 1)
        (codimensionPointCycle V.X (q + 1) x) =
      (S.birth V q).channel x (componentSeedClass V
        (g0A_analytification_unconditional V) ((S.birth V q).address x)) := by
  show bornCycleClass V (g0A_analytification_unconditional V) (q + 1)
      (bornLetter V (g0A_analytification_unconditional V) (q + 1) (S.birth V q))
      (codimensionPointCycle V.X (q + 1) x) = _
  rw [bornCycleClass_pointCycle, bornLetter_apply]

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check birth_single
#check nativeStep_terminal_birth
#check response_one_birth
#check realize_unit_integralCycle
#check bornIntegralCycle_ne_zero
#check bornIntegralCycle_coeff
#check bornIntegralCycle_ne
#check pointCycleProgram
#check pointCycleProgram_birth
#check pointCycleProgram_response
#check pointCycleProgram_birth_ne_zero
#check bornCycleClass
#check bornCycleClass_pointCycle
#check bornCycleClass_pointCycle_ne_zero
#check bornCycleClass_eq_of_letters
#check bornProgram
#check bornProgram_birth
#check bornProgram_birth_ne_zero
#check bornProgram_bettiBirth_letter
#check bornProgram_stepSquare
#check bornProgram_runSquare
#check bornProgram_response_one
#check bornProgram_response_ne_zero
#check bornProgram_responseClass_one
#check componentSeedClass
#check componentSeedClass_ne_zero
#check componentSeedClass_collapses
#check DFoldComponentBirthData
#check bornLetter
#check bornLetter_apply
#check bornLetter_ne_zero
#check arbitraryWorldFundamentalClassRecord
#check arbitraryWorldFundamentalClassRecord_analytification
#check arbitraryWorldFundamentalClassRecord_zero
#check arbitraryWorldFundamentalClassRecord_succ
#check arbitraryWorldG0CInterface
#check arbitraryWorldG0CInterface_zero
#check arbitraryWorldG0CInterface_augmentation_pin
#check arbitraryWorldG0CInterface_weight_succ_born
#check ArbitraryFundamentalClassBirthSupply
#check arbitraryFundamentalClassData_of_supply
#check arbitraryFundamentalClassData_of_supply_zero
#check arbitraryFundamentalClassData_of_supply_succ
#check arbitraryFundamentalClassData_of_supply_weight_born
-- the gate and twin lineage, checked side by side:
#check GSTG0CArbitraryWorld.ArbitraryFundamentalClassData
#check GSTG0CArbitraryWorld.fundamental_ne_zero_of_mass
#check GSTG0CArbitraryWorld.cycleClass_eq_of_pointCycle_agree
#check GSTFundamentalClassAboveWeightZero.WorldFundamentalClassRecord
#check GSTFundamentalClassAboveWeightZero.WorldG0CFundamentalInterface
#check GSTFundamentalClassAboveWeightZero.WorldG0CFundamentalInterface.ofGate
#check GSTBirthFiltrationExact.realize_injective
#check GSTBirthFiltrationExact.realize_coeff
#check GSTRecursiveDFoldSource.every_step_mints_a_cycle

#print axioms birth_single
#print axioms nativeStep_terminal_birth
#print axioms response_one_birth
#print axioms realize_unit_integralCycle
#print axioms bornIntegralCycle_ne_zero
#print axioms bornIntegralCycle_coeff
#print axioms bornIntegralCycle_ne
#print axioms pointCycleProgram
#print axioms pointCycleProgram_birth
#print axioms pointCycleProgram_response
#print axioms pointCycleProgram_birth_ne_zero
#print axioms bornCycleClass
#print axioms bornCycleClass_pointCycle
#print axioms bornCycleClass_pointCycle_ne_zero
#print axioms bornCycleClass_eq_of_letters
#print axioms bornProgram
#print axioms bornProgram_birth
#print axioms bornProgram_birth_ne_zero
#print axioms bornProgram_bettiBirth_letter
#print axioms bornProgram_stepSquare
#print axioms bornProgram_runSquare
#print axioms bornProgram_response_one
#print axioms bornProgram_response_ne_zero
#print axioms bornProgram_responseClass_one
#print axioms componentSeedClass
#print axioms componentSeedClass_ne_zero
#print axioms componentSeedClass_collapses
#print axioms bornLetter
#print axioms bornLetter_apply
#print axioms bornLetter_ne_zero
#print axioms arbitraryWorldFundamentalClassRecord
#print axioms arbitraryWorldFundamentalClassRecord_analytification
#print axioms arbitraryWorldFundamentalClassRecord_zero
#print axioms arbitraryWorldFundamentalClassRecord_succ
#print axioms arbitraryWorldG0CInterface
#print axioms arbitraryWorldG0CInterface_zero
#print axioms arbitraryWorldG0CInterface_augmentation_pin
#print axioms arbitraryWorldG0CInterface_weight_succ_born
#print axioms arbitraryFundamentalClassData_of_supply
#print axioms arbitraryFundamentalClassData_of_supply_zero
#print axioms arbitraryFundamentalClassData_of_supply_succ
#print axioms arbitraryFundamentalClassData_of_supply_weight_born

end GSTFundamentalClassWeightOne

end -- noncomputable section

/-!
MODULE STATUS (R9-V10 — the fundamental class above weight 0 at arbitrary V,
born at the components).

CONSTRUCTED, UNCONDITIONAL: the D-fold birth engine (§0 — the substrate's
three generic lemmas, re-minted); the integral birth face at arbitrary `V`
(§1 — the born native letter is the integral realization of the unit
packet; nonzero through the wave-27-verified reflection receipt
`realize_injective`; the coefficient law through `realize_coeff`; the
faithfulness receipt); the point-cycle birth program with the new minting
receipt (§2); the BORN CLASS MAP (§3 — the atom law, the seed-nonvanishing
transfer, the determination law through the gate's own §2 theorem); the
two-sided born schedule (§4 — the betti birth reads the letter; the
schedule squares at one step and the whole run; the depth-one
produced-cycle and produced-class lattice reads); the component seed with
its green nonvanishing mint and the honest collapse receipt (§5).

CONSTRUCTED FROM THE NAMED SEAMS: the arbitrary-V world record and the
arbitrary-V G0-C interface (§7 — the gate's own four fields at every `V`,
the connected augmentation pin DEFINITIONAL, the weight-`p+1` slots born,
nonvanishing intact), and the FULL GATE TERM from the birth supply (§8 —
`ArbitraryFundamentalClassData` from the seam bundle: the weight-`0`
disconnected-column residue plus the D-fold birth data plus the two
weight-`0` pins).

GATED (named, routed): the minting law of the D-fold birth data (§6 — the
orientation/Gysin residue in the owner's channel dress; the letters'
nonvanishing is green at the three model worlds via the twin C01's rows,
which already discharge the interface there); the unit-reading pin
`hunit` (the classical one-component law); the supply's weight-`0`
disconnected-column fields (the ledger's FACE 2).  The honest-points
nonempty bridge (`Nonempty V.X → Nonempty ↥(g0A …).space`) is consumed at
the interface level as the explicit `hne` hypothesis, route: the honest
analytification of a nonempty carrier is nonempty (a closed point of a
positive-dimensional smooth projective carrier carries a complex point;
a zero-dimensional carrier is Artinian over ℂ, with complex points).

NOT CLAIMED: any existence theorem for the birth data at an off-world (the
seam is the named classical residue); any Hodge statement at any chart; any
surjectivity of any class map; any multi-fold depth beyond the depth-one
response reads (V11's war — the recursive D-fold source lineage at depth
`p`); any weight-`0` disconnected-column construction.

Expected basis of every receipt above: `[propext, Classical.choice,
Quot.sound]`.
-/
