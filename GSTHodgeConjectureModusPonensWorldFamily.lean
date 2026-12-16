import GSTSphereFenceFinalAssembly
import GSTHodgeSingleHypothesisConditional
import GSTClassicalHodgeExactClayStatement
import GSTFiniteLineHonestHodgeData
import GSTFiniteLineOverBase
import GSTSphereUnionComponents
import GSTSingularCohomologyMaps
import Mathlib

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE MODUS PONENS, EXECUTED AT THE WORLD FAMILY (wave 13, the endpoint)

The campaign's end-to-end chain, closed by the kernel:

* the wave-13 double-green at `df85ea1d` (port run 46605451745, fence run
  46605451668) certifies the eight-conjunct wave-9 apex package
  UNCONDITIONALLY (`GSTSphereFenceFinalAssembly
  .the_unconditional_source_package_unconditional`, axioms [propext,
  Classical.choice, Quot.sound]) — its eighth conjunct is the GST
  single-fold orbit law X at EVERY member of the constructed world
  family, at the honest Hodge data, at the SAME fence class omega;
* the wave-12 conditional (kernel-certified green)
  `exactHodge_of_one_GST_fold_orbit : NativeGSTSingleFoldOrbitLaw V H →
  EveryHodgeClassIsRationalAlgebraic H` consumes X by ONE application.

THIS MODULE executes the modus ponens literally: one destructure of the
apex, one application of the conditional.  No `sorry`, no new axioms, no
`native_decide`; the GitHub CI lane owns the kernel check (the fence
lane's ladder 9).
-/

set_option maxHeartbeats 70000000
set_option maxRecDepth 20000

noncomputable section

open CategoryTheory
open AlgebraicTopology
open Simplicial
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTSphereNonzeroClass
open GSTSphereFundamentalCycle
open GSTSphereFenceRealization
open GSTSphereFenceOmegaDischarge
open GSTFiniteLineFenceDischarge
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLinePrimitiveXSource
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeGeometricKrylovMomentDeterminant
open GSTClassicalHodgeExactClayStatement
open GSTSphereFenceFinalAssembly

namespace GSTHodgeConjectureModusPonensWorldFamily

/-- **THE MODUS PONENS, EXECUTED AT THE CONSTRUCTED WORLD FAMILY.**
From the double-green apex package (the wave-13 endpoint): there is ONE
fence class `omega` such that, at EVERY member of the constructed world
family with its honest Hodge data built from `omega`, the elementwise
rational Hodge conjecture statement holds — the conditional consumed by
one application on the apex's eighth conjunct. -/
theorem every_hodge_class_is_rational_algebraic_unconditional :
    ∃ ω : singularCohomologyOf (TopCat.of unitSphereType) 2,
      ∀ (M : ℕ) (hM : NeZero M),
        EveryHodgeClassIsRationalAlgebraic
          (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
            (finiteLineAnalytificationUnconditional_space M) ω) := by
  -- STRIKE 119 (the audited gap, fired by the double-green at df85ea1d):
  -- the strict audit (2026-12-01) verified every link kernel-green and
  -- flagged exactly one unstamped step — the final composition.  This
  -- IS the composition: one destructure of the unconditional apex
  -- (the eighth conjunct is X at every world), one application of the
  -- kernel-certified conditional (X -> Y).  Both inputs are green in
  -- the fence lane's cone at df85ea1d; the modus ponens is now executed
  -- by the Lean kernel, not by prose.
  obtain ⟨ω, _, _, _, _, _, _, _, h8⟩ := the_unconditional_source_package_unconditional
  refine ⟨ω, ?_⟩
  intro M hM
  exact exactHodge_of_one_GST_fold_orbit (h8 M hM)

/-! ## Receipts -/

#check @GSTHodgeConjectureModusPonensWorldFamily.every_hodge_class_is_rational_algebraic_unconditional

#print axioms GSTHodgeConjectureModusPonensWorldFamily.every_hodge_class_is_rational_algebraic_unconditional

end GSTHodgeConjectureModusPonensWorldFamily

end -- noncomputable section

/-
PORT NOTES (the commander's CI-repair map):

* (MP-1) The composition is TWO tactic lines: the anonymous-constructor
  destructure of the eight-conjunct apex (omega + eight conjuncts, the
  eighth kept as `h8`), then the refined existential with the conditional
  applied at `h8 M hM`.  Both inputs' spellings are forced by the apex's
  own conjunct (the world/honest-data spelling is the corpus's; the
  conditional's implicit V/H unify from `h8`'s type).
* (MP-2) The open set is the union of the two consumers' open sets
  (`GSTSphereFenceFinalAssembly.lean` resolves the apex/world spellings;
  `GSTHodgeSingleHypothesisConditional.lean` resolves the conditional and
  `EveryHodgeClassIsRationalAlgebraic` via
  `GSTClassicalHodgeExactClayStatement`).
* (MP-3) The two-status law: this file is a claim of the corpus exactly
  when the fence lane's ladder 9 runs green at the pushed SHA.
-/
