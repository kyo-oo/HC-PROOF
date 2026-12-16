import GSTHodgeConjectureModusPonensWorldFamily
import GSTCompleteSingleFoldOrbitLaw
import GSTUnifiedNativeWorldFamilyLaw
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

# THE GRAND FAMILY CLOSURE (STRIKE 120 — the LAWSYNTH composition capstone)

THE NEW LAW of this module: `the_grand_family_closure_package` — the
campaign's complete end-to-end receipt, welded from the corpus's three
certified endpoint laws into ONE theorem:

* THE CONDITIONAL BRIDGE (kernel-certified, wave-12): for ANY smooth
  projective complex world and ANY Hodge data on it, the owner's single
  GST fold orbit law implies BOTH conjecture forms — every rational
  Hodge class is the class of an actual native codimension-p cycle
  (`exactHodge_of_one_GST_fold_orbit`) and every rational Hodge class
  is a finite rational combination of native cycle classes
  (`finiteRationalCombination_of_one_GST_fold_orbit`);

* THE GST HYPOTHESIS PACKAGE (kernel-certified,
  `gst-complete-single-fold-orbit-law.yml`): the owner's law discharged
  on its complete four-route domain — the infinite unified native
  world family (every (n+1)-point world plus the twelve-point fold
  world), the live-core extension (any world with the two Krylov-cyclic
  live certificates and the stash bigrading), the one-line
  positive-dimensional world (the honest one-sphere shape), and the
  general-M finite-line world at every M ≥ 1 — with the complete
  consequence chain (`the_complete_single_fold_orbit_law_package`);

* THE EXECUTED MODUS PONENS (kernel-certified, fence run 46609250672
  at 7c2b9021): there is ONE fence class omega such that, at EVERY
  member M ≥ 1 of the finite-line world family with its honest Hodge
  data built from omega, the elementwise rational Hodge conjecture
  statement holds (`every_hodge_class_is_rational_algebraic_unconditional`).

THIS MODULE adds NO new mathematics — it adds the UNION: one theorem
whose proof is exactly three component citations.  The conjecture's
reliance on the GST hypothesis is the certified conditional; the GST
hypothesis is certified on its complete four-route domain; the modus
ponens is certified executed.  LAWSYNTH: three certified laws enter,
one closure law exits.

## Honesty ledger

Every component is claimed EXACTLY at its kernel-certified scope: the
conditional at every world; the GST hypothesis at its four-route
domain (the infinite native family, the gated live-core worlds, the
gated one-line and finite-line worlds); the executed closure at the
finite-line world family with the honest data.  No `sorry`, no new
axioms, no `native_decide`.  The GitHub CI lane
`gst-hodge-conjecture-grand-family-closure.yml` owns the kernel check
(the two-status law).
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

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
open GSTHodgeConjectureModusPonensWorldFamily
open GSTCompleteSingleFoldOrbitLaw
open GSTUnifiedNativeWorldFamilyLaw

namespace GSTHodgeConjectureGrandFamilyClosure

/-- **THE GRAND FAMILY CLOSURE PACKAGE.**  The campaign's complete
end-to-end receipt in ONE theorem: the universal conditional bridge
(the GST hypothesis implies both conjecture forms at ANY world), the
GST hypothesis package discharged on its complete four-route domain
with its complete consequence chain, and the executed modus ponens —
ONE fence class omega, every member M ≥ 1 of the finite-line world
family, the elementwise rational Hodge conjecture statement at the
honest data. -/
theorem the_grand_family_closure_package :
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
      NativeGSTSingleFoldOrbitLaw V H →
        EveryHodgeClassIsRationalAlgebraic H ∧
          EveryHodgeClassIsFiniteRationalCombination H) ∧
    NativeGSTCompleteLawDomain ∧
    NativeGSTCompleteConsequence ∧
    Function.Injective (NativeGSTWorld.fin) ∧
    (∃ ω : singularCohomologyOf (TopCat.of unitSphereType) 2,
      ∀ (M : ℕ) (hM : NeZero M),
        EveryHodgeClassIsRationalAlgebraic
          (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
            (finiteLineAnalytificationUnconditional_space M) ω)) :=
  ⟨native_gst_single_fold_orbit_law_complete_consequences.1,
    the_complete_single_fold_orbit_law_package.1,
    the_complete_single_fold_orbit_law_package.2.1,
    the_complete_single_fold_orbit_law_package.2.2,
    every_hodge_class_is_rational_algebraic_unconditional⟩

/-! ## Receipts -/

#check @GSTHodgeConjectureGrandFamilyClosure.the_grand_family_closure_package

#print axioms GSTHodgeConjectureGrandFamilyClosure.the_grand_family_closure_package

end GSTHodgeConjectureGrandFamilyClosure

end -- noncomputable section

/-
PORT NOTES (the commander's CI-repair map):

* (GC-1) The composition is FIVE component citations in one anonymous
  constructor: the conditional-consequence extraction
  (`native_gst_single_fold_orbit_law_complete_consequences.1` — its
  first conjunct IS the universal two-form conditional bridge), the
  three projections of the complete single-fold orbit law package
  (`the_complete_single_fold_orbit_law_package` — the four-route law
  domain, the consequence chain, the family's infinitude), and the
  executed modus ponens theorem
  (`every_hodge_class_is_rational_algebraic_unconditional`, consumed
  verbatim).  Both package spellings are forced by their own green
  modules; the conditional's implicit V/H unify from the statement.
* (GC-2) The open set is the union of the two endpoint modules' open
  sets (`GSTHodgeConjectureModusPonensWorldFamily.lean` resolves the
  executed-closure spelling; `GSTCompleteSingleFoldOrbitLaw.lean`
  resolves the package names; `GSTUnifiedNativeWorldFamilyLaw.lean`
  resolves `NativeGSTWorld`).  Every identifier is declared exactly
  once corpus-wide; no ambiguity.
* (GC-3) The two-status law: this file is a claim of the corpus
  exactly when the closure lane's ladders run green at the pushed
  SHA.
-/
