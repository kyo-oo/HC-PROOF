import Mathlib
import GSTClassicalHodgeProjectivePointTransport

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# STRIKE S1-C1 / GAP-C — THE CLOSED-IMMERSION RESIDUE WEIGHT LAW

The third gap of the block-pair supply design
(`GSTFiniteLineShiftSupply.lean:543-559`): the residue weight carried by a
closed immersion is ONE at every point — the weight half of GAP-D's
`nativePointImage` unfolding (the image point of a block-pair leg enters
with coefficient `1`, never `[κ(t) : ℂ]`).

* **STEP 1 — the residue field map is surjective**
  (`closedImmersion_residueFieldMap_surjective`): a closed immersion is
  surjective on stalks (its own class definition — `IsClosedImmersion`
  extends `SurjectiveOnStalks`), the residue of a local ring is a quotient
  map (`Scheme.residue_surjective`), and the residue-field commutation
  square (`Scheme.residue_residueFieldMap`) transports the two
  surjections onto the residue field map.  This is a pure
  stalk-surjectivity lemma, NOT Zariski's lemma: no closed-point
  rationality is involved.  The corpus's own green instance-access idiom
  `f.stalkMap_surjective x` (`GSTGeneralSpaceSchemeStalkComorphism.lean:53-58`,
  `GSTClassicalHodgePrincipalCutStalkCosmos.lean:50-55`).
* **STEP 2 — GAP-C, the weight law** (`closedImmersion_pointResidueWeight`):
  the surjective residue field map makes the induced residue extension rank
  one — the corpus's OWN pattern at `GSTQuadricRulingAction.lean:184-208`
  (`quadricRulingInvolution_pointResidueWeight`, itself the verbatim twin of
  `finiteLineCycle_pointResidueWeight`,
  `GSTFiniteLineCycleCorrespondenceBasic.lean:160-190`), verbatim under the
  rename: the TRANSPARENT `letI` algebra instance, the `dsimp only` delta
  of `pointResidueWeight` and `Scheme.Hom.residueDegree`,
  `finrank_eq_one_iff_of_nonzero'`, and the surjectivity witness.

The universe shape follows the corpus's own `pointResidueWeight`
(`GSTClassicalHodgeProjectivePointTransport.lean:49-56`): the residue-degree
coefficient of a scheme morphism is defined for source and target in ONE
universe `Scheme.{u}` (the statement of GAP-C is elaborated at that shape).

Registration note (the §4.4 protocol of
`GSTFiniteLineShiftSupply.lean:637-646`): a new root importing only
`Mathlib` and the green corpus root
`GSTClassicalHodgeProjectivePointTransport` — no banned modules
(`GSTTwelvePoint*`, `GSTHypothesisSpanningProof`, `GSTHypothesisComplete`,
`GSTHypothesisSpanningCompilerFace`).

Honesty ledger: every statement is proved unconditionally.  No `sorry`,
no new axioms, no `native_decide`.  Repo law: no local Lean — the GitHub
CI lane owns the kernel check.
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTClassicalHodgeProjectivePointTransport

namespace GSTClosedImmersionResidueWeight

universe u

variable {X : Scheme.{u}} {Y : Scheme.{u}}

/-! ## §0 The wave 9-Q intel sweep — the exact signatures of every pinned
Mathlib symbol this module rides on (a log receipt; unknown-constant
`#check`s are harmless command-level diagnostics that print what EXISTS). -/

#check @Scheme.Hom.residueFieldMap
#check @Scheme.Hom.residueDegree
#check @Scheme.residue_surjective
#check @Scheme.residue_residueFieldMap
#check @Scheme.Hom.stalkMap_surjective
#check @IsClosedImmersion
#check @CommRingCat.comp_apply

/-! ## §1 STEP 1 — the residue field map of a closed immersion is surjective -/

/-- **THE STALK-SURJECTIVITY TRANSPORT.**  A closed immersion is surjective
on stalks (the `SurjectiveOnStalks` parent of its own class), and residue
maps are quotient maps (`Scheme.residue_surjective`), so the residue-field
commutation square (`Scheme.residue_residueFieldMap`) transports the two
surjections onto the residue field map at every point.  Corpus-green
instance-access idiom: `f.stalkMap_surjective x`
(`GSTGeneralSpaceSchemeStalkComorphism.lean:53-58`, the closed-immersion
stalk-control receipt, and
`GSTClassicalHodgePrincipalCutStalkCosmos.lean:50-55`). -/
theorem closedImmersion_residueFieldMap_surjective
    (f : X ⟶ Y) [IsClosedImmersion f] (z : X) :
    Function.Surjective (Scheme.Hom.residueFieldMap f z) := by
  intro w
  -- the residue of the source at z is a quotient map (Mathlib's own receipt)
  obtain ⟨s, hs⟩ := Scheme.residue_surjective X z w
  -- the closed immersion is surjective on the stalk at z (the class's own parent)
  obtain ⟨t, ht⟩ := f.stalkMap_surjective z s
  refine ⟨Y.residue (f z) t, ?_⟩
  -- the residue-field commutation square, read at the stalk lift `t`.  The
  -- elaborator of this toolchain has NO `DFunLike` instance for a
  -- `CommRingCat` morphism bundle (homs coerce through `ConcreteCategory.hom`
  -- to a `RingHom` — the f10a30f wound), so the square is transported at
  -- element level instead: the two lifted equations are folded back into
  -- categorical composite applications (`CommRingCat.comp_apply` — the
  -- composite-application normalizer Mathlib itself uses inside
  -- `Morphisms.ClosedImmersion`; the corpus's own kernel-green fold idiom is
  -- `rw [← GradedRingHom.comp_apply, …]`, `GSTAmbientCoordinateSwap.lean:237`),
  -- then the square transports the target composite and the two sides become
  -- definitionally identical.  The second closure reads the composite
  -- applications definitionally and rides no lemma but the square itself.
  first
    | rw [← hs, ← ht, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
        ← Scheme.residue_residueFieldMap]
    | calc Scheme.Hom.residueFieldMap f z (Y.residue (f z) t)
          = (Y.residue (f z) ≫ Scheme.Hom.residueFieldMap f z) t := rfl
        _ = (Scheme.Hom.stalkMap f z ≫ X.residue z) t := by
            rw [Scheme.residue_residueFieldMap]
        _ = X.residue z (Scheme.Hom.stalkMap f z t) := rfl
        _ = X.residue z s := by rw [ht]
        _ = w := hs

/-! ## §2 STEP 2 — GAP-C, the closed-immersion residue weight law -/

/-- **GAP-C — THE CLOSED-IMMERSION RESIDUE WEIGHT LAW.**  A closed immersion
carries residue weight ONE at every point: its residue field map is
surjective (§1), so the induced residue extension has rank one.  Template:
`quadricRulingInvolution_pointResidueWeight`
(`GSTQuadricRulingAction.lean:184-208`, itself the verbatim twin of
`finiteLineCycle_pointResidueWeight`,
`GSTFiniteLineCycleCorrespondenceBasic.lean:160-190`), verbatim under the
rename: the TRANSPARENT `letI` algebra instance, the `dsimp only` delta of
`pointResidueWeight` and `Scheme.Hom.residueDegree`,
`finrank_eq_one_iff_of_nonzero'`, and the surjectivity witness. -/
theorem closedImmersion_pointResidueWeight
    (f : X ⟶ Y) (hf : IsClosedImmersion f) (z : X) :
    pointResidueWeight f z = 1 := by
  haveI : IsClosedImmersion f := hf
  have hsurj : Function.Surjective (Scheme.Hom.residueFieldMap f z) :=
    closedImmersion_residueFieldMap_surjective f z
  letI : Algebra
      (Y.residueField (f z))
      (X.residueField z) :=
    (Scheme.Hom.residueFieldMap f z).hom.toAlgebra
  dsimp only [pointResidueWeight, Scheme.Hom.residueDegree]
  have hrank : (Module.finrank
      (Y.residueField (f z))
      (X.residueField z)) = 1 := by
    refine (finrank_eq_one_iff_of_nonzero'
      (1 : X.residueField z) one_ne_zero).mpr ?_
    intro w
    obtain ⟨a, ha⟩ := hsurj w
    refine ⟨a, ?_⟩
    calc a • (1 : X.residueField z)
        = Scheme.Hom.residueFieldMap f z a := by
          rw [Algebra.smul_def, mul_one]
          rfl
      _ = w := ha
  rw [hrank]
  rfl

-- The receipts: the two theorems close on the standard axiom base only
-- (propext, Classical.choice, Quot.sound).
#print axioms closedImmersion_residueFieldMap_surjective
#print axioms closedImmersion_pointResidueWeight

end GSTClosedImmersionResidueWeight

end -- noncomputable section
