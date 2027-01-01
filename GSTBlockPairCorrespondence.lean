import Mathlib
import GSTLineBlockEmbedding
import GSTFiniteLineOverBase
import GSTClosedImmersionResidueWeight
import GSTBlockPairCorrespondenceAbstract

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# W4-H — GAP-B, THE INSTANCE: THE BLOCK-PAIR CORRESPONDENCE AT `(e_c, e_{c'})`

The abstract pair-correspondence constructor is landed
(`GSTBlockPairCorrespondenceAbstract.lean`, strike W1-B: `pairCorrespondence`
turns two closed immersions of a common separated source into the corpus's own
`FiniteClosedCorrespondence V`).  This module strikes the INSTANCE — the front
W3-E's letter cut waits on: the constructor fed `f := e_c`, `g := e_{c'}` (the
two block embeddings of `GSTLineBlockEmbedding.lean`), every abstract
hypothesis discharged by a named lemma.  The product is

    blockPairCorrespondence M c c' : FiniteClosedCorrespondence (finiteLineWorld M)

— the `K` of the GAP-D receipt (`GSTBlockPairNativeImage.lean:305`,
`blockPairCorrespondence_honestCycleClassOne`) and of the letter interface
(`GSTBlockPairLetter.lean`, the `K` parameter).

## THE DISCHARGE TABLE (every abstract hypothesis, its named lemma, its anchor)

| `pairCorrespondence` hypothesis | discharge | anchor |
|---|---|---|
| `[IsSeparated (projectiveSpaceToBase 1)]` (the ℙ¹ structure map) | `projectiveSpaceToBase_isSeparated 1` | GSTBlockPairCorrespondenceAbstract.lean:468-474 |
| `hf : IsClosedImmersion (lineBlockEmbedding M c)` (R3, left leg) | `lineBlockEmbedding_closedImmersion M c` | GSTLineBlockEmbedding.lean:450-456 |
| `hg : IsClosedImmersion (lineBlockEmbedding M c')` (R3, right leg) | `lineBlockEmbedding_closedImmersion M c'` | GSTLineBlockEmbedding.lean:450-456 |
| `hfB : e_c ≫ (finiteLineWorld M).structureMap = projectiveSpaceToBase 1` | `lineBlockEmbedding_over_base M c` — THIS module, §2 | GSTBlockPairCorrespondence.lean §2 |
| `hgB : e_{c'} ≫ (finiteLineWorld M).structureMap = projectiveSpaceToBase 1` | `lineBlockEmbedding_over_base M c'` — THIS module, §2 | GSTBlockPairCorrespondence.lean §2 |

The over-base square is the one genuinely new law (GAP-A landed the embedding
and its closed immersion but never its base commutation).  Proof route — the
corpus's own `finiteLineEmbedding_over_base` cascade
(GSTFiniteLineOverBase.lean:288-301), verbatim at the block retraction:

* §1 the constants triangle `blockProjGradedHom_gradedZero_algebraMap` — the
  degree-zero restriction of the block retraction carries the world's scalar
  map to the ℙ¹ scalar map (the verbatim twin of
  `lineRotateGraded_gradedZero_algebraMap`, GSTFiniteLineOverBase.lean:266-276:
  `SetLike.GradeZero.coe_algebraMap` on both sides, closed by the `.commutes`
  of the green `blockProjQuotAt`);
* §2 the square itself — the definitional `show` (both structure maps unfolded
  through their own `Proj.toSpecZero` shapes), the associativity regroup, the
  pin lemma `Proj_map_comp_toSpecZero` (GSTFiniteLineOverBase.lean:165-170),
  the `Spec.map` fusion, and the §1 triangle closing the base maps.

## THE RECEIPTS

* R3 (both legs block embeddings, the pair map is a genuine closed
  correspondence): `blockPairCorrespondence_intoProduct` (the into-map IS
  `pullback.lift e_c e_{c'}` — the GAP-B `prod.lift` of the design sketch),
  `blockPairCorrespondence_closedImmersion` (the into-map is a closed
  immersion — the structure field, constructed by the abstract
  `pairMap_closedImmersion` at :345), `blockPairCorrespondence_leftFiber_finite`
  (finite left fibers — the structure field, constructed by the abstract
  `pairMap_leftFiber_finite` at :377), and the GAP-B existential verbatim at
  the instance (`blockPair_intoProduct_isCorrespondence`);
* R4 (left reads `c`, right writes `c'`): `blockPairCorrespondence_left :
  K.left = lineBlockEmbedding M c` and `blockPairCorrespondence_right :
  K.right = lineBlockEmbedding M c'` — one application each of the abstract
  `pairCorrespondence_left`/`_right` (:433/:441);
* THE GAP-C BRIDGE (the letter's `hweight` row, discharged at the instance):
  `blockPairCorrespondence_pointResidueWeight_one` — the right projection of
  the constructed correspondence carries residue weight ONE at every carrier
  point (`closedImmersion_pointResidueWeight`, GSTClosedImmersionResidueWeight.lean:118,
  transported along R4-right).

## WHAT THIS MODULE DOES NOT DO (by design — the honest cut)

The remaining letter/GAP-D interface rows are NOT abstract-constructor
hypotheses and are NOT discharged here: the fiber section `s` and `hfiber`
(the singleton-fiber law — the point-level image law; the substrate is the
ideal-level `lineBlockEmbedding_image`, GSTLineBlockEmbedding.lean:662), and
`hcoheight`/`hline` (the right leg's coheight and line landing).  Those are
the S1-B2 fiber front.  This module delivers the correspondence `K` and its
projection/weight receipts; the geometry field only — the cohomological
operator and `realizes_on_points` are GAP-E's letter assembly
(`GSTBlockPairLetter.lean`).

Every Mathlib name is pin-verified at 51e6992efd06126df61a496bebf8f49482a4e129
(research/pin/mathlib-51e6992/) or CI-green in the corpus.  Zero sorry, zero
admit, zero new axioms, zero native_decide.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GSTProjectiveOverC GSTFiniteLineRing GSTFiniteLineWorldCarrier
  GSTFiniteLinePointAlgebra
open GSTLineBlockEmbedding GSTFiniteLineOverBase
open GSTClassicalHodgeProjectiveSelfCorrespondences
  GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeProjectivePointTransport GSTClosedImmersionResidueWeight
open GSTBlockPairCorrespondenceAbstract

namespace GSTBlockPairCorrespondence

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## §1 The constants triangle of the block retraction -/

/-- **THE BLOCK RETRACTION FIXES THE CONSTANTS** — the degree-zero
restriction of the graded block retraction carries the world's scalar map to
the ℙ¹ scalar map.  The verbatim twin of `lineRotateGraded_gradedZero_algebraMap`
(GSTFiniteLineOverBase.lean:266-276): the two
`SetLike.GradeZero.coe_algebraMap` receipts reduce both degree-zero pieces to
their ambient constants, and the `.commutes` of the green `blockProjQuotAt`
(the retraction is a `ℂ`-algebra map) closes. -/
theorem blockProjGradedHom_gradedZero_algebraMap (M : ℕ) (c : Fin M) :
    (gradedZeroHom (blockProjGradedHom M c)).comp
        (algebraMap ℂ (lineGrading M 0)) =
      algebraMap ℂ (ProjectiveGrading 1 0) := by
  apply RingHom.ext
  intro r
  apply Subtype.ext
  have hb : (blockProjQuotAt M c)
      ((algebraMap ℂ (lineGrading M 0) r : lineQuotient M)) =
      ((algebraMap ℂ (ProjectiveGrading 1 0) r : MvPolynomial (Fin 2) ℂ)) := by
    rw [SetLike.GradeZero.coe_algebraMap (lineGrading M) r,
      SetLike.GradeZero.coe_algebraMap (ProjectiveGrading 1) r]
    exact (blockProjQuotAt M c).commutes r
  exact hb

/-! ## §2 THE OVER-BASE SQUARE (the abstract `hfB`/`hgB` discharge) -/

/-- **THE BLOCK EMBEDDING'S OVER-BASE SQUARE** — the block embedding commutes
with the structure maps: post-composing `e_c` with the finite-line world's
structure map lands in the canonical ℙ¹ structure map.  This is the base
half of R3 at the block embedding — the exact shape the abstract pair
constructor consumes as `hfB : f ≫ V.structureMap = σA`.  The proof is the
corpus's own `finiteLineEmbedding_over_base` cascade
(GSTFiniteLineOverBase.lean:288-301), verbatim at the block retraction: the
definitional `show` (both structure maps unfolded through their own
`Proj.toSpecZero` shapes — `(finiteLineWorld M).structureMap` is
`finiteLineStructureMap M` by the world's own `rfl` receipt,
GSTFiniteLineOverBase.lean:344-346), the associativity regroup, the pin
lemma `Proj_map_comp_toSpecZero` (GSTFiniteLineOverBase.lean:165-170), the
`Spec.map` fusion, and the §1 constants triangle closing the base maps. -/
theorem lineBlockEmbedding_over_base (M : ℕ) [NeZero M] (c : Fin M) :
    lineBlockEmbedding M c ≫ (finiteLineWorld M).structureMap =
      projectiveSpaceToBase 1 := by
  show Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c) ≫
      (Proj.toSpecZero (lineGrading M) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (lineGrading M 0)))) =
    Proj.toSpecZero (ProjectiveGrading 1) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ProjectiveGrading 1 0)))
  rw [← CategoryTheory.Category.assoc,
    Proj_map_comp_toSpecZero (blockProjGradedHom M c) (block_irrelevant_le M c),
    CategoryTheory.Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    blockProjGradedHom_gradedZero_algebraMap M c]

/-! ## §3 THE INSTANCE (GAP-B at the block pair) -/

/-- **GAP-B, THE INSTANCE — THE BLOCK-PAIR CORRESPONDENCE.**  The abstract
constructor instantiated at the two block embeddings: the carrier is ℙ¹, the
left leg is `e_c`, the right leg is `e_{c'}` (R3: both legs block embeddings;
R4: left reads `c`, right writes `c'`).  Every abstract hypothesis is
discharged by a named lemma — the discharge table in the module header. -/
noncomputable def blockPairCorrespondence (M : ℕ) [NeZero M] (c c' : Fin M) :
    FiniteClosedCorrespondence (finiteLineWorld M) := by
  haveI hsep : IsSeparated (projectiveSpaceToBase 1) :=
    projectiveSpaceToBase_isSeparated 1
  exact pairCorrespondence (finiteLineWorld M) (Proj (ProjectiveGrading 1))
    (projectiveSpaceToBase 1)
    (lineBlockEmbedding M c) (lineBlockEmbedding M c')
    (lineBlockEmbedding_closedImmersion M c)
    (lineBlockEmbedding_closedImmersion M c')
    (lineBlockEmbedding_over_base M c)
    (lineBlockEmbedding_over_base M c')

/-! ## §4 The receipts -/

/-- **THE CARRIER IS ℙ¹** — the common source of the two block embeddings. -/
theorem blockPairCorrespondence_carrier (M : ℕ) [NeZero M] (c c' : Fin M) :
    (blockPairCorrespondence M c c').carrier = Proj (ProjectiveGrading 1) :=
  rfl

/-- **R3 — THE INTO-MAP IS THE PAIR MAP.**  The into-map of the constructed
correspondence is the `pullback.lift` of the two block embeddings — the
GAP-B `prod.lift` of the design sketch (`GSTFiniteLineShiftSupply.lean`
§4.2), realized in the corpus's own `selfProduct`.  The lift condition is the
two over-base squares of §2. -/
theorem blockPairCorrespondence_intoProduct (M : ℕ) [NeZero M] (c c' : Fin M) :
    (blockPairCorrespondence M c c').intoProduct =
      pairMap (projectiveSpaceToBase 1) (finiteLineWorld M).structureMap
        (lineBlockEmbedding M c) (lineBlockEmbedding M c')
        (lineBlockEmbedding_over_base M c) (lineBlockEmbedding_over_base M c') :=
  rfl

/-- **R3 — THE INTO-MAP IS A CLOSED IMMERSION.**  The structure field,
constructed by the abstract `pairMap_closedImmersion`
(GSTBlockPairCorrespondenceAbstract.lean:345-371): the diagonal of the
separated ℙ¹ base, composed with the two base-change legs. -/
theorem blockPairCorrespondence_closedImmersion (M : ℕ) [NeZero M] (c c' : Fin M) :
    IsClosedImmersion (blockPairCorrespondence M c c').intoProduct :=
  (blockPairCorrespondence M c c').closedImmersion

/-- **R3 — THE LEFT FIBERS ARE FINITE.**  The structure field, constructed by
the abstract `pairMap_leftFiber_finite`
(GSTBlockPairCorrespondenceAbstract.lean:377-397): the left leg is a closed
immersion, hence injective on points, hence each left fiber is a subsingleton. -/
theorem blockPairCorrespondence_leftFiber_finite (M : ℕ) [NeZero M] (c c' : Fin M)
    (x : (finiteLineWorld M).X) :
    ({z : (blockPairCorrespondence M c c').carrier |
        ((blockPairCorrespondence M c c').intoProduct ≫
          fst (finiteLineWorld M)) z = x} : Set
        (blockPairCorrespondence M c c').carrier).Finite :=
  (blockPairCorrespondence M c c').leftFiber_finite x

/-- **R4 — THE LEFT PROJECTION READS LINE `c`.**  The left projection of the
constructed correspondence IS the left block embedding `e_c` — one
application of the abstract `pairCorrespondence_left`
(GSTBlockPairCorrespondenceAbstract.lean:433-438). -/
theorem blockPairCorrespondence_left (M : ℕ) [NeZero M] (c c' : Fin M) :
    (blockPairCorrespondence M c c').left = lineBlockEmbedding M c := by
  haveI hsep : IsSeparated (projectiveSpaceToBase 1) :=
    projectiveSpaceToBase_isSeparated 1
  exact pairCorrespondence_left (finiteLineWorld M) (Proj (ProjectiveGrading 1))
    (projectiveSpaceToBase 1)
    (lineBlockEmbedding M c) (lineBlockEmbedding M c')
    (lineBlockEmbedding_closedImmersion M c)
    (lineBlockEmbedding_closedImmersion M c')
    (lineBlockEmbedding_over_base M c)
    (lineBlockEmbedding_over_base M c')

/-- **R4 — THE RIGHT PROJECTION WRITES LINE `c'`.**  The right projection of
the constructed correspondence IS the right block embedding `e_{c'}` — one
application of the abstract `pairCorrespondence_right`
(GSTBlockPairCorrespondenceAbstract.lean:441-446). -/
theorem blockPairCorrespondence_right (M : ℕ) [NeZero M] (c c' : Fin M) :
    (blockPairCorrespondence M c c').right = lineBlockEmbedding M c' := by
  haveI hsep : IsSeparated (projectiveSpaceToBase 1) :=
    projectiveSpaceToBase_isSeparated 1
  exact pairCorrespondence_right (finiteLineWorld M) (Proj (ProjectiveGrading 1))
    (projectiveSpaceToBase 1)
    (lineBlockEmbedding M c) (lineBlockEmbedding M c')
    (lineBlockEmbedding_closedImmersion M c)
    (lineBlockEmbedding_closedImmersion M c')
    (lineBlockEmbedding_over_base M c)
    (lineBlockEmbedding_over_base M c')

/-- **THE GAP-C BRIDGE — THE RIGHT LEG CARRIES RESIDUE WEIGHT ONE.**  The
letter interface's `hweight` row, discharged at the constructed instance:
the right projection is `e_{c'}` (R4-right), a closed immersion, and a closed
immersion carries residue weight one at every point
(`closedImmersion_pointResidueWeight`,
GSTClosedImmersionResidueWeight.lean:118-143). -/
theorem blockPairCorrespondence_pointResidueWeight_one (M : ℕ) [NeZero M]
    (c c' : Fin M) (z : (blockPairCorrespondence M c c').carrier) :
    pointResidueWeight (blockPairCorrespondence M c c').right z = 1 := by
  rw [blockPairCorrespondence_right M c c']
  exact closedImmersion_pointResidueWeight (lineBlockEmbedding M c')
    (lineBlockEmbedding_closedImmersion M c') z

/-- **GAP-B, THE EXISTENTIAL AT THE INSTANCE** — the design sketch's
existential (`GSTFiniteLineShiftSupply.lean:527-532`), verbatim at the block
pair: there is an into-map of ℙ¹ into the world's self-product which IS the
`pullback.lift` of the two block embeddings, IS a closed immersion, and has
finite left fibers.  One application of the abstract
`pair_intoProduct_isCorrespondence`
(GSTBlockPairCorrespondenceAbstract.lean:453-463). -/
theorem blockPair_intoProduct_isCorrespondence (M : ℕ) [NeZero M] (c c' : Fin M) :
    ∃ into : Proj (ProjectiveGrading 1) ⟶ selfProduct (finiteLineWorld M),
      into = pairMap (projectiveSpaceToBase 1) (finiteLineWorld M).structureMap
        (lineBlockEmbedding M c) (lineBlockEmbedding M c')
        (lineBlockEmbedding_over_base M c) (lineBlockEmbedding_over_base M c') ∧
      IsClosedImmersion into ∧
      ∀ x : (finiteLineWorld M).X,
        ({z : Proj (ProjectiveGrading 1) | (into ≫ fst (finiteLineWorld M)) z = x} :
          Set (Proj (ProjectiveGrading 1))).Finite := by
  haveI hsep : IsSeparated (projectiveSpaceToBase 1) :=
    projectiveSpaceToBase_isSeparated 1
  exact pair_intoProduct_isCorrespondence (finiteLineWorld M)
    (Proj (ProjectiveGrading 1)) (projectiveSpaceToBase 1)
    (lineBlockEmbedding M c) (lineBlockEmbedding M c')
    (lineBlockEmbedding_closedImmersion M c)
    (lineBlockEmbedding_closedImmersion M c')
    (lineBlockEmbedding_over_base M c)
    (lineBlockEmbedding_over_base M c')

/-! ## Receipts -/

#check blockProjGradedHom_gradedZero_algebraMap
#check lineBlockEmbedding_over_base
#check blockPairCorrespondence
#check blockPairCorrespondence_carrier
#check blockPairCorrespondence_intoProduct
#check blockPairCorrespondence_closedImmersion
#check blockPairCorrespondence_leftFiber_finite
#check blockPairCorrespondence_left
#check blockPairCorrespondence_right
#check blockPairCorrespondence_pointResidueWeight_one
#check blockPair_intoProduct_isCorrespondence

#print axioms blockProjGradedHom_gradedZero_algebraMap
#print axioms lineBlockEmbedding_over_base
#print axioms blockPairCorrespondence
#print axioms blockPairCorrespondence_carrier
#print axioms blockPairCorrespondence_intoProduct
#print axioms blockPairCorrespondence_closedImmersion
#print axioms blockPairCorrespondence_leftFiber_finite
#print axioms blockPairCorrespondence_left
#print axioms blockPairCorrespondence_right
#print axioms blockPairCorrespondence_pointResidueWeight_one
#print axioms blockPair_intoProduct_isCorrespondence

end GSTBlockPairCorrespondence

end -- noncomputable section
