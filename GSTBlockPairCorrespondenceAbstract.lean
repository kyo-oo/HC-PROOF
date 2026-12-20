import Mathlib
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import GSTClassicalHodgeProjectiveSelfCorrespondences
import GSTClassicalHodgeFiniteClosedCorrespondence

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# STRIKE W1-A — GAP-B, THE ABSTRACT LAYER: THE PAIR-CORRESPONDENCE CONSTRUCTOR

The route-(a) block-pair letters (`GSTFiniteLineShiftSupply.lean` §4.2) need
the pair `(e_c, e_{c'})` of two closed immersions `ℙ¹ ⟶ (finiteLineWorld M).X`
as a genuine finite closed correspondence (GAP-B, corpus :524-541).  The
block embedding `e_c` is LANDED (`GSTLineBlockEmbedding.lean`, GAP-A).  This
module supplies the abstract half of GAP-B — the constructor that turns TWO
closed immersions of a common separated source into the corpus's own
correspondence type `FiniteClosedCorrespondence V`
(`GSTClassicalHodgeFiniteClosedCorrespondence.lean:72`) — so that the
instance level only has to feed `f := e_c`, `g := e_{c'}` and the two
over-the-base equations.

## The frozen statement

For a base `B`, a source `A` with structure map `σA : A ⟶ B`, a target `X`
with `σX : X ⟶ B`, and two maps `f g : A ⟶ X` over `B`
(`f ≫ σX = σA`, `g ≫ σX = σA`), the PAIR MAP

    pairMap σA σX f g hfB hgB := pullback.lift f g (…) : A ⟶ X ×_B X

(the corpus's `prod.lift` of the GAP-B sketch, realized as the `pullback.lift`
into `selfProduct V`, the corpus's own `graph V f` idiom at
`GSTClassicalHodgeProjectiveSelfCorrespondences.lean:75-79`) satisfies:

* `pairMap_fst`  : `pairMap ≫ pullback.fst = f`   (the left leg IS `f`);
* `pairMap_snd`  : `pairMap ≫ pullback.snd = g`   (the right leg IS `g`);
* `pairMap_closedImmersion` : if `σA` is separated and `f`, `g` are closed
  immersions, then `pairMap` is a closed immersion;
* `pairMap_leftFiber_finite` : if `f` is a closed immersion, every left fiber
  `{z | (pairMap ≫ fst) z = x}` is finite (a closed embedding is injective on
  points, so the fiber is a subsingleton);
* `pairCorrespondence` : the three fields assemble into a
  `FiniteClosedCorrespondence V` at `V` any smooth projective complex scheme,
  `B := complexBase`, `σX := V.structureMap`;
* `pair_intoProduct_isCorrespondence` : the GAP-B existential verbatim
  (`∃ into, into = pullback.lift f g _ ∧ IsClosedImmersion into ∧
  ∀ x, left-fiber Finite`).

## The proof route (base change + diagonal + stability — the corpus design)

`(f, g) = Δ_A ≫ (f × g)` and `(f × g) = (𝟙 × g) ∘ (f × 𝟙)` written as two
LEG MAPS:

    A --Δ_A--> A ×_B A --slotLeft(τ := σA, g := f)--> X ×_B A
               --slotRight(τ := σX, g := g)--> X ×_B X.

Each leg map is a BASE CHANGE of a closed immersion: `slotRight τ σA σX g`
(the second leg moved from `σA` to `σX` along `g`) is conjugate, by an explicit
iso `A' ×_B A ≅ A' ×_X (A' ×_B X)` (`slotRightIsoHom`/`slotRightIsoInv`,
four `pullback.hom_ext` computations), to the canonical projection
`pullback.snd g (pullback.snd τ σX)` — and the pin's stability instance
`IsClosedImmersion (pullback.snd f g)` given `IsClosedImmersion f`
(`research/pin/mathlib-51e6992/ClosedImmersion.lean:397-399`) makes THAT a
closed immersion; the iso is absorbed by `MorphismProperty.cancel_left_of_respectsIso`
(`research/pin/mathlib-51e6992/MorphismProperty_Basic.lean:517-519`, the
corpus's own iso-cancellation idiom at `GSTLineBlockEmbedding.lean:431-437`).
`slotLeft` is the mirror (first leg moved; projection `pullback.snd` of the
other presentation).  The diagonal `Δ_A = pullback.diagonal σA` is a closed
immersion by the separatedness of `σA` (the corpus's
`diagonal_isClosedImmersion` idiom at
`GSTClassicalHodgeProjectiveSelfCorrespondences.lean:120-122`), and
compositions compose (`IsClosedImmersion.comp`, pin :86-88).

## What this module does NOT do (by design)

* The constant right leg `A ⟶ complexBase ⟶ V.X` of the wave-20 footer is
  NOT a closed immersion (`A ⟶ complexBase` is not one), so it does not
  enter this constructor; `GSTFiniteLineShiftSupply.lean:49-77` replaces it
  by the second block embedding for exactly this reason (and for the
  residue-weight law, GAP-C).
* The cohomological operator and `realizes_on_points` (the
  `RealizedFiniteClosedCorrespondence` fields) are GAP-E's letter assembly;
  this module delivers the geometry field only.

Every Mathlib name is pin-verified at 51e6992efd06126df61a496bebf8f49482a4e129
(research/pin/mathlib-51e6992/) or CI-green in the corpus.  Zero sorry, zero
admit, zero new axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GSTProjectiveOverC GSTClassicalHodgeProjectiveSelfCorrespondences
open GSTClassicalHodgeFiniteClosedCorrespondence

namespace GSTBlockPairCorrespondenceAbstract

-- The homogeneous grading of the standard coordinate ring — the corpus's own
-- `MvPolynomial.gradedAlgebra` local instance (GSTProjectiveOverC.lean:34,
-- GSTClassicalHodgeProjectiveSelfCorrespondences.lean:39; pin
-- `MvPolynomial_Homogeneous.lean:613-620` prescribes exactly this attribute:
-- Mathlib refuses it as a global instance by design).  §4's separatedness export
-- synthesizes `GradedRing (ProjectiveGrading n)` for `Proj.toSpecZero` through it.
attribute [local instance] MvPolynomial.gradedAlgebra

variable {B T A X : Scheme}

/-! ## §1 The right leg map (the second leg of a `B`-pullback moved along `g`) -/

/-- **THE RIGHT LEG MAP** — `A' ×_B A ⟶ A' ×_B X`: move the second leg from
`σA` to `σX` along `g : A ⟶ X` (over `B`). -/
noncomputable def slotRight (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) : pullback τ σA ⟶ pullback τ σX :=
  pullback.lift (pullback.fst τ σA) (pullback.snd τ σA ≫ g) (by
    rw [Category.assoc, hg, pullback.condition])

/-- The right leg map keeps the first projection. -/
theorem slotRight_fst (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotRight τ σA σX g hg ≫ pullback.fst τ σX = pullback.fst τ σA :=
  pullback.lift_fst _ _ _

/-- The right leg map moves the second projection along `g`. -/
theorem slotRight_snd (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotRight τ σA σX g hg ≫ pullback.snd τ σX = pullback.snd τ σA ≫ g :=
  pullback.lift_snd _ _ _

/-- **THE BASE-CHANGE ISO (hom)** — `A' ×_B A ⟶ A ×_X (A' ×_B X)`,
`(t, a) ↦ (a, (t, g a))`. -/
noncomputable def slotRightIsoHom (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B)
    (g : A ⟶ X) (hg : g ≫ σX = σA) :
    pullback τ σA ⟶ pullback g (pullback.snd τ σX) :=
  pullback.lift (pullback.snd τ σA) (slotRight τ σA σX g hg)
    (slotRight_snd τ σA σX g hg).symm

theorem slotRightIsoHom_fst (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotRightIsoHom τ σA σX g hg ≫ pullback.fst g (pullback.snd τ σX) =
      pullback.snd τ σA :=
  pullback.lift_fst _ _ _

theorem slotRightIsoHom_snd (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotRightIsoHom τ σA σX g hg ≫ pullback.snd g (pullback.snd τ σX) =
      slotRight τ σA σX g hg :=
  pullback.lift_snd _ _ _

/-- The lift condition of the inverse iso (the pullback conditions of both
presentations, chained through `g ≫ σX = σA`). -/
theorem slotRightIsoInv_cond (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    (pullback.snd g (pullback.snd τ σX) ≫ pullback.fst τ σX) ≫ τ =
      pullback.fst g (pullback.snd τ σX) ≫ σA := by
  calc (pullback.snd g (pullback.snd τ σX) ≫ pullback.fst τ σX) ≫ τ
      = pullback.snd g (pullback.snd τ σX) ≫ (pullback.fst τ σX ≫ τ) :=
        Category.assoc _ _ _
    _ = pullback.snd g (pullback.snd τ σX) ≫ (pullback.snd τ σX ≫ σX) := by
        rw [pullback.condition]
    _ = (pullback.snd g (pullback.snd τ σX) ≫ pullback.snd τ σX) ≫ σX :=
        (Category.assoc _ _ _).symm
    _ = (pullback.fst g (pullback.snd τ σX) ≫ g) ≫ σX := by
        rw [pullback.condition]
    _ = pullback.fst g (pullback.snd τ σX) ≫ (g ≫ σX) :=
        Category.assoc _ _ _
    _ = pullback.fst g (pullback.snd τ σX) ≫ σA := by rw [hg]

/-- **THE BASE-CHANGE ISO (inv)** — `A ×_X (A' ×_B X) ⟶ A' ×_B A`,
`(a, (t, x)) ↦ (t, a)`. -/
noncomputable def slotRightIsoInv (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B)
    (g : A ⟶ X) (hg : g ≫ σX = σA) :
    pullback g (pullback.snd τ σX) ⟶ pullback τ σA :=
  pullback.lift (pullback.snd g (pullback.snd τ σX) ≫ pullback.fst τ σX)
    (pullback.fst g (pullback.snd τ σX)) (slotRightIsoInv_cond τ σA σX g hg)

theorem slotRightIsoInv_fst (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotRightIsoInv τ σA σX g hg ≫ pullback.fst τ σA =
      pullback.snd g (pullback.snd τ σX) ≫ pullback.fst τ σX :=
  pullback.lift_fst _ _ _

theorem slotRightIsoInv_snd (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotRightIsoInv τ σA σX g hg ≫ pullback.snd τ σA =
      pullback.fst g (pullback.snd τ σX) :=
  pullback.lift_snd _ _ _

/-- **THE RIGHT LEG IS A BASE CHANGE OF `g`, HENCE A CLOSED IMMERSION.**  The
leg map is the canonical projection `pullback.snd g (pullback.snd τ σX)` up
to the explicit base-change iso; the projection is a closed immersion by the
pin's stability instance; the iso is absorbed by iso-cancellation. -/
theorem slotRight_closedImmersion (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B)
    (g : A ⟶ X) (hg : g ≫ σX = σA) [IsClosedImmersion g] :
    IsClosedImmersion (slotRight τ σA σX g hg) := by
  have h1 : slotRightIsoHom τ σA σX g hg ≫ slotRightIsoInv τ σA σX g hg =
      𝟙 (pullback τ σA) := by
    apply pullback.hom_ext
    · rw [Category.assoc, slotRightIsoInv_fst, ← Category.assoc,
        slotRightIsoHom_snd, slotRight_fst, Category.id_comp]
    · rw [Category.assoc, slotRightIsoInv_snd, slotRightIsoHom_fst, Category.id_comp]
  have h2 : slotRightIsoInv τ σA σX g hg ≫ slotRightIsoHom τ σA σX g hg =
      𝟙 (pullback g (pullback.snd τ σX)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, slotRightIsoHom_fst, slotRightIsoInv_snd, Category.id_comp]
    · rw [Category.assoc, slotRightIsoHom_snd, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, slotRight_fst, slotRightIsoInv_fst]
      · rw [Category.assoc, slotRight_snd, ← Category.assoc, slotRightIsoInv_snd,
          pullback.condition]
  haveI hiso : IsIso (slotRightIsoHom τ σA σX g hg) :=
    ⟨slotRightIsoInv τ σA σX g hg, h1, h2⟩
  have hbase : IsClosedImmersion (pullback.snd g (pullback.snd τ σX)) := inferInstance
  have hcomp : IsClosedImmersion
      (slotRightIsoHom τ σA σX g hg ≫ pullback.snd g (pullback.snd τ σX)) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (slotRightIsoHom τ σA σX g hg) (pullback.snd g (pullback.snd τ σX))).mpr hbase
  rw [slotRightIsoHom_snd τ σA σX g hg] at hcomp
  exact hcomp

/-! ## §2 The left leg map (the first leg of a `B`-pullback moved along `g`) -/

/-- **THE LEFT LEG MAP** — `A ×_B T ⟶ X ×_B T`: move the first leg from `σA`
to `σX` along `g : A ⟶ X` (over `B`).  The mirror of `slotRight`. -/
noncomputable def slotLeft (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) : pullback σA τ ⟶ pullback σX τ :=
  pullback.lift (pullback.fst σA τ ≫ g) (pullback.snd σA τ) (by
    rw [Category.assoc, hg, pullback.condition])

/-- The left leg map moves the first projection along `g`. -/
theorem slotLeft_fst (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotLeft τ σA σX g hg ≫ pullback.fst σX τ = pullback.fst σA τ ≫ g :=
  pullback.lift_fst _ _ _

/-- The left leg map keeps the second projection. -/
theorem slotLeft_snd (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotLeft τ σA σX g hg ≫ pullback.snd σX τ = pullback.snd σA τ :=
  pullback.lift_snd _ _ _

/-- **THE BASE-CHANGE ISO (hom)** — `A ×_B T ⟶ A ×_X (X ×_B T)`,
`(a, t) ↦ (a, (g a, t))`. -/
noncomputable def slotLeftIsoHom (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B)
    (g : A ⟶ X) (hg : g ≫ σX = σA) :
    pullback σA τ ⟶ pullback g (pullback.fst σX τ) :=
  pullback.lift (pullback.fst σA τ) (slotLeft τ σA σX g hg)
    (slotLeft_fst τ σA σX g hg).symm

theorem slotLeftIsoHom_fst (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotLeftIsoHom τ σA σX g hg ≫ pullback.fst g (pullback.fst σX τ) =
      pullback.fst σA τ :=
  pullback.lift_fst _ _ _

theorem slotLeftIsoHom_snd (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotLeftIsoHom τ σA σX g hg ≫ pullback.snd g (pullback.fst σX τ) =
      slotLeft τ σA σX g hg :=
  pullback.lift_snd _ _ _

/-- The lift condition of the inverse iso. -/
theorem slotLeftIsoInv_cond (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    pullback.fst g (pullback.fst σX τ) ≫ σA =
      (pullback.snd g (pullback.fst σX τ) ≫ pullback.snd σX τ) ≫ τ := by
  calc pullback.fst g (pullback.fst σX τ) ≫ σA
      = pullback.fst g (pullback.fst σX τ) ≫ (g ≫ σX) := by rw [hg]
    _ = (pullback.fst g (pullback.fst σX τ) ≫ g) ≫ σX := (Category.assoc _ _ _).symm
    _ = (pullback.snd g (pullback.fst σX τ) ≫ pullback.fst σX τ) ≫ σX := by
        rw [pullback.condition]
    _ = pullback.snd g (pullback.fst σX τ) ≫ (pullback.fst σX τ ≫ σX) :=
        Category.assoc _ _ _
    _ = pullback.snd g (pullback.fst σX τ) ≫ (pullback.snd σX τ ≫ τ) := by
        rw [pullback.condition]
    _ = (pullback.snd g (pullback.fst σX τ) ≫ pullback.snd σX τ) ≫ τ :=
        (Category.assoc _ _ _).symm

/-- **THE BASE-CHANGE ISO (inv)** — `A ×_X (X ×_B T) ⟶ A ×_B T`,
`(a, (x, t)) ↦ (a, t)`. -/
noncomputable def slotLeftIsoInv (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B)
    (g : A ⟶ X) (hg : g ≫ σX = σA) :
    pullback g (pullback.fst σX τ) ⟶ pullback σA τ :=
  pullback.lift (pullback.fst g (pullback.fst σX τ))
    (pullback.snd g (pullback.fst σX τ) ≫ pullback.snd σX τ)
    (slotLeftIsoInv_cond τ σA σX g hg)

theorem slotLeftIsoInv_fst (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotLeftIsoInv τ σA σX g hg ≫ pullback.fst σA τ =
      pullback.fst g (pullback.fst σX τ) :=
  pullback.lift_fst _ _ _

theorem slotLeftIsoInv_snd (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B) (g : A ⟶ X)
    (hg : g ≫ σX = σA) :
    slotLeftIsoInv τ σA σX g hg ≫ pullback.snd σA τ =
      pullback.snd g (pullback.fst σX τ) ≫ pullback.snd σX τ :=
  pullback.lift_snd _ _ _

/-- **THE LEFT LEG IS A BASE CHANGE OF `g`, HENCE A CLOSED IMMERSION** (the
mirror of `slotRight_closedImmersion`). -/
theorem slotLeft_closedImmersion (τ : T ⟶ B) (σA : A ⟶ B) (σX : X ⟶ B)
    (g : A ⟶ X) (hg : g ≫ σX = σA) [IsClosedImmersion g] :
    IsClosedImmersion (slotLeft τ σA σX g hg) := by
  have h1 : slotLeftIsoHom τ σA σX g hg ≫ slotLeftIsoInv τ σA σX g hg =
      𝟙 (pullback σA τ) := by
    apply pullback.hom_ext
    · rw [Category.assoc, slotLeftIsoInv_fst, slotLeftIsoHom_fst, Category.id_comp]
    · rw [Category.assoc, slotLeftIsoInv_snd, ← Category.assoc, slotLeftIsoHom_snd,
        slotLeft_snd, Category.id_comp]
  have h2 : slotLeftIsoInv τ σA σX g hg ≫ slotLeftIsoHom τ σA σX g hg =
      𝟙 (pullback g (pullback.fst σX τ)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, slotLeftIsoHom_fst, slotLeftIsoInv_fst, Category.id_comp]
    · rw [Category.assoc, slotLeftIsoHom_snd, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, slotLeft_fst, ← Category.assoc, slotLeftIsoInv_fst,
          pullback.condition]
      · rw [Category.assoc, slotLeft_snd, slotLeftIsoInv_snd]
  haveI hiso : IsIso (slotLeftIsoHom τ σA σX g hg) :=
    ⟨slotLeftIsoInv τ σA σX g hg, h1, h2⟩
  have hbase : IsClosedImmersion (pullback.snd g (pullback.fst σX τ)) := inferInstance
  have hcomp : IsClosedImmersion
      (slotLeftIsoHom τ σA σX g hg ≫ pullback.snd g (pullback.fst σX τ)) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (slotLeftIsoHom τ σA σX g hg) (pullback.snd g (pullback.fst σX τ))).mpr hbase
  rw [slotLeftIsoHom_snd τ σA σX g hg] at hcomp
  exact hcomp

/-! ## §3 The pair map: `(f, g) : A ⟶ X ×_B X` -/

/-- **THE PAIR MAP** — the `prod.lift` of the GAP-B sketch, realized as the
`pullback.lift` into the self-product (the corpus's `graph V f` idiom). -/
noncomputable def pairMap (σA : A ⟶ B) (σX : X ⟶ B) (f g : A ⟶ X)
    (hfB : f ≫ σX = σA) (hgB : g ≫ σX = σA) :
    A ⟶ pullback σX σX :=
  pullback.lift f g (by rw [hfB, hgB])

/-- **THE LEFT LEG IS `f`.** -/
theorem pairMap_fst (σA : A ⟶ B) (σX : X ⟶ B) (f g : A ⟶ X)
    (hfB : f ≫ σX = σA) (hgB : g ≫ σX = σA) :
    pairMap σA σX f g hfB hgB ≫ pullback.fst σX σX = f :=
  pullback.lift_fst _ _ _

/-- **THE RIGHT LEG IS `g`.** -/
theorem pairMap_snd (σA : A ⟶ B) (σX : X ⟶ B) (f g : A ⟶ X)
    (hfB : f ≫ σX = σA) (hgB : g ≫ σX = σA) :
    pairMap σA σX f g hfB hgB ≫ pullback.snd σX σX = g :=
  pullback.lift_snd _ _ _

/-- **THE PAIR MAP IS A CLOSED IMMERSION** — `(f, g) = Δ_A ≫ (𝟙 × g) ≫ (f × 𝟙)`
(as leg maps): the diagonal is closed (separatedness of `σA`), each leg map
is a base change of a closed immersion (§1, §2), compositions compose. -/
theorem pairMap_closedImmersion (σA : A ⟶ B) (σX : X ⟶ B) [IsSeparated σA]
    (f g : A ⟶ X) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g)
    (hfB : f ≫ σX = σA) (hgB : g ≫ σX = σA) :
    IsClosedImmersion (pairMap σA σX f g hfB hgB) := by
  -- the composite of the diagonal with the left leg map
  have m1 : (pullback.diagonal σA ≫ slotLeft σA σA σX f hfB) ≫
      pullback.fst σX σA = f := by
    rw [Category.assoc, slotLeft_fst, ← Category.assoc, pullback.diagonal_fst,
      Category.id_comp]
  have m2 : (pullback.diagonal σA ≫ slotLeft σA σA σX f hfB) ≫
      pullback.snd σX σA = 𝟙 A := by
    rw [Category.assoc, slotLeft_snd, pullback.diagonal_snd]
  -- the decomposition of the pair map
  have hdec : pairMap σA σX f g hfB hgB =
      (pullback.diagonal σA ≫ slotLeft σA σA σX f hfB) ≫
        slotRight σX σA σX g hgB := by
    apply pullback.hom_ext
    · rw [pairMap_fst, Category.assoc, slotRight_fst, m1]
    · rw [pairMap_snd, Category.assoc, slotRight_snd, ← Category.assoc, m2,
        Category.id_comp]
  haveI hdiag : IsClosedImmersion (pullback.diagonal σA) := inferInstance
  haveI hL : IsClosedImmersion (slotLeft σA σA σX f hfB) :=
    slotLeft_closedImmersion σA σA σX f hfB
  haveI hR : IsClosedImmersion (slotRight σX σA σX g hgB) :=
    slotRight_closedImmersion σX σA σX g hgB
  rw [hdec]
  infer_instance

/-- **THE LEFT FIBERS ARE FINITE** — a closed immersion is a closed embedding
of topological spaces, hence injective on points; the left fiber of the pair
map over any point is the left fiber of `f` (`pairMap_fst`), a subsingleton,
hence finite. -/
theorem pairMap_leftFiber_finite (σA : A ⟶ B) (σX : X ⟶ B) (f g : A ⟶ X)
    (hf : IsClosedImmersion f) (hfB : f ≫ σX = σA) (hgB : g ≫ σX = σA)
    (x : X) :
    ({z : A | (pairMap σA σX f g hfB hgB ≫ pullback.fst σX σX) z = x} :
        Set A).Finite := by
  have hp : ∀ z : A,
      (pairMap σA σX f g hfB hgB ≫ pullback.fst σX σX) z = f z := by
    intro z
    rw [pairMap_fst σA σX f g hfB hgB]
  have hset : {z : A | (pairMap σA σX f g hfB hgB ≫ pullback.fst σX σX) z = x} =
      {z : A | f z = x} := by
    ext z
    simp only [Set.mem_setOf_eq, hp z]
  rw [hset]
  rcases Set.eq_empty_or_nonempty {z : A | f z = x} with h | ⟨z, hz⟩
  · rw [h]
    exact Set.finite_empty
  · refine Set.Finite.subset (Set.finite_singleton z) ?_
    intro z' hz'
    have hm1 : f z' = x := hz'
    have hm2 : f z = x := hz
    exact show z' = z from hf.isClosedEmbedding.injective (by rw [hm1, hm2])

/-! ## §4 The abstract pair correspondence (GAP-B, abstract layer) -/

/-- **THE ABSTRACT PAIR CORRESPONDENCE** — two closed immersions of a common
separated source into `V.X`, both over the complex base, assemble into a
genuine finite closed correspondence of `V` (the corpus's correspondence type,
`GSTClassicalHodgeFiniteClosedCorrespondence.lean:72`): carrier `A`, into-map
the pair map, closed immersion and finite left fibers by §3. -/
noncomputable def pairCorrespondence (V : SmoothProjectiveComplexScheme) (A : Scheme)
    (σA : A ⟶ complexBase) [IsSeparated σA]
    (f g : A ⟶ V.X) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g)
    (hfB : f ≫ V.structureMap = σA) (hgB : g ≫ V.structureMap = σA) :
    FiniteClosedCorrespondence V where
  carrier := A
  intoProduct := pairMap σA V.structureMap f g hfB hgB
  closedImmersion := pairMap_closedImmersion σA V.structureMap f g hf hg hfB hgB
  leftFiber_finite := pairMap_leftFiber_finite σA V.structureMap f g hf hfB hgB

/-- The carrier of the pair correspondence is the common source. -/
theorem pairCorrespondence_carrier (V : SmoothProjectiveComplexScheme) (A : Scheme)
    (σA : A ⟶ complexBase) [IsSeparated σA]
    (f g : A ⟶ V.X) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g)
    (hfB : f ≫ V.structureMap = σA) (hgB : g ≫ V.structureMap = σA) :
    (pairCorrespondence V A σA f g hf hg hfB hgB).carrier = A := rfl

/-- The into-map of the pair correspondence is the pair map (the
`pullback.lift` of the two legs — the GAP-B `prod.lift`). -/
theorem pairCorrespondence_intoProduct (V : SmoothProjectiveComplexScheme)
    (A : Scheme) (σA : A ⟶ complexBase) [IsSeparated σA]
    (f g : A ⟶ V.X) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g)
    (hfB : f ≫ V.structureMap = σA) (hgB : g ≫ V.structureMap = σA) :
    (pairCorrespondence V A σA f g hf hg hfB hgB).intoProduct =
      pairMap σA V.structureMap f g hfB hgB := rfl

/-- **THE LEFT PROJECTION OF THE PAIR CORRESPONDENCE IS `f`.** -/
theorem pairCorrespondence_left (V : SmoothProjectiveComplexScheme) (A : Scheme)
    (σA : A ⟶ complexBase) [IsSeparated σA]
    (f g : A ⟶ V.X) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g)
    (hfB : f ≫ V.structureMap = σA) (hgB : g ≫ V.structureMap = σA) :
    (pairCorrespondence V A σA f g hf hg hfB hgB).left = f :=
  pairMap_fst σA V.structureMap f g hfB hgB

/-- **THE RIGHT PROJECTION OF THE PAIR CORRESPONDENCE IS `g`.** -/
theorem pairCorrespondence_right (V : SmoothProjectiveComplexScheme) (A : Scheme)
    (σA : A ⟶ complexBase) [IsSeparated σA]
    (f g : A ⟶ V.X) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g)
    (hfB : f ≫ V.structureMap = σA) (hgB : g ≫ V.structureMap = σA) :
    (pairCorrespondence V A σA f g hf hg hfB hgB).right = g :=
  pairMap_snd σA V.structureMap f g hfB hgB

/-- **GAP-B, THE ABSTRACT STATEMENT** — the existential of the design sketch
(`GSTFiniteLineShiftSupply.lean:527-532`), with `prod.lift` realized as the
`pullback.lift` into the corpus's `selfProduct`: two closed immersions over
the base give an into-map that IS the pair map, IS a closed immersion, and
has finite left fibers. -/
theorem pair_intoProduct_isCorrespondence (V : SmoothProjectiveComplexScheme)
    (A : Scheme) (σA : A ⟶ complexBase) [IsSeparated σA]
    (f g : A ⟶ V.X) (hf : IsClosedImmersion f) (hg : IsClosedImmersion g)
    (hfB : f ≫ V.structureMap = σA) (hgB : g ≫ V.structureMap = σA) :
    ∃ into : A ⟶ selfProduct V,
      into = pullback.lift f g (by rw [hfB, hgB]) ∧
      IsClosedImmersion into ∧
      ∀ x : V.X, ({z : A | (into ≫ fst V) z = x} : Set A).Finite :=
  ⟨pairMap σA V.structureMap f g hfB hgB, rfl,
    pairMap_closedImmersion σA V.structureMap f g hf hg hfB hgB,
    pairMap_leftFiber_finite σA V.structureMap f g hf hfB hgB⟩

/-- **THE ℙ¹ BASE IS SEPARATED** — the corpus's local
`projectiveSpace_separated` (GSTClassicalHodgeProjectiveSelfCorrespondences.lean:103-109)
exported for the instance level (the block source is `projectiveSpace 1`). -/
theorem projectiveSpaceToBase_isSeparated (n : Nat) :
    IsSeparated (projectiveSpaceToBase n) := by
  unfold projectiveSpaceToBase
  haveI hF : IsSeparated (Proj.toSpecZero (ProjectiveGrading n)) := inferInstance
  haveI hG : IsSeparated (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (ProjectiveGrading n 0)))) := inferInstance
  exact IsSeparated.stableUnderComposition.comp_mem _ _ hF hG

#check slotRight
#check slotLeft
#check slotRight_closedImmersion
#check slotLeft_closedImmersion
#check pairMap
#check pairMap_fst
#check pairMap_snd
#check pairMap_closedImmersion
#check pairMap_leftFiber_finite
#check pairCorrespondence
#check pairCorrespondence_left
#check pairCorrespondence_right
#check pair_intoProduct_isCorrespondence
#check projectiveSpaceToBase_isSeparated

#print axioms slotRight_closedImmersion
#print axioms slotLeft_closedImmersion
#print axioms pairMap_closedImmersion
#print axioms pairMap_leftFiber_finite
#print axioms pairCorrespondence
#print axioms pairCorrespondence_left
#print axioms pairCorrespondence_right
#print axioms pair_intoProduct_isCorrespondence
#print axioms projectiveSpaceToBase_isSeparated

end GSTBlockPairCorrespondenceAbstract

end -- noncomputable section
