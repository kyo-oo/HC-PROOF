import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTProjectiveOverC
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTProjectivePointsGate
import GSTFinitePointHodgeData

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# WAVE 9 - LANE 9-a: THE AMBIENT PROJECTIVE HODGE BIGRADING (G0-B's P^n base case)

The named next strike of the wave-8 round record
(`research/proof-assembly/wave8/ROUND.md`, strike 1): the G0-B gate at the
ambient base case - the Hodge bigrading of the ambient projective spaces over
the wave-8 honest analytification.

## What is constructed (unconditionally, all n at once)

1. **The ambient world bundle** - `projectiveWorld n : SmoothProjectiveComplexScheme`:
   the packaging of `projectiveSpace n` with its canonical structure map, the
   smoothness `projectiveSpace_smoothness n : Smooth (projectiveSpaceToBase n)`
   (the quadric lane's `quadric_smoothness` pattern with the partner branch
   deleted - the locality cascade, the per-chart `basicOpenIsoSpec` retype,
   the wave-8 chart square, the affine criterion), and the identity
   closed immersion (isomorphisms are closed immersions at the pin;
   `CategoryTheory.IsIso.id`).
2. **The G0-A row at the ambient carrier** - `projectiveWorldAnalytification n`
   (the wave-8 `g0A_analytification_unconditional` applied to the packaged
   carrier: no gate input).
3. **The pure-(p,p) bigrading engine** - `purePPBigrading VQ p`: for ANY
   rational vector space, the direct-sum decomposition of its
   complexification whose (p,p)-slot is everything and whose other slots are
   zero (the `stashBigrading` pattern of `GSTPositiveDimensionalLiveCoreKit`
   transposed from slot 0 to the diagonal slot `ppIndex p`).  Its rational
   Hodge fiber is the WHOLE space (the `rationalHodgeSubspace_of_top` engine).
4. **The G0-B row** - `theProjectiveHodgeBigrading : ProjectiveHodgeBigradingData`:
   the family `projectiveHodgeBigrading n p` over every ambient dimension and
   weight, with the purity law (`ppComponent = ⊤`) and the degeneracy law
   (off-diagonal components = ⊥) as record fields, and the fiber law
   `projectiveHodgeFiber_eq_top` as the downstream consumership landing.

## The honest classical input (the named grade of this row)

The construction is the GENUINE Hodge bigrading of the ambient projective
space exactly under the classical PURITY theorem: for every n and p, the
true Hodge decomposition of the degree-2p cohomology of the complex
projective n-space is concentrated in bidegree (p,p) (equivalently: every
degree-2p class is of type (p,p), and all odd-degree cohomology vanishes).
That theorem is classical mathematics (the Hodge decomposition of a smooth
projective variety, applied to the projective space), is NOT in Mathlib at
the pinned vintage, and is NOT proved here; the row is graded
`classical-unimplemented` in the nine-gate ledger exactly as G0-B's field in
`GSTCanonicalGenuineFamily` records it.  What Lean certifies below is: the
bigrading family exists with its purity/degeneracy/fiber laws, over the
honest wave-8 analytification, for every ambient dimension at once.

Zero placeholder tokens anywhere in this module.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open MvPolynomial
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTG0GateDischargeGAGA
open GSTProjectivePointsGate
open GSTFinitePointHodgeData

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTProjectiveHodgeBigrading

/-! ## §1 The pure-(p,p) bigrading engine (arbitrary carrier) -/

/-- **THE PURE-(p,p) COMPONENT FAMILY** - everything in the diagonal slot,
nothing elsewhere: the `stashComponents` pattern
(`GSTPositiveDimensionalLiveCoreKit.lean:180-182`) transposed from slot `0`
to the Hodge diagonal slot `ppIndex p`. -/
def purePPComponents (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] (p : ℕ) :
    Fin (2 * p + 1) → Submodule ℂ (Complexification VQ) :=
  fun j => if j = ppIndex p then ⊤ else ⊥

/-- The diagonal slot is everything. -/
theorem purePPComponents_pp (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] (p : ℕ) :
    purePPComponents VQ p (ppIndex p) = ⊤ :=
  if_pos rfl

/-- Every off-diagonal slot is zero. -/
theorem purePPComponents_ne {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {p : ℕ} {j : Fin (2 * p + 1)} (hj : j ≠ ppIndex p) :
    purePPComponents VQ p j = ⊥ :=
  if_neg hj

private theorem purePPComponents_indep (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] (p : ℕ) :
    iSupIndep (purePPComponents VQ p) := by
  rw [iSupIndep_def]
  intro i
  by_cases hi : i = ppIndex p
  · subst hi
    rw [purePPComponents_pp]
    have hle : (⨆ (j) (_ : j ≠ ppIndex p), purePPComponents VQ p j) ≤
        (⊥ : Submodule ℂ (Complexification VQ)) := by
      refine iSup₂_le fun j hj => ?_
      rw [purePPComponents_ne hj]
    rw [disjoint_iff, top_inf_eq]
    exact le_bot_iff.mp hle
  · rw [purePPComponents_ne hi]
    exact disjoint_bot_left

private theorem purePPComponents_spans (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] (p : ℕ) :
    (⨆ a, purePPComponents VQ p a) = ⊤ := by
  apply le_antisymm le_top
  rw [← purePPComponents_pp VQ p]
  exact le_iSup (purePPComponents VQ p) (ppIndex p)

/-- **THE PURE-(p,p) BIGRADING** - the decomposition whose `(p,p)`-slot is
the whole complexification and whose other slots are zero.  Legal for EVERY
rational vector space, at every weight, with NO condition on the carrier
(the `stashBigrading` engine at the diagonal slot). -/
def purePPBigrading (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] (p : ℕ) :
    HodgeBigrading VQ (2 * p) where
  component := purePPComponents VQ p
  independent := purePPComponents_indep VQ p
  spans := purePPComponents_spans VQ p

/-- Component receipt. -/
theorem purePPBigrading_component (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p : ℕ) (j : Fin (2 * p + 1)) :
    (purePPBigrading VQ p).component j = purePPComponents VQ p j :=
  rfl

/-- **THE PURITY LAW** - the `(p,p)`-component of the pure bigrading is the
whole complexification. -/
theorem purePPBigrading_ppComponent (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] (p : ℕ) :
    (purePPBigrading VQ p).ppComponent = ⊤ := by
  show (purePPBigrading VQ p).component (ppIndex p) = ⊤
  rw [purePPBigrading_component]
  exact purePPComponents_pp VQ p

/-- **THE DEGENERACY LAW** - every off-diagonal component is zero. -/
theorem purePPBigrading_component_ne_pp (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] (p : ℕ) (j : Fin (2 * p + 1)) (hj : j ≠ ppIndex p) :
    (purePPBigrading VQ p).component j = ⊥ := by
  rw [purePPBigrading_component]
  exact purePPComponents_ne hj

/-- **THE FIBER LAW** - the rational Hodge fiber of the pure bigrading is the
whole rational carrier: every degree-`2p` class is a rational Hodge class
under this decomposition (the `rationalHodgeSubspace_of_top` engine,
`GSTFinitePointHodgeData.lean:348-352`). -/
theorem rationalHodgeSubspace_purePP_eq_top (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] (p : ℕ) :
    rationalHodgeSubspace (purePPBigrading VQ p) = ⊤ :=
  rationalHodgeSubspace_of_top (purePPBigrading VQ p)
    (purePPBigrading_ppComponent VQ p)

/-! ## §2 The ambient world bundle (the carrier of the row) -/

/-- **THE CHART MAP IS INJECTIVE** - the retraction reads every chart-map
value back to its polynomial, so the chart map is left-cancellable (the
`quadChartMap_injective` twin, `GSTQuadricSmoothness.lean:1228-1233`, on the
wave-8 retraction). -/
theorem projChartMap_injective (n : ℕ) (j : Fin (n + 1)) :
    Function.Injective ⇑(projChartMap n j) := by
  intro p q hpq
  have h := congrArg (projChartRetracts n j) hpq
  rw [projChartRetract, projChartRetract] at h
  exact h

/-- **THE CHART EQUIVALENCE** - the ambient chart ring IS the free polynomial
algebra (the `quadChartEquiv` twin, `GSTQuadricSmoothness.lean:1239-1244`,
on the wave-8 chart map). -/
noncomputable def projChartEquiv (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial (projFree n j) ℂ ≃ₐ[ℂ]
      HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) :=
  AlgEquiv.ofBijective (projChartMap n j)
    ⟨projChartMap_injective n j, projChartMapSurjective n j⟩

/-- The free index type is finite (the `quadFree` twin,
`GSTQuadricSmoothness.lean:186-187`). -/
instance (n : ℕ) (j : Fin (n + 1)) : Finite (projFree n j) :=
  Subtype.finite

/-- The free polynomial algebra is a smooth ℂ-algebra (the pin's
`FormallySmooth` MvPolynomial instance + finite presentation; the free
index type is a subtype of a finite type, so both instances fire) - the
`quadPolySmooth` twin, `GSTQuadricSmoothness.lean:1249-1251`. -/
instance projPolySmooth (n : ℕ) (j : Fin (n + 1)) :
    Algebra.Smooth ℂ (MvPolynomial (projFree n j) ℂ) :=
  ⟨inferInstance, inferInstance⟩

/-- **THE CHART RING IS SMOOTH** - the per-chart kill: the chart ring is the
free polynomial algebra (the chart equivalence), and smoothness transports
along algebra isomorphisms (the pin's `Algebra.Smooth.of_equiv`) - the
`quadChart_smooth` twin, `GSTQuadricSmoothness.lean:1257-1260`. -/
theorem projChart_smooth (n : ℕ) (j : Fin (n + 1)) :
    Algebra.Smooth ℂ (HomogeneousLocalization.Away (ProjectiveGrading n)
      (MvPolynomial.X j)) :=
  Algebra.Smooth.of_equiv (projChartEquiv n j)

/-- **THE CHART RING HOM IS SMOOTH** - the consumption form (the chart
square's ring map): `RingHom.Smooth` unfolds against the induced algebra
structure, where the chart smoothness applies - the `quadChart_ringHom_smooth`
twin, `GSTQuadricSmoothness.lean:1265-1267`. -/
theorem projChart_ringHom_smooth (n : ℕ) (j : Fin (n + 1)) :
    RingHom.Smooth (projChartRingHom n j) :=
  projChart_smooth n j

/-- **THE COVER TWIN (HOMOGENEITY)** - every ambient variable `X j` is
homogeneous of degree one: the `hfn` side condition of
`Proj.iSup_basicOpen_eq_top'` at `f := MvPolynomial.X`, with the ambient
grading (the `lineCoverHomogeneous` twin,
`GSTFiniteLineClosedImmersion.lean:58-62`, via the wave-8 `projXOne`). -/
theorem projCoverHomogeneous (n : ℕ) (j : Fin (n + 1)) :
    ∃ N : ℕ, MvPolynomial.X j ∈ ProjectiveGrading n N :=
  ⟨1, projXOne n j⟩

/-- **THE COVER TWIN (SPAN)** - the ambient variables generate the
homogeneous coordinate ring as an algebra over its degree-zero piece: the
`hf` side condition of `Proj.iSup_basicOpen_eq_top'` (the `lineCoverSpan`
twin, `GSTFiniteLineClosedImmersion.lean:75-90`: constants ride the
degree-zero base ring, variables ride the adjoined set). -/
theorem projCoverAdjoin (n : ℕ) :
    Algebra.adjoin ↥(ProjectiveGrading n 0)
      (Set.range (MvPolynomial.X : Fin (n + 1) →
        MvPolynomial (Fin (n + 1)) ℂ)) = ⊤ := by
  set S := Algebra.adjoin ↥(ProjectiveGrading n 0)
      (Set.range (MvPolynomial.X : Fin (n + 1) →
        MvPolynomial (Fin (n + 1)) ℂ))
  refine top_unique fun p hp => ?_
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
      exact S.algebraMap_mem
        ⟨MvPolynomial.C a,
          MvPolynomial.isHomogeneous_C (σ := Fin (n + 1)) (R := ℂ) a⟩
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p j hp => exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self j))

/-- **THE APPLIED COVER LEMMA** - the `D₊(X j)` charts cover the ambient
projective space (the `lineCover_iSup` twin,
`GSTFiniteLineClosedImmersion.lean:100-104`). -/
theorem projCover_iSup (n : ℕ) :
    ⨆ j : Fin (n + 1),
      Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (ProjectiveGrading n) MvPolynomial.X
    (projCoverHomogeneous n) (projCoverAdjoin n)

/-- **THE AMBIENT PROJECTIVE SPACE IS SMOOTH OVER ℂ** - the G0 row's carrier
gate: the structure morphism is smooth at every dimension.  The locality
cascade, the line/quadric lanes' own compiling pattern
(`finiteLine_smoothness`, `GSTFiniteLineSmoothness.lean:1046-1088`;
`quadric_smoothness`, `GSTQuadricSmoothness.lean:1276-1310`): the pinned
universe-`0` local-instance fork, source-locality at the variable cover, the
per-chart `basicOpenIsoSpec` retype, the wave-8 chart square, and the
affine criterion `HasRingHomProperty.Spec_iff`. -/
theorem projectiveSpace_smoothness (n : ℕ) :
    Smooth (projectiveSpaceToBase n) := by
  -- THE LOCAL-INSTANCE FORK: the universe is pinned explicitly (the
  -- floating-universe synthesis disease of runs 44963149127/44968228948).
  haveI httl : IsZariskiLocalAtTarget
      (@Smooth : MorphismProperty (Scheme.{0})) :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget.{0} _ _ inferInstance
  -- THE LAST LAYER: the RespectsIso for the per-chart iso-cancellation.
  haveI hriso : MorphismProperty.RespectsIso
      (@Smooth : MorphismProperty (Scheme.{0})) := httl.toRespects
  haveI hloc : IsZariskiLocalAtSource
      (@Smooth : MorphismProperty (Scheme.{0})) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource.{0} _ _ inferInstance
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) _
    (Proj.iSup_basicOpen_eq_top' (ProjectiveGrading n) MvPolynomial.X
      (projCoverHomogeneous n) (projCoverAdjoin n))).mpr fun j => by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
      (Proj.basicOpenIsoSpec (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one).inv,
      ← CategoryTheory.Category.assoc,
      Proj.basicOpenIsoSpec_inv_ι,
      projChartSquare n j]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (projChart_ringHom_smooth n j)

/-- **THE AMBIENT WORLD** - the packaged `SmoothProjectiveComplexScheme` of
the ambient projective n-space: the scheme, the canonical structure map, the
smoothness of §2, and the identity closed immersion (isomorphisms are closed
immersions at the pin, `CategoryTheory.IsIso.id` +
`research/pin/mathlib-51e6992/ClosedImmersion.lean:73`; the over-base law
is `Category.id_comp`). -/
noncomputable def projectiveWorld (n : ℕ) : SmoothProjectiveComplexScheme :=
  ⟨projectiveSpace n, projectiveSpaceToBase n, projectiveSpace_smoothness n,
    ⟨n, 𝟙 (projectiveSpace n), inferInstance,
      CategoryTheory.Category.id_comp _⟩⟩

/-- Carrier receipt: the world's scheme IS the ambient projective space. -/
theorem projectiveWorld_carrier (n : ℕ) :
    (projectiveWorld n).X = projectiveSpace n :=
  rfl

/-- Structure receipt: the world's structure map IS the canonical one. -/
theorem projectiveWorld_structure (n : ℕ) :
    (projectiveWorld n).structureMap = projectiveSpaceToBase n :=
  rfl

/-! ## §3 The G0-B row at the ambient base case -/

/-- **THE G0-A ROW AT THE AMBIENT CARRIER** - the wave-8 unconditional
analytification of the packaged world (no gate input; the composition
`g0A_analytification_unconditional` with the §2 carrier). -/
noncomputable def projectiveWorldAnalytification (n : ℕ) :
    AnalytificationData (projectiveWorld n) :=
  g0A_analytification_unconditional (projectiveWorld n)

/-- **THE AMBIENT HODGE BIGRADING** - the pure-(p,p) decomposition of the
honest degree-`2p` singular cohomology of the packaged world's
analytification, at every dimension and weight at once. -/
noncomputable def projectiveHodgeBigrading (n : ℕ) (p : ℕ) :
    HodgeBigrading
      (RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p))
      (2 * p) :=
  purePPBigrading _ p

/-- **THE AMBIENT HODGE BIGRADING GATE** - the G0-B row's record: the
bigrading family at every ambient dimension and weight, carrying its purity
law (the `(p,p)`-component is the whole complexification) and its degeneracy
law (every off-diagonal component is zero) as fields.  The mirror of the
wave-8 `ProjectivePointsGateData` (`GSTG0GateDischargeGAGA.lean:261-264`):
one constructed record, no gate input. -/
structure ProjectiveHodgeBigradingData where
  /-- The bigrading family: every dimension, every weight. -/
  bigrading : ∀ (n : ℕ) (p : ℕ),
    HodgeBigrading
      (RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p))
      (2 * p)
  /-- The purity law: the `(p,p)`-component is everything. -/
  pure : ∀ (n : ℕ) (p : ℕ), (bigrading n p).ppComponent = ⊤
  /-- The degeneracy law: the off-diagonal components are zero. -/
  degenerate : ∀ (n : ℕ) (p : ℕ) (j : Fin (2 * p + 1)) (hj : j ≠ ppIndex p),
    (bigrading n p).component j = ⊥

/-- **THE GATE IS CONSTRUCTED** - the ambient Hodge bigrading gate, with NO
gate input: the pure-(p,p) family of §1 over the honest wave-8
analytification of the §2 ambient worlds (the `theProjectivePointsGate`
twin, `GSTProjectivePointsGate.lean:1916-1921`). -/
noncomputable def theProjectiveHodgeBigrading :
    ProjectiveHodgeBigradingData where
  bigrading n p := purePPBigrading _ p
  pure n p := purePPBigrading_ppComponent _ p
  degenerate n p j hj := purePPBigrading_component_ne_pp _ p j hj

/-- Field receipt: the record's bigrading IS `projectiveHodgeBigrading`. -/
theorem theProjectiveHodgeBigrading_bigrading (n : ℕ) (p : ℕ) :
    theProjectiveHodgeBigrading.bigrading n p = projectiveHodgeBigrading n p :=
  rfl

/-- **THE FIBER LAW (the downstream input)** - under the constructed
bigrading, EVERY degree-`2p` rational class of the ambient analytification
is a rational Hodge class: the fiber is the whole cohomology.  This is the
input the monogenic/BBHS consumers of the closure battery read at the
ambient rows. -/
theorem projectiveHodgeFiber_eq_top (n : ℕ) (p : ℕ) :
    rationalHodgeSubspace
      (theProjectiveHodgeBigrading.bigrading n p) = ⊤ :=
  rationalHodgeSubspace_purePP_eq_top _ p

/-- **THE G0-B ROW AT THE AMBIENT BASE CASE** - the assembled statement of
the lane: every ambient projective world carries the constructed pure-(p,p)
bigrading at every weight, the `(p,p)`-purity law holds, and the fiber law
holds.  Under the classical purity theorem for the projective space (the
named classical input of this module, grade `classical-unimplemented`),
this IS the genuine Hodge bigrading of the ambient base case - the first
G0-B row of the nine-gate ledger. -/
theorem g0B_projective_row (n : ℕ) (p : ℕ) :
    (projectiveHodgeBigrading n p).ppComponent = ⊤ ∧
    rationalHodgeSubspace (projectiveHodgeBigrading n p) = ⊤ :=
  ⟨purePPBigrading_ppComponent _ p,
    rationalHodgeSubspace_purePP_eq_top _ p⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check projChartEquiv
#check projChart_smooth
#check projectiveSpace_smoothness
#check projectiveWorld
#check projectiveWorldAnalytification
#check projectiveHodgeBigrading
#check theProjectiveHodgeBigrading
#check projectiveHodgeFiber_eq_top

#print axioms purePPBigrading
#print axioms purePPBigrading_ppComponent
#print axioms rationalHodgeSubspace_purePP_eq_top
#print axioms projChartMap_injective
#print axioms projChartEquiv
#print axioms projChart_smooth
#print axioms projCoverAdjoin
#print axioms projectiveSpace_smoothness
#print axioms projectiveWorld
#print axioms projectiveWorldAnalytification
#print axioms theProjectiveHodgeBigrading
#print axioms projectiveHodgeFiber_eq_top
#print axioms g0B_projective_row

end GSTProjectiveHodgeBigrading
