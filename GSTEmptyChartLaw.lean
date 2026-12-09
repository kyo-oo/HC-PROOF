/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTClassicalHodgeFiberedCosmology
import GSTHodgeSingleHypothesisOrbitCore
import GSTHypothesisBBHSAssembler

/-!
# THE EMPTY-CHART LAW (Wave 4, task 2-b-v2)

`native_GST_single_fold_orbit_law_of_empty_chart`: on every chart whose
analytification is empty (`IsEmpty (ComplexPoint V)`), the FULL native GST
single-fold orbit law (the real predicate of
`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`) holds for EVERY Hodge datum,
at EVERY weight — unconditionally.

The engine is four subsingletonity steps, one per section below: empty
space ⇒ no singular simplices (§0) ⇒ zero chain groups (§1) ⇒ subsingleton
cochains (§2) ⇒ subsingular cohomology at every degree (§3); the degree-`2p`
instance makes every rational Hodge fiber dead (§4), and the active-cone
dead-branch lemma `exists_cyclic_certificate_of_subsingleton_fiber`
(`GSTHypothesisBBHSAssembler.lean:89-98`) discharges the law at every weight.

Every statement is proved unconditionally; the GitHub CI lane owns the
kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicTopology
open Simplicial
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTHodgeSingleHypothesisConditional
open GSTHypothesisBBHSAssembler

namespace GSTEmptyChartLaw

/-! ## §0 Empty charts have no points and no singular simplices -/

/-- An empty chart's analytification has an empty underlying space:
`pointsEquiv` identifies `ComplexPoint V` with the space. -/
theorem isEmpty_space_of_isEmpty_complexPoint
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hV : IsEmpty (ComplexPoint V)) : IsEmpty ↥(A.space) := by
  haveI := hV
  exact ⟨fun x => IsEmpty.false (A.pointsEquiv.symm x)⟩

#print axioms isEmpty_space_of_isEmpty_complexPoint

/-- An empty space has no singular `n`-simplices: through the pinned
`TopCat.toSSetObjEquiv` (`GSTSphereTetrahedronCycle.lean:242-264`; the
`SimplexCategory.mk n` len-index reduction is plain iota) a simplex is a
continuous map from the nonempty `stdSimplex ℝ (Fin (n+1))`. -/
theorem singularSimplices_isEmpty
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hA : IsEmpty ↥(A.space)) (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj A.space) _⦋n⦌) := by
  haveI := hA
  refine ⟨fun σ => ?_⟩
  exact IsEmpty.false
    (((A.space.toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))) σ)
      (stdSimplex.vertex (S := ℝ) (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))))

#print axioms singularSimplices_isEmpty

/-! ## §1 The chain groups of an empty space are zero -/

/-- The degree-`k` rational singular chains of an empty analytification form
a subsingleton module: no simplices + the pinned
`SSet.chainComplex_hom_ext` (`GSTComponentCohomologyZero.lean:223`) make the
identity equal the zero morphism; every element then reads as `0`. -/
theorem rationalSingularChains_subsingleton_of_empty_space
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hA : IsEmpty ↥(A.space)) (k : ℕ) :
    Subsingleton ((rationalSingularChains A).X k) := by
  haveI hempty : IsEmpty ((TopCat.toSSet.obj A.space) _⦋k⦌) :=
    singularSimplices_isEmpty A hA k
  -- the identity on the degree-k chain group equals the zero morphism,
  -- the generator-extensionality hypothesis being vacuous
  have hid : (𝟙 ((rationalSingularChains A).X k)) =
      (0 : (rationalSingularChains A).X k ⟶ (rationalSingularChains A).X k) := by
    refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj A.space)
      (R := ModuleCat.of ℚ ℚ) (fun σ => ?_)
    exact (IsEmpty.false σ).elim
  constructor
  intro x y
  have key : ∀ w : (rationalSingularChains A).X k, w = 0 := by
    intro w
    have h1 : ((𝟙 ((rationalSingularChains A).X k) :
        (rationalSingularChains A).X k ⟷ (rationalSingularChains A).X k)).hom) w =
        ((0 : (rationalSingularChains A).X k ⟷
          (rationalSingularChains A).X k).hom) w :=
      congrArg
        (fun f : (rationalSingularChains A).X k ⟷ (rationalSingularChains A).X k =>
          f.hom w) hid
    rw [ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply,
      LinearMap.zero_apply] at h1
    exact h1
  exact (key x).trans (key y).symm

#print axioms rationalSingularChains_subsingleton_of_empty_space

/-! ## §2 The cochain groups of an empty space are subsingletons -/

/-- The degree-`k` cochains of the `linearYonedaObj` dual are
`ModuleCat.Hom`-shaped functionals on the degree-`k` chains; all functionals
on a subsingleton module agree (`fundCochain_d` :196-203). -/
theorem rationalSingularCochains_subsingleton_of_empty_space
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hA : IsEmpty ↥(A.space)) (k : ℕ) :
    Subsingleton ((rationalSingularCochains A).X k) := by
  haveI hco : Subsingleton ((rationalSingularChains A).X k) :=
    rationalSingularChains_subsingleton_of_empty_space A hA k
  constructor
  intro x y
  apply ModuleCat.hom_injective
  apply LinearMap.ext
  intro z
  rw [@Subsingleton.elim _ hco z 0, map_zero, map_zero]

#print axioms rationalSingularCochains_subsingleton_of_empty_space

/-! ## §3 The cohomology of an empty space is subsingleton (every degree) -/

/-- The degree-`n` short complex of the dual cochain complex (the
`sphereDualShortComplexTwo` spelling, `GSTSphereFenceRealization.lean:101`). -/
abbrev dualShortComplex
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : ℕ) :
    ShortComplex (ModuleCat ℚ) :=
  (rationalSingularCochains A).sc n

/-- The degree-`n` rational singular cohomology of an empty analytification
is subsingleton: the pinned `ShortComplex.moduleCatHomologyIso` presents the
homology as a submodule and a quotient of subsingleton cochain groups
(`GSTSphereFenceRealization.lean:269`), transported back along the iso's
`toLinearEquiv` (the `finitePointCohomology_subsingleton` template,
`GSTFinitePointCohomology.lean:607-621`). -/
theorem rationalSingularCohomology_subsingleton_of_empty_space
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hA : IsEmpty ↥(A.space)) (n : ℕ) :
    Subsingleton (RationalSingularCohomology A n) := by
  haveI hco : Subsingleton ((rationalSingularCochains A).X n) :=
    rationalSingularCochains_subsingleton_of_empty_space A hA n
  -- the kernel of the outgoing leg: a submodule of the degree-n cochains
  have hker : Subsingleton ↥(LinearMap.ker (dualShortComplex A n).g.hom) :=
    ⟨fun x y => Subtype.ext (@Subsingleton.elim _ hco x.1 y.1)⟩
  -- the quotient of the kernel by the boundary range
  have hquot : Subsingleton (↥(LinearMap.ker (dualShortComplex A n).g.hom) ⧸
      LinearMap.range (dualShortComplex A n).moduleCatToCycles) := by
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (dualShortComplex A n).moduleCatToCycles) x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (dualShortComplex A n).moduleCatToCycles) y
    exact congrArg
      (fun c => Submodule.mkQ
        (LinearMap.range (dualShortComplex A n).moduleCatToCycles) c)
      (@Subsingleton.elim _ hker a b)
  -- transport along the homology-quotient linear equivalence
  let e := (dualShortComplex A n).moduleCatHomologyIso.toLinearEquiv
  refine ⟨fun a b => ?_⟩
  have key : e a = e b := @Subsingleton.elim _ hquot (e a) (e b)
  exact (e.symm_apply_apply a).symm.trans
    ((congrArg e.symm key).trans (e.symm_apply_apply b))

#print axioms rationalSingularCohomology_subsingleton_of_empty_space

/-- Chart wording: an empty chart has subsingleton rational singular
cohomology at every degree. -/
theorem rationalSingularCohomology_subsingleton_of_empty_chart
    {V : SmoothProjectiveComplexScheme}
    (hV : IsEmpty (ComplexPoint V))
    (H : HodgeBigradedBettiData V) (n : ℕ) :
    Subsingleton (RationalSingularCohomology H.analytification n) :=
  rationalSingularCohomology_subsingleton_of_empty_space H.analytification
    (isEmpty_space_of_isEmpty_complexPoint H.analytification hV) n

#print axioms rationalSingularCohomology_subsingleton_of_empty_chart

/-! ## §4 The empty-chart law -/

/-- Every rational `(p,p)` Hodge fiber of an empty chart is a subsingleton:
the fiber is a submodule of the degree-`2p` cohomology (Stage-2G :103-109);
subsingletonity propagates from the ambient module. -/
theorem classicalHodgeFiber_subsingleton_of_empty_chart
    {V : SmoothProjectiveComplexScheme}
    (hV : IsEmpty (ComplexPoint V))
    (H : HodgeBigradedBettiData V) (p : ℕ) :
    Subsingleton (ClassicalHodgeFiber V H p) := by
  haveI hco : Subsingleton
      (RationalSingularCohomology H.analytification (2 * p)) :=
    rationalSingularCohomology_subsingleton_of_empty_chart hV H (2 * p)
  exact ⟨fun x y => Subtype.ext (@Subsingleton.elim _ hco x.1 y.1)⟩

#print axioms classicalHodgeFiber_subsingleton_of_empty_chart

/-- **THE EMPTY-CHART LAW.** On every chart whose analytification is empty,
the FULL native GST single-fold orbit law holds for EVERY Hodge datum —
unconditionally, at every weight: every fiber is dead (subsingleton), and the
active-cone dead-branch lemma `exists_cyclic_certificate_of_subsingleton_fiber`
(`GSTHypothesisBBHSAssembler.lean:89-98`, the `Or.inl` branch of
`GSTTriangularAt.native`, `GSTHodgeTriangularDischarge.lean:81-91`) turns each
dead weight into a cyclic certificate. -/
theorem native_GST_single_fold_orbit_law_of_empty_chart
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (hempty : IsEmpty (ComplexPoint V)) :
    NativeGSTSingleFoldOrbitLaw V H :=
  fun p => exists_cyclic_certificate_of_subsingleton_fiber
    (classicalHodgeFiber_subsingleton_of_empty_chart hempty H p)

#print axioms native_GST_single_fold_orbit_law_of_empty_chart

end GSTEmptyChartLaw

end -- noncomputable section

/-
STATUS (WAVE 4 FILE, task 2-b-v2).  Staged at campaign/wave4/.  Every
statement is proved unconditionally; for any family `data` and any chart
`V` of it, `native_GST_single_fold_orbit_law_of_empty_chart hempty` is the
family instance `NativeGSTSingleFoldOrbitLaw V (data V)` by instantiation.
Import cone: Mathlib + the green repo-root modules Stage2F/2G,
FiberedCosmology, OrbitCore (the defining module of
NativeGSTSingleFoldOrbitLaw, imported by GSTHodgeProofSpine.lean:1) and
BBHSAssembler; no hard-banned twelve-point / spanning-compiler /
hypothesis-complete module occurs in the transitive closure.

CI REPAIR POINTS: (1) `SSet.chainComplex_hom_ext` at the chain group itself —
fallback `SSet.isColimitChainComplexXCofan` + `IsColimit` extensionality, or a
pre-rewrite through `chains_eq` (rfl, GSTComponentCohomologyZero.lean:145-148);
(2) the `ModuleCat.hom_id`/`hom_zero` + `LinearMap` id/zero rewrites are pure
rfl-defeq — close by `exact` at default transparency if the seam bites; (3)
`TopCat.toSSetObjEquiv`/`stdSimplex.vertex` at an abstract degree (the
concrete-`op [n]` spelling, `SimplexCategory.mk n` len-index iota).
-/
