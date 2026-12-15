/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTFinitePointShiftWord
import GSTClassicalHodgeDiagonalIdentityCorrespondence
import GSTCanonicalGenuineFamily
import GSTOwnerBottSupportLanding
import GSTCampaignSupportLaws

/-!
# GEOMETRIC SUPPORT WITNESSES — THE ACTUAL LOWER-GRADE CARRIERS (DEFECT 3, part 1)

The audit defect: *counting* finitely many point-pair carriers is not the same
as controlling the *actual geometric supports* of modular higher cycles on
arbitrary varieties.  This module answers with genuine geometric support
witnesses on the corpus's CONCRETE varieties: actual closed-correspondence
carriers, actual nonzero cohomological reads, and set-theoretic proper-support
proofs — the carrier's image in the ambient self-product provably misses an
ambient point, so the support is a proper closed subset (the carrier is a
closed immersion by construction).

## The witness notion (§1)

`GeometricSupportWitness V H p` bundles exactly the audit-requested data over
a corpus world `(V, H, p)`:

* `geometry` — the actual carrier: a genuine `FiniteClosedCorrespondence V`
  (its `closedImmersion` datum is the support datum: the carrier is
  closed-immersed into the ambient self-product `X ×_ℂ X`);
* `operator` — the cohomology operator the carrier genuinely realizes
  (`realizes`, the corpus's pointwise `RealizesAmbientOnPoints` bridge);
* `source` — the actual cycle on the world whose class is read;
* `read_nonzero` — the NONZERO READ: the operator does not kill the class of
  the source cycle;
* `support_proper` — PROPER SUPPORT: there is an ambient self-product point
  missed by every carrier point.

## The witnesses (§2, §3)

* **The point-pair witness** `pointPairWitness M i` at the honest
  `(M+1)`-point world: the off-diagonal letter carrier
  `pointPairGeometry (M+1) ⟨i+1⟩ ⟨i⟩` (the closed immersion on the pair
  `(point (i+1), point i)`), whose matrix-unit operator reads the column
  point class to the nonzero row indicator
  (`zeroCycleClass_point`, `matrixUnitOp_pointClass`), with proper support:
  the image misses the swapped pair (§4 shows additionally that the whole
  left-projection image is the single column point, and the left fiber over
  the row point is empty — the world's own `leftFiberFinset` predicate).
* **The diagonal graph witness** `diagonalGraphWitness M i`: the graph
  subvariety of the identity endomorphism (`graphCorrespondence`, i.e. the
  genuine diagonal of the corpus's graph adapter lane), with the literal
  identity operator (`diagonalRealized`), the point-class nonzero read, and
  proper support: the diagonal misses every off-diagonal point pair.  The
  conditional adapter `canonicalGraphLetter_witness` extends the graph
  witness shape to an arbitrary endomorphism under the corpus's spine inputs.

## The faces (§2–§3, §4)

The support-grade faces live with their witnesses (§2–§3): the point-pair
carrier's left-projection image is a single ambient point — maximally below
the ambient world — while the diagonal graph's left projection is surjective
yet the diagonal is still proper in the self-product; each witness's support
therefore lies in its expected proper closed locus.  §4 documents the
modular-read bridge: each witness's nonzero read, computed through a
reduction with `ell^ν`-division kernel, has no short vanishing power whenever
the read class is indivisible by `ell` — one application of the corpus's own
`GSTOwnerBottSupportLanding.prime_indivisible_no_short_power` (plus its dual
`pow_reduction_zero_iff_division` form: short-power vanishing forces
divisibility).

Every theorem is a composition of EXISTING corpus results or elementary
algebra; no new hypothesis class, no new axiom.
-/

set_option maxHeartbeats 2000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry

namespace GSTGeometricSupportWitness

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeProjectiveSelfCorrespondences
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTFinitePointWorldCarrier
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord
open GSTFinitePointAnalytification
open GSTCanonicalGenuineFamily

/-! ## §1 The witness notion -/

/-- **A genuine geometric support witness on a corpus world.**  An ACTUAL
finite closed correspondence carrier `geometry` (a closed immersion into the
ambient self-product `X ×_ℂ X` — the `closedImmersion` field of the carrier
IS the support datum), the cohomology operator it genuinely realizes on all
point classes (`realizes`, the corpus's pointwise realization bridge), an
actual source cycle `source`, the NONZERO READ `read_nonzero` (the operator
does not kill the source class), and the PROPER SUPPORT property
`support_proper`: the carrier's set-theoretic image in the ambient
self-product misses an ambient point, so the support is a proper closed
subset of the ambient space. -/
structure GeometricSupportWitness
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) where
  /-- The actual carrier: a genuine finite closed correspondence of the world. -/
  geometry : FiniteClosedCorrespondence V
  /-- The cohomology operator (weight `2 * p`) realized by the carrier. -/
  operator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
    RationalSingularCohomology H.analytification (2 * p)
  /-- The carrier genuinely realizes the operator on every codimension-`p`
  point class (the corpus's pointwise bridge). -/
  realizes : geometry.RealizesAmbientOnPoints (H := H) operator
  /-- The actual source cycle on the world whose class is read. -/
  source : codimensionCycles V.X p
  /-- NONZERO READ: the operator does not kill the source cycle class. -/
  read_nonzero : operator (H.cycleClass p source) ≠ 0
  /-- PROPER SUPPORT: the carrier's image misses a point of the ambient
  self-product — the support is a proper closed subset of the ambient space
  (properness of the closed image is exactly the missing point). -/
  support_proper : ∃ q : selfProduct V, ∀ z : geometry.carrier, geometry.intoProduct z ≠ q

/-- The read class of a witness: the operator's value on the source class —
the integral class the modular-read face (§5) computes against. -/
def GeometricSupportWitness.readClass (W : GeometricSupportWitness V H p) :
    RationalSingularCohomology H.analytification (2 * p) :=
  W.operator (H.cycleClass p W.source)

/-- The read class of a witness is nonzero — the `read_nonzero` field
restated through the `readClass` accessor. -/
theorem GeometricSupportWitness.readClass_ne_zero (W : GeometricSupportWitness V H p) :
    W.readClass ≠ 0 := W.read_nonzero

/-- Indivisibility by `ell` strengthens the nonzero read: a class divisible
by `ell` is never nonzero-indivisible, so indivisibility re-proves the
witness's nonzero read. -/
theorem GeometricSupportWitness.read_nonzero_of_indivisible
    (W : GeometricSupportWitness V H p) {ell : ℕ}
    (hind : ¬∃ y : RationalSingularCohomology H.analytification (2 * p),
      W.readClass = ell • y) :
    W.readClass ≠ 0 := by
  intro h0
  apply hind
  exact ⟨0, by rw [h0]; simp⟩

/-! ## §2 The point-pair witness at the finite-point world -/

/-- Distinct indices of the finite-point world give distinct scheme points:
the point enumerator `finitePointEquiv` is injective on its coheight-zero
subtype (subtype equality is val equality). -/
theorem finitePoint_points_ne (M : ℕ) {a b : Fin (M + 1)} (hab : a ≠ b) :
    ((finitePointEquiv (M + 1)) a).1 ≠ ((finitePointEquiv (M + 1)) b).1 := by
  intro h
  apply hab
  exact (finitePointEquiv (M + 1)).injective (Subtype.ext h)

/-- **THE POINT-PAIR GEOMETRIC SUPPORT WITNESS** at the honest `(M+1)`-point
world: the genuine off-diagonal letter carrier
`pointPairGeometry (M+1) ⟨i+1⟩ ⟨i⟩` — the closed immersion `Spec ℂ ↪ X ×_ℂ X`
on the pair `(point (i+1), point i)` — with its matrix-unit operator, the
column point class as source, the nonzero read (the matrix unit carries the
column point class to the row indicator `Pi.single ⟨i+1⟩ 1 ≠ 0`), and proper
support (the image misses the swapped pair `(point i, point (i+1))`). -/
noncomputable def pointPairWitness (M : ℕ) (i : Fin M) :
    GeometricSupportWitness (finitePointWorld (M + 1)) (finitePointHodgeData (M + 1)) 0 := by
  let r : Fin (M + 1) := ⟨i.val + 1, by omega⟩
  let c : Fin (M + 1) := ⟨i.val, by omega⟩
  have hcr : c ≠ r := by
    intro h
    have hv : i.val = i.val + 1 := congrArg Fin.val h
    omega
  refine ⟨pointPairGeometry (M + 1) r c, matrixUnitOp (M + 1) r c,
    pointPairGeometry_realizes (M + 1) r c,
    codimensionPointCycle (finitePointWorld (M + 1)).X 0 (finitePointPt (M + 1) c), ?_, ?_⟩
  · -- NONZERO READ: the matrix unit reads the column point class to the
    -- nonzero row indicator.
    intro hz
    have hcls : (finitePointHodgeData (M + 1)).cycleClass 0 = zeroCycleClass (M + 1) := rfl
    rw [hcls] at hz
    have h1 := matrixUnitOp_pointClass (M + 1) r c c
    rw [if_pos rfl] at h1
    rw [hz, (finitePointCohomologyIso (M + 1)).map_zero] at h1
    have h3 : (1 : ℚ) = 0 := by
      have h4 := congrFun h1.symm r
      simpa [Pi.single_apply] using h4
    exact one_ne_zero h3
  · -- PROPER SUPPORT: the image is the single pair `(point c, point r)`;
    -- the swapped pair has first coordinate `point r ≠ point c`.
    refine ⟨pointPairMap (M + 1) c r default, ?_⟩
    intro z hz
    have hcongr : fst (finitePointWorld (M + 1))
        ((pointPairGeometry (M + 1) r c).intoProduct z) =
        fst (finitePointWorld (M + 1)) (pointPairMap (M + 1) c r default) :=
      congrArg (fst (finitePointWorld (M + 1))) hz
    have h2 : (pointPairMap (M + 1) r c ≫ fst (finitePointWorld (M + 1))) z =
        (pointPairMap (M + 1) c r ≫ fst (finitePointWorld (M + 1))) default := by
      rw [AlgebraicGeometry.Scheme.comp_apply, AlgebraicGeometry.Scheme.comp_apply]
      exact hcongr
    rw [pointPair_left_apply (M + 1) r c z,
      pointPair_left_apply (M + 1) c r default] at h2
    exact finitePoint_points_ne M hcr h2

/-- The support-grade face of the point-pair witness (world predicate form):
the left fiber of the carrier over the ROW point is empty — the carrier's
left-projection image is confined to the single column point, strictly below
the ambient world (which has `M + 1 ≥ 2` points).  This is the corpus's own
`leftFiberFinset` predicate, instantiated at the witness. -/
theorem pointPairWitness_leftFiber_empty (M : ℕ) (i : Fin M) :
    (pointPairWitness M i).geometry.leftFiberFinset
      ((finitePointPt (M + 1) ⟨i.val + 1, by omega⟩).1) = ∅ := by
  exact pointPair_leftFiberFinset_eq_empty (M + 1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
    (finitePointPt (M + 1) ⟨i.val + 1, by omega⟩)
    (finitePoint_points_ne M (by
      intro h
      have hv : i.val = i.val + 1 := congrArg Fin.val h
      omega))

/-- The support-grade face of the point-pair witness (pointwise form): every
carrier point has left projection the single column point — the carrier's
support sits over ONE point of the ambient world, the maximally-lowered
support grade. -/
theorem pointPairWitness_left_apply (M : ℕ) (i : Fin M)
    (z : (pointPairWitness M i).geometry.carrier) :
    (pointPairWitness M i).geometry.left z =
      ((finitePointEquiv (M + 1)) ⟨i.val, by omega⟩).1 := by
  have h : (pointPairMap (M + 1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ≫
      fst (finitePointWorld (M + 1))) z =
      ((finitePointEquiv (M + 1)) ⟨i.val, by omega⟩).1 :=
    pointPair_left_apply (M + 1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  rw [AlgebraicGeometry.Scheme.comp_apply] at h
  exact h

/-- The corpus's off-diagonal fold letter carrier IS this witness's carrier:
the `geometry` field of `corePointPairLetter` is literally the point-pair
geometry (`GSTCampaignSupportLaws.foldLetter_geometry`), so the witness
`pointPairWitness M i` is the geometric support witness induced by the
corpus's own successor-fold letter at index `i`. -/
theorem pointPairWitness_is_coreLetter_geometry (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M + 1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M + 1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M + 1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M + 1))
    (i : Fin M) :
    (pointPairWitness M i).geometry =
      (GSTFinitePointCapacityAssembly.corePointPairLetter M hbig hcl hcl0
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).geometry :=
  (GSTCampaignSupportLaws.foldLetter_geometry M hbig hcl hcl0 i).symm

/-! ## §3 The graph witness -/

/-- Pointwise coordinates of the graph locus: the image under the graph
correspondence of a source point `z` has first coordinate `z` (the left
projection of a graph is the identity) and second coordinate the `f`-image
of `z` (the right projection is the endomorphism). -/
theorem graphCorrespondence_intoProduct_coords
    (V : SmoothProjectiveComplexScheme)
    (f : ComplexSchemeEndomorphism V) (z : V.X) :
    fst V ((FiniteClosedCorrespondence.graphCorrespondence f).intoProduct z) = z ∧
      snd V ((FiniteClosedCorrespondence.graphCorrespondence f).intoProduct z) = f.hom z := by
  constructor
  · rw [← AlgebraicGeometry.Scheme.comp_apply,
      show (FiniteClosedCorrespondence.graphCorrespondence f).intoProduct ≫ fst V =
        (FiniteClosedCorrespondence.graphCorrespondence f).left from rfl]
    simp [graphCorrespondence_left, CategoryTheory.ConcreteCategory.id_apply]
  · rw [← AlgebraicGeometry.Scheme.comp_apply,
      show (FiniteClosedCorrespondence.graphCorrespondence f).intoProduct ≫ snd V =
        (FiniteClosedCorrespondence.graphCorrespondence f).right from rfl]
    simp [graphCorrespondence_right]

/-- **PROPER SUPPORT OF GRAPHS.**  If the ambient self-product carries a
point whose second coordinate misses the `f`-image of its first coordinate,
then the graph carrier's set-theoretic image misses that point: the graph is
a proper closed subvariety of the self-product.  (Honest set-theoretic form:
the carrier is a closed immersion, so the image is closed; the exhibited
missing point makes it proper.) -/
theorem graphCorrespondence_properly_supported
    (V : SmoothProjectiveComplexScheme)
    (f : ComplexSchemeEndomorphism V)
    (hoff : ∃ q : selfProduct V, snd V q ≠ f.hom (fst V q)) :
    ∃ q : selfProduct V, ∀ z : (FiniteClosedCorrespondence.graphCorrespondence f).carrier,
      (FiniteClosedCorrespondence.graphCorrespondence f).intoProduct z ≠ q := by
  obtain ⟨q, hq⟩ := hoff
  refine ⟨q, ?_⟩
  intro z hz
  apply hq
  obtain ⟨h1, h2⟩ := graphCorrespondence_intoProduct_coords V f z
  rw [hz] at h1 h2
  rw [h1]
  exact h2

/-- **THE DIAGONAL GRAPH GEOMETRIC SUPPORT WITNESS** at the honest
`(M+1)`-point world: the graph subvariety of the identity endomorphism — the
genuine diagonal of the corpus's graph adapter lane, with the literal identity
cohomology operator (`GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized`)
— the column point class as source, the nonzero read (the identity operator
does not kill the point class), and proper support: the diagonal misses the
off-diagonal point pair `(point (i+1), point i)`. -/
noncomputable def diagonalGraphWitness (M : ℕ) (i : Fin M) :
    GeometricSupportWitness (finitePointWorld (M + 1)) (finitePointHodgeData (M + 1)) 0 := by
  let r : Fin (M + 1) := ⟨i.val + 1, by omega⟩
  let c : Fin (M + 1) := ⟨i.val, by omega⟩
  have hcr : r ≠ c := by
    intro h
    have hv : i.val + 1 = i.val := congrArg Fin.val h
    omega
  have hoff : ∃ q : selfProduct (finitePointWorld (M + 1)),
      snd (finitePointWorld (M + 1)) q ≠
        (ComplexSchemeEndomorphism.id (finitePointWorld (M + 1))).hom
          (fst (finitePointWorld (M + 1)) q) := by
    refine ⟨pointPairMap (M + 1) r c default, ?_⟩
    have hfst : fst (finitePointWorld (M + 1)) (pointPairMap (M + 1) r c default) =
        ((finitePointEquiv (M + 1)) c).1 := by
      rw [← AlgebraicGeometry.Scheme.comp_apply]
      exact pointPair_left_apply (M + 1) r c default
    have hsnd : snd (finitePointWorld (M + 1)) (pointPairMap (M + 1) r c default) =
        ((finitePointEquiv (M + 1)) r).1 := by
      rw [← AlgebraicGeometry.Scheme.comp_apply]
      exact pointPair_right_apply (M + 1) r c default
    rw [hfst, hsnd]
    have hid : (ComplexSchemeEndomorphism.id (finitePointWorld (M + 1))).hom
        ((finitePointEquiv (M + 1)) c).1 = ((finitePointEquiv (M + 1)) c).1 := by
      show (𝟙 (finitePointWorld (M + 1)).X) _ = _
      simp [CategoryTheory.ConcreteCategory.id_apply]
    rw [hid]
    exact finitePoint_points_ne M hcr
  refine ⟨(diagonalRealized (V := finitePointWorld (M + 1))
      (H := finitePointHodgeData (M + 1)) (p := 0)).geometry,
    (diagonalRealized (V := finitePointWorld (M + 1))
      (H := finitePointHodgeData (M + 1)) (p := 0)).cohomologyOperator,
    (diagonalRealized (V := finitePointWorld (M + 1))
      (H := finitePointHodgeData (M + 1)) (p := 0)).realizes_on_points,
    codimensionPointCycle (finitePointWorld (M + 1)).X 0 (finitePointPt (M + 1) c), ?_,
    graphCorrespondence_properly_supported (finitePointWorld (M + 1))
      (ComplexSchemeEndomorphism.id (finitePointWorld (M + 1))) hoff⟩
  · -- NONZERO READ: the identity operator does not kill the point class.
    intro hz
    rw [diagonalRealized_cohomologyOperator, LinearMap.id_apply] at hz
    have hcls : (finitePointHodgeData (M + 1)).cycleClass 0 = zeroCycleClass (M + 1) := rfl
    rw [hcls] at hz
    have h1 := zeroCycleClass_point (M + 1) c
    rw [hz, (finitePointCohomologyIso (M + 1)).map_zero] at h1
    have h3 : (1 : ℚ) = 0 := by
      have h4 := congrFun h1.symm c
      simpa [Pi.single_apply] using h4
    exact one_ne_zero h3

/-- The support-grade contrast face: the diagonal graph witness's left
projection is SURJECTIVE (the left projection of a graph is the identity) —
the diagonal is supported across the whole ambient world, yet §3's
proper-support field shows it is still a proper closed subvariety of the
ambient self-product.  Contrast `pointPairWitness_left_apply`: the point-pair
carrier's left image is a single point. -/
theorem diagonalGraphWitness_left_surjective (M : ℕ) (i : Fin M) :
    Function.Surjective ((diagonalGraphWitness M i).geometry.left) := by
  intro x
  refine ⟨x, ?_⟩
  show (FiniteClosedCorrespondence.graphCorrespondence
      (ComplexSchemeEndomorphism.id (finitePointWorld (M + 1)))).left x = x
  simp [graphCorrespondence_left, CategoryTheory.ConcreteCategory.id_apply]

/-- **THE GRAPH-LETTER ADAPTER (conditional, spine-input form).**  Under the
corpus's classical G0 inputs, for ANY actual scheme endomorphism `f` of ANY
smooth projective world, the canonical graph letter
`canonicalGraphLetter inp V f p` — whose geometry is the graph subvariety of
`f` — induces a geometric support witness as soon as (i) its operator reads
some cycle class nonzero and (ii) the self-product carries a point off the
graph locus (`snd q ≠ f (fst q)`).  Every field is a corpus result; the two
hypotheses are exactly the residual class/data inputs. -/
theorem canonicalGraphLetter_witness (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (f : ComplexSchemeEndomorphism V)
    (p : Nat) (Z : codimensionCycles V.X p)
    (hread : (canonicalGraphLetter inp V f p).cohomologyOperator
      ((canonicalGenuineFamilyOf inp V).cycleClass p Z) ≠ 0)
    (hoff : ∃ q : selfProduct V, snd V q ≠ f.hom (fst V q)) :
    GeometricSupportWitness V (canonicalGenuineFamilyOf inp V) p where
  geometry := (canonicalGraphLetter inp V f p).geometry
  operator := (canonicalGraphLetter inp V f p).cohomologyOperator
  realizes := (canonicalGraphLetter inp V f p).realizes_on_points
  source := Z
  read_nonzero := hread
  support_proper := graphCorrespondence_properly_supported V f hoff

/-! ## §4 The modular-read bridge -/

/-- **THE MODULAR-READ FACE, FORWARD FORM.**  Let `red` be a finite
coefficient read of the witness's weight-`2 * p` rational cohomology with
`ell^ν`-division kernel (the corpus's generic-height hypothesis shape), on
torsion-free integral cohomology.  If the witness's read class is
INDIVISIBLE by `ell`, then NO short power `ell^k` (`k < ν`) of the reduced
read vanishes.  One application of the corpus's
`GSTOwnerBottSupportLanding.prime_indivisible_no_short_power` — the bridge
from the geometric nonzero read to the modular nonvanishing. -/
theorem GeometricSupportWitness.modular_read_no_short_power
    (W : GeometricSupportWitness V H p)
    {B : Type*} [AddCommGroup B]
    [IsAddTorsionFree (RationalSingularCohomology H.analytification (2 * p))]
    (red : RationalSingularCohomology H.analytification (2 * p) →+ B)
    {ell ν k : ℕ} (hne : ell ≠ 0) (hk : k < ν)
    (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (hind : ¬∃ y : RationalSingularCohomology H.analytification (2 * p),
      W.readClass = ell • y) :
    (ell ^ k) • red W.readClass ≠ 0 :=
  GSTOwnerBottSupportLanding.prime_indivisible_no_short_power
    ell ν k hne hk red hker W.readClass hind

/-- **THE MODULAR-READ FACE, DUAL FORM.**  If some short power of the reduced
read DOES vanish (`(ell^k) • red W.readClass = 0` with `k ≤ ν`), then the
witness's read class is divisible by `ell^(ν - k)` — the corpus's
`pow_reduction_zero_iff_division` read through the witness accessor.  Together
with the forward form: short-power vanishing FORCES integral divisibility. -/
theorem GeometricSupportWitness.divisible_of_short_power_vanishing
    (W : GeometricSupportWitness V H p)
    {B : Type*} [AddCommGroup B]
    [IsAddTorsionFree (RationalSingularCohomology H.analytification (2 * p))]
    (red : RationalSingularCohomology H.analytification (2 * p) →+ B)
    {ell ν k : ℕ} (hne : ell ≠ 0) (hk : k ≤ ν)
    (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (hvanish : (ell ^ k) • red W.readClass = 0) :
    ∃ y : RationalSingularCohomology H.analytification (2 * p),
      W.readClass = (ell ^ (ν - k)) • y :=
  (GSTOwnerBottSupportLanding.pow_reduction_zero_iff_division
    ell ν k hne hk red hker W.readClass).mp hvanish

/-! ## Receipts -/

#check GeometricSupportWitness
#check GeometricSupportWitness.readClass
#check GeometricSupportWitness.readClass_ne_zero
#check GeometricSupportWitness.read_nonzero_of_indivisible
#check finitePoint_points_ne
#check pointPairWitness
#check pointPairWitness_leftFiber_empty
#check pointPairWitness_left_apply
#check pointPairWitness_is_coreLetter_geometry
#check graphCorrespondence_intoProduct_coords
#check graphCorrespondence_properly_supported
#check diagonalGraphWitness
#check diagonalGraphWitness_left_surjective
#check canonicalGraphLetter_witness
#check GeometricSupportWitness.modular_read_no_short_power
#check GeometricSupportWitness.divisible_of_short_power_vanishing

#print axioms pointPairWitness
#print axioms diagonalGraphWitness
#print axioms graphCorrespondence_properly_supported
#print axioms canonicalGraphLetter_witness
#print axioms GeometricSupportWitness.modular_read_no_short_power
#print axioms GeometricSupportWitness.divisible_of_short_power_vanishing

end GSTGeometricSupportWitness

end -- noncomputable section
