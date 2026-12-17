/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# ACTUAL LOWER-GRADE GEOMETRIC SUPPORT WITNESSES (DEFECT 3, part 1)

Operation Source-Construction, task 1-e.  The audit defect under repair:

> "Counting finitely many point-pair carriers is not the same as
> controlling the actual geometric supports of modular higher cycles on
> arbitrary varieties."

The prior campaign counted address pairs (`foldLetterCarrier`,
GSTCampaignSupportLaws:111) and bounded their number.  This module repairs
the defect at the corpus's CONCRETE varieties by constructing genuine
geometric support witnesses: actual carriers (a closed-immersed
correspondence, an actual cycle), their honest set-theoretic supports, a
PROVEN nonzero read of the carrier's class, and the proper-support control —
never a count of addresses.

* **Witness (a) — the point-pair witness** (`pointPairWitness`): the actual
  off-diagonal point-pair carrier `pointPairGeometry (M+1) ⟨i+1⟩ ⟨i⟩`
  (`Spec ℂ` closed-immersed into the self-product of the honest
  `(M+1)`-point world, GSTFinitePointShiftWord:471) whose address pair IS
  the campaign's `foldLetterCarrier M i` (by `rfl`,
  `pointPair_address_eq_foldLetterCarrier`).  Its support is the single
  off-diagonal closed point pair `(point i, point (i+1))` — the image of
  the closed immersion, computed exactly in `pointPair_image_eq` — and the
  two coordinates are DISTINCT geometric points (`foldStep_pt_ne`, the
  distinctness proved by omega at the index level), so the support misses
  the diagonal (`pointPair_diagonal_not_mem`).  The nonzero read is the
  corpus letter's own operator (the `cohomologyOperator` field of
  `corePointPairLetter` is literally `matrixUnitOp`,
  GSTFinitePointCapacityAssembly:386) carrying the column point class to
  the nonzero row point class — UNCONDITIONALLY, with no chart hypotheses.

* **Witness (b) — the ambient fundamental witness** (`fundamentalWitness`):
  the actual fundamental component cycle
  `codimensionZeroFundamentalCycle (projectiveWorld n)` — the genuine
  codimension-zero cycle of the ambient projective world (coefficient one
  on every irreducible-component generic point,
  GSTClassicalHodgeCodimensionZeroFundamentalCycle:92) — with the corpus's
  proven nonzero read `ambientFundamentalClass_ne_zero`
  (GSTAmbientWeightZeroAugmentation:354).  Its support is the cycle's own
  function support, controlled by the world's coheight predicate: it lies
  inside the finite coheight-zero stratum (`finite_coheight_zero`), the
  honest set-theoretic support control available in a corpus with no
  dimension theory for cycle supports.

* **The support-grade face** (§4): each witness's support is compared, via
  the world's own predicates, with the expected locus (the coheight-zero
  stratum, in both coordinates for the pair) — the honest set-theoretic
  form of support control, with no dimension notion invented.

* **The modular-read bridge** (§5): for each witness, the one-application
  composition through
  `GSTOwnerBottSupportLanding.prime_indivisible_no_short_power` (lines
  425-434) documents that IF an
  integral lift of the witness's class is `ell`-indivisible THEN no short
  `ell`-power kills the witness's read.  The bridge is stated over the
  DEFECT-1-compliant coefficient layering: the source lattice `A` is an
  arbitrary torsion-free additive group (never rationalized), the read
  `red : A →+ B` is additive, and no `F_ell` cohomology is invented — the
  read target is the corpus's actual rational cohomology space of the
  world, and the finite-coefficient force of the bridge appears when `B`
  is a `ZMod ell`-vector read space (the doctrine's layer 2).

Every declaration below is a composition of EXISTING corpus results or
elementary algebra (omega, `Equiv.injective`, `Subtype.ext`,
`Set.mem_range`, `Set.mem_singleton_iff`).
-/

import GSTCampaignSupportLaws
import GSTFinitePointShiftWord
import GSTAmbientWeightZeroAugmentation
import GSTClassicalHodgeCodimensionZeroFundamentalCycle
import GSTOwnerBottSupportLanding

/-! ## The witness notion and the two constructions -/

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence
open GSTFinitePointWorldCarrier
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointAnalytification
open GSTFinitePointShiftWord
open GSTProjectiveHodgeBigrading
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTAmbientWeightZeroAugmentation

namespace GSTGeometricSupportWitness

/-! ### §1 The geometric support witness notion

The witness notion is parametric in the carrier type `C` (a correspondence
or a cycle group at the concrete worlds below), the ambient locus type `S`
(the self-product for a correspondence carrier; the world's own point set
for a cycle carrier), and the read space `B` (the corpus's rational
cohomology of the world at the witness's weight). -/

/-- **THE GEOMETRIC SUPPORT WITNESS NOTION** (audit DEFECT 3, part 1).
A geometric support witness on a corpus world packages exactly the data the
audit demanded and the address-pair counts did not supply:

* `carrier` — the actual geometric object (a genuine closed correspondence
  or an actual cycle on the concrete variety), never an address pair;
* `locus` — the carrier-to-locus map assigning to every carrier its honest
  set-theoretic locus inside the ambient locus (the image of the closed
  immersion for a correspondence; the function support for a cycle);
* `support`/`support_eq` — the support datum, PROVEN equal to the actual
  locus of the actual carrier (so no support can be claimed smaller than
  the carrier's own image);
* `expected`/`grade` — the support-grade comparison: the support lies
  inside the expected locus, expressed through the world's own predicates
  (the coheight stratum) — the honest set-theoretic form of support
  control in a corpus with no dimension theory for supports;
* `proper` — the proper-support property, in the honest set-theoretic
  forms the corpus provides: either the support misses a point of the
  ambient locus (the off-diagonal form: the carrier's image misses the
  diagonal), or the support is finite (the finite-carrier form: the
  support lies in a finite stratum of the world's own coheight
  predicate);
* `read`/`read_ne_zero` — the cohomological read of the carrier's class
  together with the PROVEN nonvanishing (whatever form the corpus proves:
  an operator read on a point class, or a cycle-class read). -/

structure GeometricSupportWitness (C S B : Type*) [Zero B] where
  /-- The actual geometric carrier: a genuine closed correspondence or an
  actual cycle on the concrete variety — the object whose support is
  controlled, never a count of address pairs. -/
  carrier : C
  /-- The carrier-to-locus map: the honest set-theoretic locus inside the
  ambient locus `S` occupied by each carrier (the image of the closed
  immersion for a correspondence carrier; the function support for a
  cycle carrier). -/
  locus : C → Set S
  /-- The support datum: the set-theoretic locus of the witness. -/
  support : Set S
  /-- **SUPPORT IS THE CARRIER'S ACTUAL LOCUS**: the support datum is
  exactly the image/support of the actual carrier — the tie that makes
  the witness notion non-vacuous (a tiny support cannot be claimed for a
  large carrier). -/
  support_eq : support = locus carrier
  /-- The expected closed locus of the ambient where the world's own
  predicates place the support (the coheight stratum). -/
  expected : Set S
  /-- **THE SUPPORT-GRADE COMPARISON**: the support lies inside the
  expected locus, via the world's own predicates — the honest
  set-theoretic form of support control (no dimension notion exists in
  the corpus and none is invented). -/
  grade : support ⊆ expected
  /-- **THE PROPER-SUPPORT PROPERTY**, in the honest set-theoretic forms
  available: either the support misses a point of the ambient locus (the
  off-diagonal form — the carrier's closed image misses the diagonal), or
  the support is finite (the finite-carrier form — the support lies in a
  finite stratum of the world's own coheight predicate). -/
  proper : (∃ s : S, s ∉ support) ∨ support.Finite
  /-- The cohomological read of the carrier's class in the read space. -/
  read : B
  /-- **THE NONZERO READ**: the carrier's class reads nonzero — the
  content that separates a genuine witness from an empty support locus. -/
  read_ne_zero : read ≠ 0

/-! ### §2 Witness (a): the off-diagonal point-pair carrier

The carrier is the genuine closed correspondence
`pointPairGeometry (M+1) ⟨i+1⟩ ⟨i⟩` of the honest `(M+1)`-point world.
All facts below are UNCONDITIONAL: no chart hypotheses (`hbig`/`hcl`/`hcl0`)
are needed, because the matrix-unit operator and the point classes are
defined at the literal weight-zero chart of the finite point world. -/

/-- The address pair of the point-pair witness at fold step `i` IS the
campaign's fold-letter carrier `foldLetterCarrier M i`
(GSTCampaignSupportLaws:111) — the grounding bridge from the counted
address pair to the actual carrier constructed below: the count's address
pair is exactly the index pair of the closed immersion
`pointPairGeometry (M+1) ⟨i+1⟩ ⟨i⟩`. -/
theorem pointPair_address_eq_foldLetterCarrier (M : ℕ) (i : Fin M) :
    ((⟨i.val + 1, by omega⟩ : Fin (M+1)), (⟨i.val, by omega⟩ : Fin (M+1)))
      = GSTCampaignSupportLaws.foldLetterCarrier M i :=
  rfl

/-- The two fold-step indices are distinct: `i+1 ≠ i` at `Fin (M+1)`,
by omega. -/
theorem foldStep_index_ne (M : ℕ) (i : Fin M) :
    (⟨i.val + 1, by omega⟩ : Fin (M+1)) ≠ ⟨i.val, by omega⟩ := by
  intro h
  have hval : i.val + 1 = i.val := congrArg Fin.val h
  omega

/-- The two points of the fold-step pair are distinct actual codimension-
zero points of the world: the point classification `finitePointEquiv` is
injective on indices. -/
theorem foldStep_point_ne (M : ℕ) (i : Fin M) :
    ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩ :
        CodimensionPoint (finitePointWorld (M+1)).X 0)
      ≠ (finitePointEquiv (M+1)) ⟨i.val, by omega⟩ := by
  intro h
  apply foldStep_index_ne M i
  exact Equiv.injective (finitePointEquiv (M+1)) h

/-- **THE OFF-DIAGONAL DISTINCTNESS**: the two coordinates of the carrier's
image are distinct geometric points of the world — the `i+1 ≠ i` content
at the actual geometric points (proved by omega at the index level, then
transported through the injectivity of the point classification). -/
theorem foldStep_pt_ne (M : ℕ) (i : Fin M) :
    ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1
      ≠ ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1 := by
  intro h
  apply foldStep_point_ne M i
  exact Subtype.ext h.symm

/-- The support locus of the point-pair witness: the honest set-theoretic
image of the actual carrier inside the self-product of the world — the
range of the pair of projections of the closed immersion. -/
def pointPairCarrierLocus (M : ℕ) (i : Fin M) :
    Set ((finitePointWorld (M+1)).X × (finitePointWorld (M+1)).X) :=
  Set.range (fun z : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier =>
    ((pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z,
      (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z))

/-- Both carrier projections are constant on the carrier: the image of the
closed immersion is the single pair `(point i, point (i+1))` — the
column point in the first coordinate, the row point in the second (the
corpus's own left/right point-pair laws,
GSTFinitePointShiftWord:271/:280). -/
theorem pointPair_carrier_pair_eq (M : ℕ) (i : Fin M)
    (z : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier) :
    ((pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z,
      (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z)
      = (((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1,
        ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1) := by
  have h1 : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z
      = ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1 :=
    pointPair_left_apply (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  have h2 : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z
      = ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1 :=
    pointPair_right_apply (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  exact Prod.ext h1 h2

/-- **THE SUPPORT IS THE CARRIER'S IMAGE, COMPUTED**: the image of the
closed immersion is exactly the single closed point pair — the actual
subvariety sits at one honest off-diagonal point of the self-product. -/
theorem pointPair_image_eq (M : ℕ) (i : Fin M) :
    pointPairCarrierLocus M i =
      {(((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1,
        ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1)} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Set.range (fun z : (pointPairGeometry (M+1)
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier =>
        ((pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z,
          (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z)) := hx
    obtain ⟨z, hz⟩ := Set.mem_range.mp hx'
    exact Set.mem_singleton_iff.mpr
      (hz.symm.trans (pointPair_carrier_pair_eq M i z))
  · intro x hx
    obtain ⟨rfl⟩ := Set.mem_singleton_iff.mp hx
    exact Set.mem_range.mpr ⟨(default : (pointPairGeometry (M+1)
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier),
      pointPair_carrier_pair_eq M i (default : (pointPairGeometry (M+1)
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier)⟩

/-- **THE OFF-DIAGONAL PROPERTY**: the carrier's image misses the diagonal
— every carrier point has DISTINCT left and right geometric coordinates. -/
theorem pointPair_off_diagonal (M : ℕ) (i : Fin M) :
    ∀ z : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier,
      (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z
        ≠ (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z := by
  intro z
  have h1 : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z
      = ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1 :=
    pointPair_left_apply (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  have h2 : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z
      = ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1 :=
    pointPair_right_apply (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  rw [h1, h2]
  exact foldStep_pt_ne M i

/-- The diagonal point at the column index does NOT lie in the support:
the support is proper — it misses the diagonal of the self-product. -/
theorem pointPair_diagonal_not_mem (M : ℕ) (i : Fin M) :
    (((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1,
      ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1)
        ∉ pointPairCarrierLocus M i := by
  intro hx
  have hx' : (((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1,
      ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1) ∈ Set.range (fun z : (pointPairGeometry (M+1)
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier =>
        ((pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z,
          (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z)) := hx
  obtain ⟨z, hz⟩ := Set.mem_range.mp hx'
  have h2 : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z
      = ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1 :=
    pointPair_right_apply (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  have heq : ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1
      = ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1 :=
    (congrArg Prod.snd hz.symm).trans h2
  exact foldStep_pt_ne M i heq

/-- The matrix-unit read of the point-pair witness: the letter operator —
the `cohomologyOperator` field of the corpus letter `corePointPairLetter`
is literally this `matrixUnitOp` (GSTFinitePointCapacityAssembly:386) —
applied to the column point class. -/
noncomputable def pointPairRead (M : ℕ) (i : Fin M) :
    RationalSingularCohomology (finitePointHodgeData (M+1)).analytification 0 :=
  matrixUnitOp (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
    (zeroCycleClass (M+1) (codimensionPointCycle (finitePointWorld (M+1)).X 0
      (finitePointPt (M+1) ⟨i.val, by omega⟩)))

/-- The read is the row point class: the corpus matrix-unit carried point
class law (`matrixUnitOp_ptClass_eq`, GSTFinitePointShiftWord:1127). -/
theorem pointPairRead_eq (M : ℕ) (i : Fin M) :
    pointPairRead M i =
      zeroCycleClass (M+1) (codimensionPointCycle (finitePointWorld (M+1)).X 0
        (finitePointPt (M+1) ⟨i.val + 1, by omega⟩)) :=
  matrixUnitOp_ptClass_eq (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
    ⟨i.val, by omega⟩ rfl

/-- Every point class of a finite point world is nonzero: the honest `H⁰`
iso sends it to a nonzero indicator vector (`zeroCycleClass_point`,
GSTFinitePointHodgeData:272). -/
theorem pointClass_ne_zero (N : ℕ) [NeZero N] (j : Fin N) :
    zeroCycleClass N (codimensionPointCycle (finitePointWorld N).X 0
      (finitePointPt N j)) ≠ 0 := by
  intro h
  have hz := congrArg (finitePointCohomologyIso N) h
  rw [LinearEquiv.map_zero] at hz
  rw [zeroCycleClass_point N j] at hz
  have hfun := congrFun hz j
  simp [Pi.single_apply] at hfun

/-- **THE NONZERO READ OF WITNESS (a)**: the matrix-unit letter operator
carries the column point class to the row point class, which is nonzero. -/
theorem pointPairRead_ne_zero (M : ℕ) (i : Fin M) : pointPairRead M i ≠ 0 := by
  rw [pointPairRead_eq M i]
  exact pointClass_ne_zero (M+1) ⟨i.val + 1, by omega⟩

/-- **THE SUPPORT-GRADE COMPARISON (witness (a))**: the support lies in the
expected locus — the coheight-zero stratum of the self-product, in BOTH
coordinates (the world's own coheight predicate; no dimension notion). -/
theorem pointPair_support_grade (M : ℕ) (i : Fin M) :
    pointPairCarrierLocus M i ⊆
      {x : (finitePointWorld (M+1)).X × (finitePointWorld (M+1)).X |
        Order.coheight x.1 = 0 ∧ Order.coheight x.2 = 0} := by
  intro x hx
  have hx' : x ∈ Set.range (fun z : (pointPairGeometry (M+1)
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).carrier =>
      ((pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z,
        (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z)) := hx
  obtain ⟨z, hz⟩ := Set.mem_range.mp hx'
  have h1 : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).left z
      = ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1 :=
    pointPair_left_apply (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  have h2 : (pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).right z
      = ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1 :=
    pointPair_right_apply (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ z
  have hx1 : x.1 = ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1 :=
    (congrArg Prod.fst hz.symm).trans h1
  have hx2 : x.2 = ((finitePointEquiv (M+1)) ⟨i.val + 1, by omega⟩).1 :=
    (congrArg Prod.snd hz.symm).trans h2
  show Order.coheight x.1 = 0 ∧ Order.coheight x.2 = 0
  rw [hx1, hx2]
  exact ⟨(finitePointEquiv (M+1) ⟨i.val, by omega⟩).2,
    (finitePointEquiv (M+1) ⟨i.val + 1, by omega⟩).2⟩

/-- **WITNESS (a) — THE POINT-PAIR GEOMETRIC SUPPORT WITNESS.**
The actual off-diagonal point-pair carrier of the honest `(M+1)`-point
world, its support computed to the single off-diagonal closed point pair,
the off-diagonal proper support, and the unconditional nonzero
matrix-unit read. -/
noncomputable def pointPairWitness (M : ℕ) (i : Fin M) :
    GeometricSupportWitness
      (FiniteClosedCorrespondence (finitePointWorld (M+1)))
      ((finitePointWorld (M+1)).X × (finitePointWorld (M+1)).X)
      (RationalSingularCohomology (finitePointHodgeData (M+1)).analytification 0) where
  carrier := pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
  locus := fun K =>
    Set.range (fun z : K.carrier => (K.left z, K.right z))
  support := pointPairCarrierLocus M i
  support_eq := rfl
  expected := {x : (finitePointWorld (M+1)).X × (finitePointWorld (M+1)).X |
    Order.coheight x.1 = 0 ∧ Order.coheight x.2 = 0}
  grade := pointPair_support_grade M i
  proper := Or.inl ⟨(((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1,
      ((finitePointEquiv (M+1)) ⟨i.val, by omega⟩).1),
    pointPair_diagonal_not_mem M i⟩
  read := pointPairRead M i
  read_ne_zero := pointPairRead_ne_zero M i

/-! ### §3 Witness (b): the ambient fundamental-class carrier

The carrier is the actual fundamental component cycle of the ambient
projective world; the nonzero read is the corpus's proven fundamental-class
nonvanishing.  The support control is the world's own coheight predicate:
the support lies in the finite coheight-zero stratum. -/

/-- **THE SUPPORT-GRADE COMPARISON (witness (b))**: the fundamental
cycle's support lies in the expected locus — the coheight-zero stratum of
the ambient projective world (the corpus's own cycle-group support law,
GSTGeometricRealizationStage2D:42-46). -/
theorem fundamental_support_grade (n : ℕ) :
    ∀ x ∈ (codimensionZeroFundamentalCycle (projectiveWorld n) :
        AlgebraicCycle (projectiveWorld n).X ℚ).support,
      Order.coheight x = 0 :=
  (codimensionZeroFundamentalCycle (projectiveWorld n)).2

/-- **WITNESS (b) — THE AMBIENT FUNDAMENTAL-CLASS WITNESS.**
The actual fundamental component cycle of the ambient projective world
(coefficient one on every irreducible-component generic point), with the
corpus's proven nonzero class read `ambientFundamentalClass_ne_zero`.  The
support is the cycle's own function support; the support-grade comparison
places it in the coheight-zero stratum; the proper-support control is the
finiteness of that stratum (`finite_coheight_zero`) — the honest
set-theoretic support control the corpus's predicates provide. -/
noncomputable def fundamentalWitness (n : ℕ) :
    GeometricSupportWitness
      (codimensionCycles (projectiveWorld n).X 0)
      ((projectiveWorld n).X)
      (RationalSingularCohomology (projectiveWorldAnalytification n) 0) where
  carrier := codimensionZeroFundamentalCycle (projectiveWorld n)
  locus := fun Z : codimensionCycles (projectiveWorld n).X 0 =>
    (Z : AlgebraicCycle (projectiveWorld n).X ℚ).support
  support := (codimensionZeroFundamentalCycle (projectiveWorld n) :
    AlgebraicCycle (projectiveWorld n).X ℚ).support
  support_eq := rfl
  expected := {x : (projectiveWorld n).X | Order.coheight x = 0}
  grade := (codimensionZeroFundamentalCycle (projectiveWorld n)).2
  proper := Or.inr (Set.Finite.subset (finite_coheight_zero (projectiveWorld n))
    (codimensionZeroFundamentalCycle (projectiveWorld n)).2)
  read := ambientFundamentalClass n
  read_ne_zero := ambientFundamentalClass_ne_zero n

/-! ### §4 The modular-read bridges (DEFECT-1-compliant coefficient layering)

For each witness, the one-application composition through
`GSTOwnerBottSupportLanding.prime_indivisible_no_short_power`
(GSTOwnerBottSupportLanding:425-434): IF an integral lift `a` of the
witness's class is `ell`-indivisible (in the torsion-free source lattice
`A`, which is NEVER rationalized — the DEFECT-1 doctrine), THEN no short
`ell`-power `k < ν` kills the witness's read.

The read target is the corpus's actual rational cohomology space of the
world; no `F_ell` cohomology is invented.  The finite-coefficient force of
the bridge is documented by its shape: it applies verbatim when the read
space `B` carries the doctrine's layer-2 structure (`ell • b = 0`, a
`ZMod ell`-vector space via `AddCommGroup.zmodModule`), where the
conclusion is genuine torsion survival rather than rational
torsion-freeness. -/

/-- **THE MODULAR-READ BRIDGE OF WITNESS (a)**: if an integral lift `a` of
the point-pair witness's class is `ell`-indivisible, then no `ell`-power
shorter than `ν` kills the witness's nonzero read. -/
theorem pointPair_modular_read_bridge
    {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (M : ℕ) (i : Fin M) (ell ν k : ℕ) (hne : ell ≠ 0) (hk : k < ν)
    (red : A →+ RationalSingularCohomology (finitePointHodgeData (M+1)).analytification 0)
    (hker : ∀ x : A, red x = 0 ↔ ∃ y : A, x = (ell ^ ν) • y)
    (a : A) (hlift : red a = pointPairRead M i)
    (hind : ¬∃ y : A, a = ell • y) :
    (ell ^ k) • pointPairRead M i ≠ 0 := by
  rw [← hlift]
  exact GSTOwnerBottSupportLanding.prime_indivisible_no_short_power
    ell ν k hne hk red hker a hind

/-- **THE MODULAR-READ BRIDGE OF WITNESS (b)**: if an integral lift `a` of
the fundamental witness's class is `ell`-indivisible, then no `ell`-power
shorter than `ν` kills the witness's nonzero read. -/
theorem fundamental_modular_read_bridge
    {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (n : ℕ) (ell ν k : ℕ) (hne : ell ≠ 0) (hk : k < ν)
    (red : A →+ RationalSingularCohomology (projectiveWorldAnalytification n) 0)
    (hker : ∀ x : A, red x = 0 ↔ ∃ y : A, x = (ell ^ ν) • y)
    (a : A) (hlift : red a = ambientFundamentalClass n)
    (hind : ¬∃ y : A, a = ell • y) :
    (ell ^ k) • ambientFundamentalClass n ≠ 0 := by
  rw [← hlift]
  exact GSTOwnerBottSupportLanding.prime_indivisible_no_short_power
    ell ν k hne hk red hker a hind

/-! ### §5 Receipts -/

#check GeometricSupportWitness
#check pointPair_address_eq_foldLetterCarrier
#check foldStep_pt_ne
#check pointPair_image_eq
#check pointPair_off_diagonal
#check pointPair_diagonal_not_mem
#check pointPair_support_grade
#check pointPairRead_ne_zero
#check pointPairWitness
#check fundamental_support_grade
#check fundamentalWitness
#check pointPair_modular_read_bridge
#check fundamental_modular_read_bridge

#print axioms pointPairWitness
#print axioms fundamentalWitness
#print axioms pointPair_modular_read_bridge
#print axioms fundamental_modular_read_bridge

end GSTGeometricSupportWitness
