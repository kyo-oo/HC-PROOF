import Mathlib
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTDiagonalSeedUnit
import GSTFinitePointShiftWord

/-!
# GST SURFACE ALGEBRAIC PROJECTORS — THEOREM B AT THE CHART

Round 2 campaign, task 4-a (agent X-1).  The campaign's independent-discovery
research (THEOREM B of `E5-INDEPENDENT-DISCOVERY.md`) established classically,
with explicit cycles, that at a smooth projective surface `S` the Künneth
projectors are the operators of ACTUAL cycles:

* `pi_2 = [Delta_S] - [{pt} x S] - [S x {pt}]` — the Künneth projector onto
  the middle cohomology (at a surface with `b_1 = b_3 = 0`, e.g. the
  campaign's K3 worlds, exactly the projector onto `H^2`);
* `pi_NS = sum_i [D_i x D_i']` over intersection-dual bases — the
  Néron-Severi projector;
* `pi_T = pi_2 - pi_NS` — the transcendental projector;

all actual cycle combinations, with products inheriting them and the T-pure
normalization `Z^T := Z_T o Z o Z_T`.

## The ledger this module formalizes (the projector route's diagnosis)

* THE PROJECTORS ARE FREE AT SURFACES.  No Hodge-class preimage, no
  cycle-class surjectivity and no rationalization of an integral source
  enters the projectors themselves: the three letters of `pi_2` are GENUINE
  cycles (the diagonal and the two point-product cycles) and the projector
  is their formal difference.  The irreducible content of the projector route
  is therefore the LETTERS — actual cycles carrying actual operators — not
  any cohomological selection.

* THE FINITE-WORLD SEED (unconditional, proved in §2 below).  At the
  corpus's finite-point world the diagonal point-pair letters `E_ii` — the
  actual correspondences `pointPairGeometry N i i`, CI-green in the lane —
  have as cohomological operators the matrix units `matrixUnitOp N i i`.
  This module proves the full finite-world projector package: each `E_ii`
  is idempotent, distinct `E_ii`'s are orthogonal, their sum is the identity
  (the sibling unit law `diagonal_letters_id` of `GSTDiagonalSeedUnit.lean`,
  reused), and each has rank-one line range (the `i`-th point-class line) —
  the exact finite-world analog of the Künneth decomposition of the
  diagonal.

* THE OPERATOR-ALGEBRAIC SHELL (unconditional, proved in §3 below).  Over
  the corpus's realized-correspondence algebra (`RealizedFiniteClosed-
  Correspondence`, `CycleClassOperatorPair.add/smul/comp`,
  `realizedWordPair`), the word `[Delta] - [U] - [V]` is an exact
  cycle-class operator pair whose cohomological operator is the difference of
  the three letter operators and whose fiber operator `kunnethProjector` is
  an IDEMPOTENT projector carrying the three-way decomposition
  `pi + U + V = id` — conditional ONLY on the four operator computations of
  the classical report (the named leaf below).

* THE NAMED CLASSICAL LEAF (surface world; exact statement).  The four
  operator computations are the hypotheses of `kunnethProjector_idempotent`:
  (K1) the diagonal letter acts as the identity on the Hodge fiber
       (`hDeltaid`);
  (K2) the point-left letter is idempotent (`hU2`);
  (K3) the point-right letter is idempotent (`hV2`);
  (K4) the two point letters are orthogonal (`hUV`, `hVU`).
  Classically these are the pushforward / projection-formula computations on
  an actual smooth projective surface: `U_*` is the projection onto the
  `H^0`-sector and `V_*` the projection onto the `H^4`-sector (both killed
  on middle-degree classes), and the diagonal acts as the identity.  The
  corpus carries no surface pushforward or projection-formula API beyond the
  spine's endomorphism graphs (grep-verified: no `projection_formula`, no
  surface `pushforward`), so the four computations are NOT proved here; they
  are stated exactly, and everything else is proved from them.

* THE T-PURE NORMALIZATION (pure algebra, proved in §1 and §3).  The corner
  map `T |-> P * T * P` at an idempotent fiber operator multiplies corners
  (`idempotent_corner_mul`, `chart_corner_law`): idempotent corners satisfy
  `(P T P)(P T' P) = P T P T' P` — the operator content of the classical
  normalization `Z^T := Z_T o Z o Z_T` — instantiated unconditionally at the
  finite world (`fiberDiagProjector_corner`).

No `sorry`, no new `axiom`, no `native_decide`, no kernel bypass.  The
expected axiom set for every receipt is
`[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTDiagonalSeedUnit

namespace GSTSurfaceAlgebraicProjectors

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}
variable (N : ℕ) [NeZero N]

/-! ## §1 Abstract projector algebra over a rational vector space

The pure-operator laws that make the classical Theorem B formalizable: an
idempotent operator is a projector onto its range (its range is exactly its
fixed-point set), the difference of the identity with two orthogonal
idempotents is again an idempotent with the expected fixed points, and the
corner map at an idempotent multiplies corners.  Everything in this section
is unconditional algebra over an arbitrary rational vector space. -/

section AbstractProjectorAlgebra

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **AN IDEMPOTENT OPERATOR IS A PROJECTOR ONTO ITS RANGE.**  The range of
an idempotent operator is exactly its fixed-point set: the operator acts as
the identity precisely on the elements it produces. -/
theorem idempotent_range_iff_fixed (P : Module.End ℚ M)
    (hP : ∀ x : M, P (P x) = P x) (y : M) :
    y ∈ LinearMap.range P ↔ P y = y := by
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
    exact hP z
  · intro h
    exact LinearMap.mem_range.mpr ⟨y, h⟩

/-- **THE U-VANISHING LAW OF THE ORTHOGONAL DIFFERENCE.**  For an idempotent
`U` that annihilates the range of `V` on one side, the difference
`x - U x - V x` is killed by `U`. -/
theorem orthogonal_difference_vanish_U (U V : Module.End ℚ M)
    (hU : ∀ x : M, U (U x) = U x) (hUV : ∀ x : M, U (V x) = 0) (x : M) :
    U (x - U x - V x) = 0 := by
  rw [map_sub, map_sub, hU, hUV]
  simp

/-- **THE V-VANISHING LAW OF THE ORTHOGONAL DIFFERENCE.**  Symmetrically,
the difference `x - U x - V x` is killed by `V`. -/
theorem orthogonal_difference_vanish_V (U V : Module.End ℚ M)
    (hV : ∀ x : M, V (V x) = V x) (hVU : ∀ x : M, V (U x) = 0) (x : M) :
    V (x - U x - V x) = 0 := by
  rw [map_sub, map_sub, hVU, hV]
  simp

/-- **THE ORTHOGONAL-DIFFERENCE IDEMPOTENCE LAW.**  For orthogonal
idempotents `U`, `V` on a rational vector space, the operator
`pi x = x - U x - V x` is idempotent.  This is the abstract operator core of
the classical identity `pi_2 = Delta - U - V`: idempotence of the Künneth
projector follows from the idempotence and orthogonality of the two
point-sector projectors alone. -/
theorem orthogonal_difference_idempotent (U V : Module.End ℚ M)
    (hU : ∀ x : M, U (U x) = U x) (hV : ∀ x : M, V (V x) = V x)
    (hUV : ∀ x : M, U (V x) = 0) (hVU : ∀ x : M, V (U x) = 0) (x : M) :
    (x - U x - V x) - U (x - U x - V x) - V (x - U x - V x) = x - U x - V x := by
  rw [orthogonal_difference_vanish_U U V hU hUV x,
    orthogonal_difference_vanish_V U V hV hVU x]
  simp

/-- **THE FIXED-POINT LAW OF THE ORTHOGONAL DIFFERENCE.**  The operator
`x - U x - V x` fixes exactly the elements killed by both `U` and `V`: its
range (the image of the projector) is the common kernel of the two
point-sector projectors. -/
theorem orthogonal_difference_fixed_iff (U V : Module.End ℚ M)
    (hU : ∀ x : M, U (U x) = U x) (hV : ∀ x : M, V (V x) = V x)
    (hUV : ∀ x : M, U (V x) = 0) (hVU : ∀ x : M, V (U x) = 0) (x : M) :
    x - U x - V x = x ↔ U x = 0 ∧ V x = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hU0 : U x = U (x - U x - V x) := by rw [h]
      rw [orthogonal_difference_vanish_U U V hU hUV x] at hU0
      exact hU0
    · have hV0 : V x = V (x - U x - V x) := by rw [h]
      rw [orthogonal_difference_vanish_V U V hV hVU x] at hV0
      exact hV0
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- **THE THREE-WAY DECOMPOSITION LAW.**  The projector `x - U x - V x`
together with the two point-sector operators `U`, `V` decomposes the
identity: `pi + U + V = id`, the operator form of the Künneth splitting of
the diagonal into the middle projector and the two point projectors. -/
theorem orthogonal_difference_decomposition (U V : Module.End ℚ M) (x : M) :
    (x - U x - V x) + U x + V x = x := by
  abel

/-- **THE CORNER ALGEBRA LAW (THE T-PURE NORMALIZATION).**  For an
idempotent operator `P`, the corner map `T |-> P * T * P` multiplies
corners: the product of two corners is the corner of the product.  This is
the pure operator content of the classical T-pure normalization
`Z^T := Z_T o Z o Z_T`: T-pure normalized cycles compose multiplicatively
inside the corner. -/
theorem idempotent_corner_mul (P T T' : Module.End ℚ M)
    (hP : P * P = P) :
    (P * T * P) * (P * T' * P) = P * T * P * T' * P := by
  have hPp : ∀ x : M, P (P x) = P x := by
    intro x
    have h := LinearMap.congr_fun hP x
    rw [Module.End.mul_apply] at h
    exact h
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply]
  rw [hPp]

end AbstractProjectorAlgebra

/-! ## §2 The finite-world projectors (the unconditional seed)

At the finite-point self-product world, the diagonal point-pair letters
`E_ii := matrixUnitOp N i i` are the operators of ACTUAL cycles (the genuine
correspondences `pointPairGeometry N i i`), and they are the finite-world
projectors: idempotent, pairwise orthogonal, summing to the identity, each
of rank-one line range.  This is the unconditional instance of the
Theorem-B projector package. -/

/-- **THE MATRIX-UNIT COMPOSITION LAW.**  The point-pair letters compose
exactly as matrix units: `(r, c)` after `(r', c')` is `(r, c')` when the
column of the outer letter meets the row of the inner letter, and zero
otherwise.  This is the finite-world letter algebra behind all projector
laws below. -/
theorem matrixUnitOp_comp_apply (r c r' c' : Fin N)
    (u : RationalSingularCohomology (finitePointHodgeData N).analytification 0) :
    matrixUnitOp N r c (matrixUnitOp N r' c' u) =
      if c = r' then matrixUnitOp N r c' u else 0 := by
  by_cases hcr : c = r'
  · rw [if_pos hcr]
    apply (finitePointCohomologyIso N).injective
    rw [matrixUnitOp_apply, matrixUnitOp_apply, matrixUnitOp_apply]
    funext k
    by_cases hkr : k = r
    · simp [hkr, hcr]
    · simp [hkr]
  · rw [if_neg hcr]
    apply (finitePointCohomologyIso N).injective
    rw [matrixUnitOp_apply, matrixUnitOp_apply]
    -- have-hoist (the GSTFinitePointShiftWord.lean:696 pattern): the bare
    -- `rw [map_zero]` on the RHS dies at the coe-instance seam -- the goal's
    -- zero is HodgeData-typed while the iso's domain is native; hoist the
    -- push at the goal's own spelling (term mode, default transparency).
    have hz : (finitePointCohomologyIso N)
        (0 : RationalSingularCohomology (finitePointHodgeData N).analytification 0) =
        (0 : Fin N → ℚ) := map_zero _
    rw [hz]
    funext k
    by_cases hkr : k = r
    · simp [hkr, hcr]
    · simp [hkr]

/-- **THE DIAGONAL LETTERS ARE IDEMPOTENT.**  Each diagonal point-pair
letter's operator `E_ii` is idempotent — the first projector law, straight
from the matrix-unit composition law. -/
theorem matrixUnitOp_diag_idempotent (i : Fin N)
    (u : RationalSingularCohomology (finitePointHodgeData N).analytification 0) :
    matrixUnitOp N i i (matrixUnitOp N i i u) = matrixUnitOp N i i u := by
  rw [matrixUnitOp_comp_apply N i i i i u]
  simp

/-- **THE FINITE-WORLD DIAGONAL PROJECTORS.**  Each `E_ii` operator is
idempotent, and the diagonal letters sum to the identity operator — the
finite-world form of "the diagonal realizes the unit operator" (the sibling
unit law `diagonal_letters_id`, reused). -/
theorem finite_world_diagonal_projectors :
    (∀ (i : Fin N) (u : RationalSingularCohomology
        (finitePointHodgeData N).analytification 0),
        matrixUnitOp N i i (matrixUnitOp N i i u) = matrixUnitOp N i i u) ∧
    (∀ u : RationalSingularCohomology (finitePointHodgeData N).analytification 0,
        (∑ i : Fin N, matrixUnitOp N i i) u = u) :=
  ⟨fun i u => matrixUnitOp_diag_idempotent N i u, diagonal_letters_id N⟩

/-- **THE DIAGONAL LETTERS ARE PAIRWISE ORTHOGONAL.**  Distinct diagonal
letters annihilate one another: `E_ii E_jj = 0` for `i ≠ j`. -/
theorem finite_world_diagonal_projectors_orthogonal (i j : Fin N) (h : i ≠ j)
    (u : RationalSingularCohomology (finitePointHodgeData N).analytification 0) :
    matrixUnitOp N i i (matrixUnitOp N j j u) = 0 := by
  rw [matrixUnitOp_comp_apply N i i j j u, if_neg h]

/-- The `i`-th point class of the finite-point world, at the Hodge-data
spelling: the class of the genuine point cycle under the genuine degree
map. -/
noncomputable def ptClass (i : Fin N) :
    RationalSingularCohomology (finitePointHodgeData N).analytification 0 :=
  zeroCycleClass N (codimensionPointCycle (finitePointWorld N).X 0
    (finitePointPt N i))

/-- The point-class equation: the `i`-th point class reads as the `i`-th
indicator vector under the honest `H^0` iso. -/
theorem ptClass_iso (i : Fin N) :
    (finitePointCohomologyIso N) (ptClass N i) = Pi.single i (1 : ℚ) :=
  zeroCycleClass_point N i

/-- **THE LINE FORM OF THE DIAGONAL PROJECTOR.**  The `i`-th diagonal letter
acts on any class by scaling the `i`-th point class by the `i`-th
coordinate: `E_ii u = u_i * [pt_i]`.  In particular its range is the
point-class line — the rank-one content of the finite-world projectors. -/
theorem diagProjector_apply_line (i : Fin N)
    (u : RationalSingularCohomology (finitePointHodgeData N).analytification 0) :
    matrixUnitOp N i i u =
      ((finitePointCohomologyIso N) u i) • ptClass N i := by
  apply (finitePointCohomologyIso N).injective
  rw [matrixUnitOp_apply, cohomologyIso_smul, ptClass_iso]
  funext k
  by_cases hk : k = i
  · simp [hk, Pi.single_apply]
  · simp [hk, Pi.single_apply]

/-- **THE POINT CLASSES ARE FIXED BY THEIR OWN PROJECTOR.**  The `i`-th
point class is in the range of `E_ii` (it is the generator of the line). -/
theorem diagProjector_fixes_ptClass (i : Fin N) :
    matrixUnitOp N i i (ptClass N i) = ptClass N i := by
  rw [diagProjector_apply_line N i (ptClass N i), ptClass_iso N i]
  simp [Pi.single_apply]

/-- **THE RANK-ONE RANGE LAW.**  The range of the `i`-th diagonal letter is
exactly the point-class line: an element is in the range of `E_ii` iff it is
a rational multiple of the `i`-th point class. -/
theorem diagProjector_mem_range_iff (i : Fin N)
    (y : RationalSingularCohomology (finitePointHodgeData N).analytification 0) :
    y ∈ LinearMap.range (matrixUnitOp N i i) ↔ ∃ c : ℚ, y = c • ptClass N i := by
  constructor
  · intro hy
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨(finitePointCohomologyIso N) u i, diagProjector_apply_line N i u⟩
  · rintro ⟨c, rfl⟩
    refine LinearMap.mem_range.mpr ⟨(finitePointCohomologyIso N).symm
      (Pi.single i c), ?_⟩
    -- have-hoist (the GSTFinitePointShiftWord.lean:696 pattern): the bare
    -- `rw [diagProjector_apply_line]` dies at the coe-instance seam -- the
    -- symm-application is native-typed while matrixUnitOp's slot is
    -- HodgeData-typed; hoist the lemma at the goal's own spelling.
    have hd : matrixUnitOp N i i ((finitePointCohomologyIso N).symm
        (Pi.single i c)) =
        ((finitePointCohomologyIso N) ((finitePointCohomologyIso N).symm
          (Pi.single i c)) i) • ptClass N i :=
      diagProjector_apply_line N i _
    rw [hd, LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply]

/-- **THE FINITE-WORLD KÜNNETH DECOMPOSITION (THE UNCONDITIONAL SEED OF
THEOREM B).**  The full projector package at the finite-point world: the
diagonal letters are idempotent, pairwise orthogonal, sum to the identity,
and each has rank-one line range.  The identity splits as the sum of the
rank-one diagonal projectors — the finite-world instance of the classical
Künneth decomposition of the diagonal. -/
theorem finite_world_kunneth_decomposition :
    (∀ (i : Fin N) (u : RationalSingularCohomology
        (finitePointHodgeData N).analytification 0),
        matrixUnitOp N i i (matrixUnitOp N i i u) = matrixUnitOp N i i u) ∧
    (∀ (i j : Fin N), i ≠ j →
        ∀ u : RationalSingularCohomology (finitePointHodgeData N).analytification 0,
        matrixUnitOp N i i (matrixUnitOp N j j u) = 0) ∧
    (∀ u : RationalSingularCohomology (finitePointHodgeData N).analytification 0,
        (∑ i : Fin N, matrixUnitOp N i i) u = u) ∧
    (∀ (i : Fin N) (u : RationalSingularCohomology
        (finitePointHodgeData N).analytification 0),
        matrixUnitOp N i i u = ((finitePointCohomologyIso N) u i) • ptClass N i) :=
  ⟨fun i u => matrixUnitOp_diag_idempotent N i u,
   fun i j h u => finite_world_diagonal_projectors_orthogonal N i j h u,
   diagonal_letters_id N,
   fun i u => diagProjector_apply_line N i u⟩

/-- **HODGE COMPATIBILITY IS FREE AT THE FINITE-POINT WORLD.**  Every
point-pair letter (diagonal or not) is Hodge-compatible: the weight-`0`
rational Hodge fiber is forced top by the generic degree-zero law. -/
theorem pointPairLetter_hodgeCompatible (r c : Fin N) :
    (pointPairLetter N r c).HodgeCompatible := by
  intro alpha
  rw [rationalHodgeSubspace_eq_top_of_degree_zero (finitePointHodgeData N)]
  trivial

/-- The `i`-th diagonal letter's fiber operator: the finite-world projector
`E_ii` presented as an endomorphism of the genuine Hodge fiber (the exact
instance of the chart-level projector interface of §3). -/
noncomputable def fiberDiagProjector (i : Fin N) :
    Module.End ℚ (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0) :=
  (pointPairLetter N i i).hodgeOperator (pointPairLetter_hodgeCompatible N i i)

/-- **THE FIBER-LEVEL FINITE-WORLD PROJECTOR IS IDEMPOTENT.**  The diagonal
letter's fiber operator is idempotent on the Hodge fiber — the unconditional
instance of the chart projector law. -/
theorem fiberDiagProjector_idempotent (i : Fin N)
    (x : ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0) :
    fiberDiagProjector N i (fiberDiagProjector N i x) = fiberDiagProjector N i x := by
  apply Subtype.ext
  show matrixUnitOp N i i (matrixUnitOp N i i x.1) = matrixUnitOp N i i x.1
  exact matrixUnitOp_diag_idempotent N i x.1

/-! ## §3 The abstract surface projector laws over the correspondence algebra

Over the corpus's chart types (`RealizedFiniteClosedCorrespondence V H p`,
its words and operator pairs), we build the Theorem-B word
`[Delta] - [U] - [V]`, prove its operator identities, and package the
idempotence/decomposition laws conditional on the four classical operator
computations (the named leaf). -/

/-- Hodge compatibility for a realized-correspondence word: the word's
cohomological operator preserves the chart's rational Hodge fiber (the
word-level analogue of `RealizedFiniteClosedCorrespondence.HodgeCompatible`). -/
def WordHodgeCompatible (W : RealizedCorrespondenceWord V H p) : Prop :=
  ∀ alpha : ClassicalHodgeFiber V H p,
    (realizedWordPair W).cohomologyOperator alpha.1 ∈
      rationalHodgeSubspace (H.hodgeBigrading p)

/-- The fiber operator of a Hodge-compatible word: the word-level analogue
of `RealizedFiniteClosedCorrespondence.hodgeOperator`, built by the same
construction. -/
noncomputable def wordHodgeOperator (W : RealizedCorrespondenceWord V H p)
    (hW : WordHodgeCompatible W) :
    Module.End ℚ (ClassicalHodgeFiber V H p) where
  toFun alpha := ⟨(realizedWordPair W).cohomologyOperator alpha.1, hW alpha⟩
  map_add' := by
    intro a b
    ext
    simp
  map_smul' := by
    intro q a
    ext
    simp

/-- Nil-case cohomology-operator unfolding of a realized word (definitional). -/
theorem wordOp_nil :
    (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator =
      0 := rfl

/-- Cons-case cohomology-operator unfolding of a realized word
(definitional). -/
theorem wordOp_cons (q : ℚ) (R : RealizedFiniteClosedCorrespondence V H p)
    (W : RealizedCorrespondenceWord V H p) :
    (realizedWordPair ((q, R) :: W)).cohomologyOperator =
      q • R.cohomologyOperator + (realizedWordPair W).cohomologyOperator := rfl

/-- Nil-case native-operator unfolding of a realized word (definitional). -/
theorem wordOp_nil_cycle :
    (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cycleOperator =
      0 := rfl

/-- Cons-case native-operator unfolding of a realized word: the word acts on
native cycles by the rationally weighted sum of the letters' genuine native
operators (definitional). -/
theorem wordOp_cons_cycle (q : ℚ) (R : RealizedFiniteClosedCorrespondence V H p)
    (W : RealizedCorrespondenceWord V H p) :
    (realizedWordPair ((q, R) :: W)).cycleOperator =
      q • R.geometry.nativeOperator p + (realizedWordPair W).cycleOperator := rfl

/-- **THE KÜNNETH PROJECTOR WORD.**  The realized-correspondence word
`[Delta] - [U] - [V]` built from three genuine realized closed
correspondences: the diagonal letter and the two point-product letters.
Its operator pair is the operator of the actual cycle combination
`[Delta_S] - [{pt} x S] - [S x {pt}]` at the level the corpus provides. -/
noncomputable def kunnethProjectorWord
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p) :
    RealizedCorrespondenceWord V H p :=
  [(1, RΔ), (-1, RU), (-1, RV)]

/-- The unfolding equation of the Künneth projector word (definitional). -/
theorem kunnethProjectorWord_eq (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p) :
    kunnethProjectorWord RΔ RU RV = [(1, RΔ), (-1, RU), (-1, RV)] :=
  rfl

/-- **THE COHOMOLOGICAL OPERATOR OF THE PROJECTOR WORD.**  The word's
cohomological operator is the difference of the three letters' operators:
the operator of the actual cycle `Delta - U - V` is `Delta_* - U_* - V_*`. -/
theorem kunnethProjectorWord_cohomologyOperator
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p) :
    (realizedWordPair (kunnethProjectorWord RΔ RU RV)).cohomologyOperator =
      RΔ.cohomologyOperator - RU.cohomologyOperator - RV.cohomologyOperator := by
  rw [kunnethProjectorWord_eq, wordOp_cons, wordOp_cons, wordOp_cons, wordOp_nil]
  module

/-- **THE NATIVE OPERATOR OF THE PROJECTOR WORD.**  The word acts on native
cycles by the difference of the three letters' genuine native cycle
operators — the projector is the operator of an actual cycle-level
combination, not merely a cohomological one. -/
theorem kunnethProjectorWord_cycleOperator
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p) :
    (realizedWordPair (kunnethProjectorWord RΔ RU RV)).cycleOperator =
      RΔ.geometry.nativeOperator p - RU.geometry.nativeOperator p -
        RV.geometry.nativeOperator p := by
  rw [kunnethProjectorWord_eq, wordOp_cons_cycle, wordOp_cons_cycle,
    wordOp_cons_cycle, wordOp_nil_cycle]
  module

/-- **THE PROJECTOR WORD IS AN EXACT CYCLE-CLASS OPERATOR PAIR.**  The
Künneth word's native and cohomological operators fit into the exact
commuting square with the cycle-class map (the `CycleClassOperatorPair`
structure law, freely inherited by the word). -/
theorem kunnethProjectorWord_cycleClass_natural
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p)
    (Z : codimensionCycles V.X p) :
    H.cycleClass p ((realizedWordPair (kunnethProjectorWord RΔ RU RV)).cycleOperator Z) =
      (realizedWordPair (kunnethProjectorWord RΔ RU RV)).cohomologyOperator
        (H.cycleClass p Z) :=
  (realizedWordPair (kunnethProjectorWord RΔ RU RV)).cycleClass_cycleOperator Z

/-- **THE PROJECTOR WORD IS HODGE-COMPATIBLE.**  If the three letters
preserve the rational Hodge fiber, so does their formal difference: the
fiber operator below is well-defined whenever the letters are
Hodge-compatible. -/
theorem kunnethProjectorWord_hodgeCompatible
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p)
    (hΔ : RΔ.HodgeCompatible) (hU : RU.HodgeCompatible) (hV : RV.HodgeCompatible) :
    WordHodgeCompatible (kunnethProjectorWord RΔ RU RV) := by
  intro alpha
  rw [kunnethProjectorWord_cohomologyOperator]
  simp only [LinearMap.sub_apply]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (hΔ alpha) (hU alpha)) (hV alpha)

/-- **THE KÜNNETH PROJECTOR AT THE CHART.**  The fiber operator of the word
`[Delta] - [U] - [V]` on the genuine rational Hodge fiber — the chart-level
form of the surface Künneth projector `pi_2`. -/
noncomputable def kunnethProjector
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p)
    (hΔ : RΔ.HodgeCompatible) (hU : RU.HodgeCompatible) (hV : RV.HodgeCompatible) :
    Module.End ℚ (ClassicalHodgeFiber V H p) :=
  wordHodgeOperator (kunnethProjectorWord RΔ RU RV)
    (kunnethProjectorWord_hodgeCompatible RΔ RU RV hΔ hU hV)

/-- **THE FIBER READ OF THE KÜNNETH PROJECTOR.**  On the Hodge fiber, the
projector acts as the difference of the three letter operators. -/
theorem kunnethProjector_apply
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p)
    (hΔ : RΔ.HodgeCompatible) (hU : RU.HodgeCompatible) (hV : RV.HodgeCompatible)
    (x : ClassicalHodgeFiber V H p) :
    (kunnethProjector RΔ RU RV hΔ hU hV x).1 =
      RΔ.cohomologyOperator x.1 - RU.cohomologyOperator x.1 -
        RV.cohomologyOperator x.1 := by
  show (realizedWordPair (kunnethProjectorWord RΔ RU RV)).cohomologyOperator x.1 =
    RΔ.cohomologyOperator x.1 - RU.cohomologyOperator x.1 -
      RV.cohomologyOperator x.1
  rw [kunnethProjectorWord_cohomologyOperator]
  simp only [LinearMap.sub_apply]

/-- **THE KÜNNETH PROJECTOR IS IDEMPOTENT (THE SHELL THEOREM).**  Given the
FOUR CLASSICAL OPERATOR COMPUTATIONS — (K1) the diagonal letter acts as the
identity on the fiber, (K2)/(K3) the two point letters are idempotent, and
(K4) they are orthogonal — the word operator `[Delta] - [U] - [V]` is an
idempotent projector on the Hodge fiber.  The four hypotheses are the named
classical leaf of the surface world (the pushforward / projection-formula
computations on an actual smooth projective surface); everything else is
proved. -/
theorem kunnethProjector_idempotent
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p)
    (hΔ : RΔ.HodgeCompatible) (hU : RU.HodgeCompatible) (hV : RV.HodgeCompatible)
    (hΔid : ∀ x : ClassicalHodgeFiber V H p, RΔ.hodgeOperator hΔ x = x)
    (hU2 : ∀ x : ClassicalHodgeFiber V H p,
      RU.hodgeOperator hU (RU.hodgeOperator hU x) = RU.hodgeOperator hU x)
    (hV2 : ∀ x : ClassicalHodgeFiber V H p,
      RV.hodgeOperator hV (RV.hodgeOperator hV x) = RV.hodgeOperator hV x)
    (hUV : ∀ x : ClassicalHodgeFiber V H p,
      RU.hodgeOperator hU (RV.hodgeOperator hV x) = 0)
    (hVU : ∀ x : ClassicalHodgeFiber V H p,
      RV.hodgeOperator hV (RU.hodgeOperator hU x) = 0)
    (x : ClassicalHodgeFiber V H p) :
    kunnethProjector RΔ RU RV hΔ hU hV (kunnethProjector RΔ RU RV hΔ hU hV x)
      = kunnethProjector RΔ RU RV hΔ hU hV x := by
  apply Subtype.ext
  rw [kunnethProjector_apply, kunnethProjector_apply]
  have hy := kunnethProjector_apply RΔ RU RV hΔ hU hV x
  rw [← hy]
  have hΔx : RΔ.cohomologyOperator x.1 = x.1 := congrArg Subtype.val (hΔid x)
  have hUx : RU.cohomologyOperator (RU.cohomologyOperator x.1) =
      RU.cohomologyOperator x.1 := congrArg Subtype.val (hU2 x)
  have hVx : RV.cohomologyOperator (RV.cohomologyOperator x.1) =
      RV.cohomologyOperator x.1 := congrArg Subtype.val (hV2 x)
  have hUVx : RU.cohomologyOperator (RV.cohomologyOperator x.1) = 0 :=
    congrArg Subtype.val (hUV x)
  have hVUx : RV.cohomologyOperator (RU.cohomologyOperator x.1) = 0 :=
    congrArg Subtype.val (hVU x)
  have hΔy : RΔ.cohomologyOperator (kunnethProjector RΔ RU RV hΔ hU hV x).1 =
      (kunnethProjector RΔ RU RV hΔ hU hV x).1 :=
    congrArg Subtype.val (hΔid (kunnethProjector RΔ RU RV hΔ hU hV x))
  rw [hΔy]
  have hUy : RU.cohomologyOperator (kunnethProjector RΔ RU RV hΔ hU hV x).1 = 0 := by
    rw [hy, hΔx, map_sub, map_sub, hUx, hUVx]
    simp
  have hVy : RV.cohomologyOperator (kunnethProjector RΔ RU RV hΔ hU hV x).1 = 0 := by
    rw [hy, hΔx, map_sub, map_sub, hVUx, hVx]
    simp
  rw [hUy, hVy]
  simp

/-- **THE KÜNNETH PROJECTOR FIXES ITS RANGE.**  Under the four classical
operator computations, the projector acts as the identity on its range —
it is a projector onto its image in the exact sense of §1. -/
theorem kunnethProjector_fixes_range
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p)
    (hΔ : RΔ.HodgeCompatible) (hU : RU.HodgeCompatible) (hV : RV.HodgeCompatible)
    (hΔid : ∀ x : ClassicalHodgeFiber V H p, RΔ.hodgeOperator hΔ x = x)
    (hU2 : ∀ x : ClassicalHodgeFiber V H p,
      RU.hodgeOperator hU (RU.hodgeOperator hU x) = RU.hodgeOperator hU x)
    (hV2 : ∀ x : ClassicalHodgeFiber V H p,
      RV.hodgeOperator hV (RV.hodgeOperator hV x) = RV.hodgeOperator hV x)
    (hUV : ∀ x : ClassicalHodgeFiber V H p,
      RU.hodgeOperator hU (RV.hodgeOperator hV x) = 0)
    (hVU : ∀ x : ClassicalHodgeFiber V H p,
      RV.hodgeOperator hV (RU.hodgeOperator hU x) = 0)
    (y : ClassicalHodgeFiber V H p)
    (hy : y ∈ LinearMap.range (kunnethProjector RΔ RU RV hΔ hU hV)) :
    kunnethProjector RΔ RU RV hΔ hU hV y = y := by
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
  exact kunnethProjector_idempotent RΔ RU RV hΔ hU hV hΔid hU2 hV2 hUV hVU z

/-- **THE THREE-WAY KÜNNETH DECOMPOSITION AT THE CHART.**  The projector
together with the two point letters decomposes the identity on the Hodge
fiber: `pi + U + V = id` — the operator form of the classical splitting of
the diagonal into the middle projector and the two point-sector projectors.
Only the diagonal-acts-as-identity computation (K1) is needed. -/
theorem kunnethProjector_decomposition
    (RΔ RU RV : RealizedFiniteClosedCorrespondence V H p)
    (hΔ : RΔ.HodgeCompatible) (hU : RU.HodgeCompatible) (hV : RV.HodgeCompatible)
    (hΔid : ∀ x : ClassicalHodgeFiber V H p, RΔ.hodgeOperator hΔ x = x)
    (x : ClassicalHodgeFiber V H p) :
    kunnethProjector RΔ RU RV hΔ hU hV x + RU.hodgeOperator hU x +
      RV.hodgeOperator hV x = x := by
  apply Subtype.ext
  show (kunnethProjector RΔ RU RV hΔ hU hV x).1 + RU.cohomologyOperator x.1 +
      RV.cohomologyOperator x.1 = x.1
  have hΔx : RΔ.cohomologyOperator x.1 = x.1 := congrArg Subtype.val (hΔid x)
  rw [kunnethProjector_apply, hΔx]
  abel

/-- **A GENUINE CORRESPONDENCE WITH IDEMPOTENT OPERATOR IS A PROJECTOR ONTO
ITS IMAGE.**  If a realized closed correspondence's fiber operator is
idempotent (pointwise), then it acts as the identity on its range: its
operator is a projector onto its image, with no further geometric input. -/
theorem projector_of_idempotent_operator
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible)
    (hidem : ∀ x : ClassicalHodgeFiber V H p,
      R.hodgeOperator hR (R.hodgeOperator hR x) = R.hodgeOperator hR x)
    (y : ClassicalHodgeFiber V H p)
    (hy : y ∈ LinearMap.range (R.hodgeOperator hR)) :
    R.hodgeOperator hR y = y := by
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
  exact hidem z

/-- **THE CORNER ALGEBRA LAW AT THE CHART (THE T-PURE NORMALIZATION).**
For a realized correspondence with idempotent fiber operator `P`, the
corner map `T |-> P * T * P` multiplies corners:
`(P T P)(P T' P) = P T P T' P`.  This is the exact operator law behind the
classical T-pure normalization `Z^T := Z_T o Z o Z_T`: normalized cycles
compose multiplicatively inside the corner. -/
theorem chart_corner_law
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible)
    (hidem : ∀ x : ClassicalHodgeFiber V H p,
      R.hodgeOperator hR (R.hodgeOperator hR x) = R.hodgeOperator hR x)
    (T T' : Module.End ℚ (ClassicalHodgeFiber V H p)) :
    (R.hodgeOperator hR * T * R.hodgeOperator hR) *
        (R.hodgeOperator hR * T' * R.hodgeOperator hR) =
      R.hodgeOperator hR * T * R.hodgeOperator hR * T' * R.hodgeOperator hR := by
  refine idempotent_corner_mul _ _ _ ?_
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply]
  exact hidem x

/-- **THE UNCONDITIONAL FINITE-WORLD CORNER INSTANCE.**  At the finite-point
world the diagonal letters' fiber projectors are idempotent (proved above),
so the corner law fires unconditionally: the T-pure normalization's
multiplicativity holds at the finite-world seed with no classical input. -/
theorem fiberDiagProjector_corner (i : Fin N)
    (T T' : Module.End ℚ
      (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0)) :
    (fiberDiagProjector N i * T * fiberDiagProjector N i) *
        (fiberDiagProjector N i * T' * fiberDiagProjector N i) =
      fiberDiagProjector N i * T * fiberDiagProjector N i * T' *
        fiberDiagProjector N i :=
  chart_corner_law (pointPairLetter N i i) (pointPairLetter_hodgeCompatible N i i)
    (fiberDiagProjector_idempotent N i) T T'

/-! ## Receipts -/

#check idempotent_range_iff_fixed
#check orthogonal_difference_vanish_U
#check orthogonal_difference_vanish_V
#check orthogonal_difference_idempotent
#check orthogonal_difference_fixed_iff
#check orthogonal_difference_decomposition
#check idempotent_corner_mul
#check matrixUnitOp_comp_apply
#check matrixUnitOp_diag_idempotent
#check finite_world_diagonal_projectors
#check finite_world_diagonal_projectors_orthogonal
#check ptClass_iso
#check diagProjector_apply_line
#check diagProjector_fixes_ptClass
#check diagProjector_mem_range_iff
#check finite_world_kunneth_decomposition
#check pointPairLetter_hodgeCompatible
#check fiberDiagProjector_idempotent
#check fiberDiagProjector_corner
#check WordHodgeCompatible
#check wordHodgeOperator
#check kunnethProjectorWord
#check kunnethProjectorWord_cohomologyOperator
#check kunnethProjectorWord_cycleOperator
#check kunnethProjectorWord_cycleClass_natural
#check kunnethProjectorWord_hodgeCompatible
#check kunnethProjector
#check kunnethProjector_apply
#check kunnethProjector_idempotent
#check kunnethProjector_fixes_range
#check kunnethProjector_decomposition
#check projector_of_idempotent_operator
#check chart_corner_law

#print axioms orthogonal_difference_idempotent
#print axioms orthogonal_difference_fixed_iff
#print axioms orthogonal_difference_decomposition
#print axioms idempotent_corner_mul
#print axioms matrixUnitOp_comp_apply
#print axioms finite_world_diagonal_projectors
#print axioms finite_world_diagonal_projectors_orthogonal
#print axioms diagProjector_apply_line
#print axioms diagProjector_mem_range_iff
#print axioms finite_world_kunneth_decomposition
#print axioms fiberDiagProjector_idempotent
#print axioms fiberDiagProjector_corner
#print axioms kunnethProjectorWord_cohomologyOperator
#print axioms kunnethProjectorWord_cycleOperator
#print axioms kunnethProjectorWord_hodgeCompatible
#print axioms kunnethProjector_idempotent
#print axioms kunnethProjector_fixes_range
#print axioms kunnethProjector_decomposition
#print axioms projector_of_idempotent_operator
#print axioms chart_corner_law

end GSTSurfaceAlgebraicProjectors

end -- noncomputable section
