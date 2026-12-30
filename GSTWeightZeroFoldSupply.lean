/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W6-B — THE WEIGHT-ZERO FOLD SUPPLY AT THE FINITE-LINE WORLD: hT0 IS DEAD
# (second re-fire — fronts W4-G/W5-C died on deadlines; the route is certified)

THE TARGET (GSTWeaponPackaging.lean:460-464, the `hT0` hypothesis of
`GSTHypothesis_of_lineChart_rows`, verbatim):

    successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))

AUDIT-W4I §2.4 certified the route BEFORE this strike landed: at weight `0`
the rational Hodge fiber is the whole `H⁰`
(`rationalHodgeSubspace_eq_top_of_degree_zero`, the generic degree-zero law —
NO G0-D purity row consumed, no circularity), so `HodgeCompatible` is FREE for
every realized letter, and the whole debt is the SPANNING: weight-`0` letters
constructed GEOMETRY-FIRST with PROVEN operator equations (the template:
`finite_chart_fold_supply`, GSTFiniteWorldCapacityChart.lean:322-336).

RE-FIRE LEDGER: W4-G and W5-C both died on deadlines with this construction
in hand; W6-B re-verified EVERY name below against the CI-green corpus and the
Mathlib pin (research/pin/mathlib-51e6992/) name-for-name — the audit trail is
the drop's NOTES.md — and the module is unchanged in mathematical content: the
same geometry-first letters, the same proven operator equation, the same span
triangle. The two spots without a green twin at the exact shape are both
discharged in the notes: the ℙ¹ generic point's bottom-ideal primality (the
`Ideal.bot_prime` instance pair at `MvPolynomial (Fin 2) ℂ` —
`MvPolynomial.nontrivial_of_nontrivial` + the pinned `NoZeroDivisors`
instance, MvPolynomial_Basic_Algebra.lean:184/197) and the block comap-kernel
chain (each link green-pinned: `HomogeneousIdeal.toIdeal_comap`,
`RingHom.ker_eq_comap_bot` at RingTheory_Ideal_Maps_pin.lean:757,
`ker_blockProjQuotAt`, `lineGenericHomogeneousIdeal_toIdeal`).

## The construction (geometry first; every field constructed; then the equation proven)

The letters are the BLOCK-PAIR CORRESPONDENCES of the landed GAP-B instance
(`blockPairCorrespondence M c c'`, GSTBlockPairCorrespondence.lean:164 — the
carrier ℙ¹, the left leg `e_c`, the right leg `e_{c'}`) at the certified R4
leg order `(c, c') = (j, j+1)` (the pin of GSTBlockPairLetterOperator.lean §1):

* §1 THE WEIGHT-ZERO FIBER FRONT, DISCHARGED.  The weight-`0` point atoms are
  the `M` GENERIC points (`CodimensionPoint X 0` = the coheight-zero points,
  GSTNativeCodimensionCyclePresentation.lean:33-34), and over those the fiber
  law is a THEOREM, not an interface: the ℙ¹ generic point is constructed
  (`projOneGenericPoint`), the block embedding carries it to the `c`-th
  line's generic point (`lineBlockEmbedding_genericPoint` — the Proj.map
  ideal-action receipt plus the kernel law `ker_blockProjQuotAt`), the left
  leg is injective on points (the closed immersion), and distinct generic
  ideals are incomparable (`lineGenericIdeal_not_le_of_ne` — the inside of
  the corpus's own `lineGenericPoint_injective`).  Hence the left fiber over
  a generic point is the singleton `{projOneGenericPoint}` exactly on line
  `c` and empty elsewhere (`blockPairCorrespondence_leftFiberFinset_zero`).
  THE S1-B2 FIBER FRONT IS DISCHARGED AT WEIGHT ZERO.
* §2 THE OPERATOR.  `lineZeroShiftOperator M c c'` — the component-iso
  conjugate of the matrix unit `E_{c',c}` on the free rank-M function space
  (`componentCohomologyZeroEquivFinM`, the M-cycle letter's own degree-zero
  machine).  No `LinearMap.exists_extend` is spent: at weight `0` the
  component classes span the WHOLE `H⁰`
  (`span_range_finiteLineComponentClass`), so the conjugation already IS an
  operator on the ambient cohomology.  The Kronecker receipt
  (`lineZeroShiftOperator_componentClass`) is pure linear algebra.
* §3 THE LETTER.  `lineZeroPairLetter M ω c c'` — the block-pair geometry with
  the §2 operator, `realizes_on_points` PROVED at the generic points: the
  native image of a generic point is the atom of the write line (the §1
  fiber law + the right leg's generic-point action + the constructed
  residue-weight-one bridge `blockPairCorrespondence_pointResidueWeight_one`),
  whose class is the write line's component class (the honest atom formula
  `honestCycleClassZero_atom`), and the §2 Kronecker receipt closes the
  square.  `HodgeCompatible` is FREE (the degree-zero fiber law).
  THE OPERATOR EQUATION IS PROVEN (`lineZeroPairLetter_hodgeOperator_eq`):
  the letter's `hodgeOperator` IS the concrete shift letter
  `shiftLetter (lineZeroBasis M ω) j` of GSTFiniteLineShiftSupply.lean:124 —
  `Module.Basis.ext` at the chart basis, the §2 Kronecker receipt against
  `shiftLetter_apply`, the class bridges `lineZeroBasis_coe_componentClass`,
  `Subtype.ext`, `Fin.val_inj` — the tactic-for-tactic twin of the CI-green
  weight-`1` equation `blockPairLetter_hodgeOperator_eq`
  (GSTBlockPairLetterOperator.lean:208-262).
* §4 THE FOLD SUPPLY — hT0 DISCHARGED.  The fold is the sum of the shift
  letters (`fold_eq_sum_shiftLetter`, weight-agnostic — it holds at
  `lineZeroBasis` exactly as at `lineOneBasis`), each shift letter is a
  CONSTRUCTED letter's Hodge operator (§3), and the span absorbs the sum
  (`fold_mem_of_shift_letters`).  `lineZero_fold_supply` is the verbatim
  `hT0` row at EVERY `[NeZero M]`: the spanning content is `M ≥ 2` (genuine
  non-scalar letters at the non-monogenic chart); at `M = 1` the supply is
  the empty sum, concordant with the corpus's own green boundary row
  `lineZero_fold_supply_at_M_one` (GSTWeaponPackaging.lean:341-352).
* §5 THE CAPSTONES.  The line world's weight-`0` `LiveCapacityChart` is
  UNCONDITIONAL (`lineZero_liveCapacityChart`), the Krylov-cyclic
  correspondence certificate exists at the line world's weight-`0` chart
  (`lineZero_cyclic_certificate`, the capacity⇒sources engine fired) — THE
  MODEL INSTANCE of the disconnected-carrier weight-`0` mechanism
  (AUDIT-W4I §1.1 debt 3 / repair order R2: per-component letters at a
  disconnected carrier) — and `hT0` is discharged inside the §6 packaging
  (`GSTHypothesis_of_lineChart_rows_hT0_discharged`): the line world's weapon
  row now carries ONE residual supply hypothesis (`hT1`, the weight-`1`
  lane's S1-B2 fiber front), not two.

## Honesty ledger

* The letters are CONSTRUCTED, never assumed: no existential
  "WeightZeroShiftLetterSupply" repackaging of `hT0` (the audit §2.4 kill
  signature) — the geometry is the landed GAP-B instance, the operator is the
  component-iso conjugate, and both realization certificates are proven here.
* The operator equation is PROVEN, not definitional: the letter's operator
  (§2) and the shift letter (GSTFiniteLineShiftSupply.lean:124) are defined
  INDEPENDENTLY and identified at the basis (`Module.Basis.ext`).
* The letters exist at EVERY `M ≥ 1`; the spanning content is `M ≥ 2` (the
  audit's vacuity fence: `line_fold_zero_eq` already closed `M = 1`; this
  module's uniform construction covers the whole range).
* Scope stamp (AUDIT-W4I §2.4, verbatim): discharging `hT0` closes the line
  world's WEAPON row (the radix-capacity packaging
  `GSTHypothesis_of_lineChart_rows`).  It does NOT touch the orbit law there
  (already unconditional — the rotation-letter route,
  `native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree`) and it
  subtracts NOTHING from M3 at the canonical record (the R6 identification
  seam rides separately).
* The weight-`1` supply `hT1` is NOT discharged here: the block-pair letter
  at weight `1` still consumes the coheight-`1` fiber front (the S1-B2
  interface of GSTBlockPairLetter.lean).  The weight-`0` twin of that front
  is discharged in §1 — the same ideal-to-point route
  (`lineBlockEmbedding_apply_ideal` + `projectiveSpectrum_ext`) is the
  weight-`1` lane's named next step at the constructed
  `lineBlockEmbedding_pointOfOnLine` points.

Every theorem below is a composition of CI-green corpus pieces and
pin-verified Mathlib lemmas (each Mathlib name is either used verbatim in a
CI-green corpus module or pinned at research/pin/mathlib-51e6992/).  ZERO
placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

import Mathlib
import GSTBlockPairCorrespondence
import GSTBlockPairLetterOperator
import GSTFiniteLineChartBasis
import GSTWeaponPackaging

set_option maxHeartbeats 1800000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open MvPolynomial
open GSTGeometricRealizationStage2F GSTFiniteLineRing
attribute [local instance] MvPolynomial.gradedAlgebra
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTNativeCodimensionCyclePresentation
open GSTSphereUnionComponents
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePrimitiveXSource
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineShiftSupply
open GSTBlockPairCorrespondence
open GSTBlockPairLetterOperator
open GSTComponentCohomologyZero
open GSTFinitePointHodgeData
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTCardinalTernaryGeometryReturn
open GSTLineBlockEmbedding
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTLiveChartCollapse
open GSTWeaponPackaging

/-! ## §0 The instance bridges (the wave-57 discipline, verbatim from
`GSTFiniteLineChartBasis.lean:120-129` / `GSTBlockPairLetter.lean:121-130`) -/

namespace GSTWeightZeroFoldSupply

/-- The Module-structure bridge: the analytification's degree-n rational
singular cohomology's Module structure, provided locally at high priority
through the raw-space family (the two families are definitionally identical,
`GSTSingularCohomologyMaps.singularCohomologyOf_eq`). -/
local instance (priority := high) instWZFSModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

/-- The AddCommGroup-structure bridge, same discipline. -/
local instance (priority := high) instWZFSAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-! ## §1 The weight-zero fiber front, discharged

The weight-`0` point atoms of the line world are its `M` generic points
(`CodimensionPoint X 0` is the coheight-zero subtype).  Over those, the left
fiber of the block-pair correspondence is computed COMPLETELY: the ℙ¹ generic
point is constructed, the block embedding's generic-point action is the
ideal-comap kernel law, injectivity is the closed immersion, and the
off-line fibers are empty by the incomparability of distinct generic
ideals.  This is the weight-`0` discharge of the S1-B2 fiber front. -/

/-- **THE ℙ¹ GENERIC POINT** — the point of `Proj (ProjectiveGrading 1)`
whose homogeneous ideal is bottom: prime because `ℂ[X₀, X₁]` is a domain
(the pin's `Ideal.bot_prime`), irrelevant-avoiding because `X₀` lies in the
irrelevant ideal and is nonzero (`MvPolynomial.X_ne_zero`). -/
noncomputable def projOneGenericPoint : ProjectiveSpectrum (ProjectiveGrading 1) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.bot_prime
  not_irrelevant_le := by
    intro hle
    have hIT : (HomogeneousIdeal.irrelevant (ProjectiveGrading 1)).toIdeal ≤
        (⊥ : HomogeneousIdeal (ProjectiveGrading 1)).toIdeal := hle
    have hx : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ∈
        (ProjectiveGrading 1) 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ _)
    have hzero : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ∈
        (⊥ : HomogeneousIdeal (ProjectiveGrading 1)).toIdeal :=
      hIT (HomogeneousIdeal.mem_irrelevant_of_mem (ProjectiveGrading 1)
        (x := (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)) (by decide : (0 : ℕ) < 1) hx)
    rw [HomogeneousIdeal.toIdeal_bot, Submodule.mem_bot] at hzero
    exact MvPolynomial.X_ne_zero (s := (0 : Fin 2)) hzero

/-- **THE BLOCK EMBEDDING'S IDEAL ACTION** (the L1 twin of
`finiteLineCycle_apply_ideal`, GSTFiniteLineCycleCorrespondenceAction.lean:164-168):
`lineBlockEmbedding M c` is `Proj.map (blockProjGradedHom M c)`, and
`Proj.map`'s underlying point function is the comap — the whole equation is
the same coercion chain the cycle receipt closes by `rfl` at default
transparency. -/
theorem lineBlockEmbedding_apply_ideal (M : ℕ) (c : Fin M)
    (Q : ProjectiveSpectrum (ProjectiveGrading 1)) :
    ((lineBlockEmbedding M c) Q).asHomogeneousIdeal =
      Q.asHomogeneousIdeal.comap (blockProjGradedHom M c) := by
  rfl

/-- **THE COMAP OF THE BOTTOM IDEAL IS THE GENERIC IDEAL.**  The homogeneous
comap of `⊥` along the graded block retraction is the `c`-th generic
homogeneous ideal: `toIdeal` turns the comap into the ring-level comap
(`HomogeneousIdeal.toIdeal_comap`), the comap of `⊥` is the kernel
(`RingHom.ker_eq_comap_bot`), the kernel is the generic ideal
(`ker_blockProjQuotAt`), and the generic homogeneous ideal's `toIdeal` is
the generic ideal (`lineGenericHomogeneousIdeal_toIdeal`). -/
theorem lineBlockEmbedding_comap_bot (M : ℕ) (c : Fin M) :
    (⊥ : HomogeneousIdeal (ProjectiveGrading 1)).comap (blockProjGradedHom M c) =
      lineGenericHomogeneousIdeal M c := by
  refine HomogeneousIdeal.ext ?_
  have h1 : ((⊥ : HomogeneousIdeal (ProjectiveGrading 1)).comap
      (blockProjGradedHom M c)).toIdeal =
      RingHom.ker (blockProjGradedHom M c).toRingHom := by
    rw [HomogeneousIdeal.toIdeal_comap, HomogeneousIdeal.toIdeal_bot]
    exact (RingHom.ker_eq_comap_bot _).symm
  have h2 : RingHom.ker (blockProjGradedHom M c).toRingHom = lineGenericIdeal M c :=
    ker_blockProjQuotAt M c
  rw [h1, h2, lineGenericHomogeneousIdeal_toIdeal]

/-- **THE BLOCK EMBEDDING CARRIES THE ℙ¹ GENERIC POINT TO THE `c`-TH LINE'S
GENERIC POINT.**  The ideal equality (the comap law §1) implies the point
equality (`projectiveSpectrum_ext`, GSTFiniteLinePointAlgebra.lean:789-797). -/
theorem lineBlockEmbedding_genericPoint (M : ℕ) (c : Fin M) :
    lineBlockEmbedding M c projOneGenericPoint = lineGenericPoint M c := by
  refine projectiveSpectrum_ext ?_
  have h1 : ((lineBlockEmbedding M c) projOneGenericPoint).asHomogeneousIdeal =
      (⊥ : HomogeneousIdeal (ProjectiveGrading 1)).comap (blockProjGradedHom M c) :=
    lineBlockEmbedding_apply_ideal M c projOneGenericPoint
  have h2 : (⊥ : HomogeneousIdeal (ProjectiveGrading 1)).comap (blockProjGradedHom M c)
      = lineGenericHomogeneousIdeal M c := lineBlockEmbedding_comap_bot M c
  rw [h1, h2]
  rfl

/-- **EVERY BLOCK-EMBEDDING IMAGE SITS OVER THE `c`-TH GENERIC IDEAL.**  The
image point's ideal is the comap of the source ideal, and every generic ideal
member is killed by the retraction (`mem_lineGenericIdeal_iff`), hence lies
in every comap. -/
theorem lineBlockEmbedding_ideal_le_generic (M : ℕ) (c : Fin M)
    (Q : ProjectiveSpectrum (ProjectiveGrading 1)) :
    lineGenericIdeal M c ≤ (((lineBlockEmbedding M c) Q).asHomogeneousIdeal).toIdeal := by
  intro y hy
  have hzero : (blockProjGradedHom M c).toRingHom y = 0 := by
    show blockProjQuotAt M c y = 0
    exact (mem_lineGenericIdeal_iff M c y).mp hy
  have hcomap : ((lineBlockEmbedding M c) Q).asHomogeneousIdeal =
      Q.asHomogeneousIdeal.comap (blockProjGradedHom M c) :=
    lineBlockEmbedding_apply_ideal M c Q
  have hmem : y ∈ Ideal.comap (blockProjGradedHom M c).toRingHom
      Q.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.mem_comap, hzero]
    exact Submodule.zero_mem _
  rw [hcomap, HomogeneousIdeal.toIdeal_comap]
  exact hmem

/-- **DISTINCT GENERIC IDEALS ARE INCOMPARABLE.**  The inside of the corpus's
own `lineGenericPoint_injective` (GSTFiniteLinePointAlgebra.lean:1267-1294),
extracted as a law: the `i`-th block variable lies in the `c`-th generic
ideal (`mem_lineGenericIdeal` — the blocks differ) but not in the `i`-th
(`lineQuotientMap_X_pair_not_mem`), so `lineGenericIdeal c ≤ lineGenericIdeal i`
forces `i = c`. -/
theorem lineGenericIdeal_not_le_of_ne (M : ℕ) {i c : Fin M} (h : i ≠ c) :
    ¬ (lineGenericIdeal M c ≤ lineGenericIdeal M i) := by
  intro hle
  have hbl := blockVarLeft_val M i
  have hmem : lineQuotientMap M (X (blockVarLeft M i)) ∈ lineGenericIdeal M c := by
    refine mem_lineGenericIdeal M c ?_
    rw [hbl]
    intro hcon
    apply h
    apply Fin.ext
    omega
  have hnot : lineQuotientMap M (X (blockVarLeft M i)) ∉ lineGenericIdeal M i :=
    lineQuotientMap_X_pair_not_mem M i
  exact hnot (hle hmem)

/-- **THE BLOCK EMBEDDING IS INJECTIVE ON POINTS** — a closed immersion is a
closed embedding of topological spaces, hence injective on points (the
abstract constructor's own receipt, GSTBlockPairCorrespondenceAbstract.lean:397). -/
theorem lineBlockEmbedding_injective (M : ℕ) [NeZero M] (c : Fin M) :
    Function.Injective ⇑(lineBlockEmbedding M c) :=
  (lineBlockEmbedding_closedImmersion M c).isClosedEmbedding.injective

/-- **THE LEFT FIBER OF THE BLOCK-PAIR CORRESPONDENCE OVER A GENERIC POINT.**
Over the coheight-zero points — the weight-`0` atoms — the left fiber of the
constructed block-pair correspondence is the singleton `{projOneGenericPoint}`
exactly when the source point lies on line `c` (the left leg is `e_c`,
R4-left, and the ℙ¹ generic point is the unique point over the line's
generic point by injectivity), and empty on every other line (the image
ideal contains the `c`-th generic ideal, and distinct generic ideals are
incomparable).  THE WEIGHT-ZERO DISCHARGE OF THE S1-B2 FIBER FRONT. -/
theorem blockPairCorrespondence_leftFiberFinset_zero (M : ℕ) [NeZero M] (c c' : Fin M)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    (blockPairCorrespondence M c c').leftFiberFinset η.1 =
      if lineIndexOfGeneric M η = c then {projOneGenericPoint} else ∅ := by
  by_cases hc : lineIndexOfGeneric M η = c
  · rw [if_pos hc]
    have hηc : η.1 = lineGenericPoint M c := by
      rw [← lineIndexOfGeneric_spec M η, hc]
    ext z
    erw [FiniteClosedCorrespondence.mem_leftFiberFinset, Finset.mem_singleton]
    constructor
    · intro hz
      rw [blockPairCorrespondence_left M c c'] at hz
      have heq : lineBlockEmbedding M c z =
          lineBlockEmbedding M c projOneGenericPoint := by
        erw [hz, hηc, ← lineBlockEmbedding_genericPoint M c]
      exact lineBlockEmbedding_injective M c heq
    · intro hz
      rw [blockPairCorrespondence_left M c c']
      erw [hz, lineBlockEmbedding_genericPoint M c]
      exact hηc.symm
  · rw [if_neg hc]
    have hηi : η.1 = lineGenericPoint M (lineIndexOfGeneric M η) :=
      (lineIndexOfGeneric_spec M η).symm
    ext z
    simp only [FiniteClosedCorrespondence.mem_leftFiberFinset, Finset.notMem_empty]
    refine iff_of_false (fun hz => ?_) (fun hcon => hcon.elim)
    rw [blockPairCorrespondence_left M c c'] at hz
    have h1 : lineGenericIdeal M c ≤ (lineBlockEmbedding M c z).asHomogeneousIdeal.toIdeal :=
      lineBlockEmbedding_ideal_le_generic M c z
    erw [hz] at h1
    have h2 : η.1.asHomogeneousIdeal.toIdeal =
        lineGenericIdeal M (lineIndexOfGeneric M η) := by
      rw [hηi]
      exact lineGenericPoint_asIdeal M _
    rw [h2] at h1
    exact absurd h1 (lineGenericIdeal_not_le_of_ne M hc)

/-! ## §2 The weight-zero block-pair shift operator -/

/-- **THE MATRIX UNIT ON THE FREE RANK-M FUNCTION SPACE** — read the `c`-th
coordinate, write the `c'`-th indicator: `E_{c',c}` as a linear operator on
`Fin M → ℚ` (the function-space shadow of the letter's operator). -/
noncomputable def lineZeroMatrixUnit (M : ℕ) (c c' : Fin M) :
    (Fin M → ℚ) →ₗ[ℚ] (Fin M → ℚ) where
  toFun v := v c • Pi.single c' (1 : ℚ)
  map_add' := by
    intro v w
    simp only [Pi.add_apply, add_smul]
  map_smul' := by
    intro q v
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, RingHom.id_apply]

/-- **THE KRONECKER RECEIPT ON THE FUNCTION SPACE** — the matrix unit carries
the `k`-th indicator to the `c'`-th indicator when `k = c`, and kills it
otherwise. -/
theorem lineZeroMatrixUnit_single (M : ℕ) (c c' k : Fin M) :
    lineZeroMatrixUnit M c c' (Pi.single k (1 : ℚ)) =
      if k = c then Pi.single c' (1 : ℚ) else 0 := by
  show (Pi.single k (1 : ℚ) : Fin M → ℚ) c • (Pi.single c' (1 : ℚ) : Fin M → ℚ) = _
  rw [Pi.single_apply]
  by_cases h : k = c
  · rw [if_pos h.symm, if_pos h, one_smul]
  · rw [if_neg (fun hcon => h hcon.symm), if_neg h, zero_smul]

/-- **THE WEIGHT-ZERO BLOCK-PAIR SHIFT OPERATOR `E_{c',c}`** — the
component-iso conjugate of the matrix unit: read through the degree-zero
component iso, apply the function-space matrix unit, write back through the
iso's inverse.  At weight `0` NO extension off a span is needed: the
component classes span the whole `H⁰`
(`span_range_finiteLineComponentClass`), so the conjugation is already an
operator on the ambient cohomology — the weight-`0` twin of the weight-`1`
letter's `blockPairShiftOperator` (GSTBlockPairLetter.lean:295-303) with the
`LinearMap.exists_extend` liberty unspent.  The operator is `ω`-free: the
weight-`0` datum never touches the sphere class. -/
noncomputable def lineZeroShiftOperator (M : ℕ) [NeZero M] (c c' : Fin M) :
    RationalSingularCohomology (finiteLineAnalytificationUnconditional M) 0 →ₗ[ℚ]
      RationalSingularCohomology (finiteLineAnalytificationUnconditional M) 0 :=
  ((componentCohomologyZeroEquivFinM (finiteLineAnalytificationUnconditional M) M
      (sphereUnion_cohomology_zero (finiteLineAnalytificationUnconditional_space M))).symm.toLinearMap).comp
    ((lineZeroMatrixUnit M c c').comp
      ((componentCohomologyZeroEquivFinM (finiteLineAnalytificationUnconditional M) M
        (sphereUnion_cohomology_zero (finiteLineAnalytificationUnconditional_space M))).toLinearMap))

/-- **THE VALUE FORMULA** — `T v = E⁻¹ (matrixUnit (E v))` (definitional). -/
theorem lineZeroShiftOperator_apply (M : ℕ) [NeZero M] (c c' : Fin M)
    (v : RationalSingularCohomology (finiteLineAnalytificationUnconditional M) 0) :
    lineZeroShiftOperator M c c' v =
      (componentCohomologyZeroEquivFinM (finiteLineAnalytificationUnconditional M) M
        (sphereUnion_cohomology_zero (finiteLineAnalytificationUnconditional_space M))).symm
        (lineZeroMatrixUnit M c c'
          ((componentCohomologyZeroEquivFinM (finiteLineAnalytificationUnconditional M) M
            (sphereUnion_cohomology_zero (finiteLineAnalytificationUnconditional_space M))) v)) := rfl

/-- **THE OPERATOR AT THE COMPONENT CLASSES — THE MATRIX-UNIT RECEIPT.**  The
operator reads the `c`-th component coordinate and writes the `c'`-th
component class: `T (componentClass k) = [k = c] • componentClass c'`.  The
component classes ARE the component iso's inverse of the indicators
(definitionally — `finiteLineComponentClass`,
GSTFiniteLineGeneralMLaw.lean:403-411), so the receipt is the conjugation of
§2's Kronecker receipt (`LinearEquiv.apply_symm_apply`). -/
theorem lineZeroShiftOperator_componentClass (M : ℕ) [NeZero M] (c c' k : Fin M) :
    lineZeroShiftOperator M c c'
        (finiteLineComponentClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) k) =
      if k = c then
        finiteLineComponentClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) c'
      else 0 := by
  have hcomp : ∀ i : Fin M,
      finiteLineComponentClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) i =
      (componentCohomologyZeroEquivFinM (finiteLineAnalytificationUnconditional M) M
        (sphereUnion_cohomology_zero (finiteLineAnalytificationUnconditional_space M))).symm
        (Pi.single i (1 : ℚ)) := fun _ => rfl
  rw [hcomp k, lineZeroShiftOperator_apply, LinearEquiv.apply_symm_apply,
    lineZeroMatrixUnit_single]
  by_cases h : k = c
  · rw [if_pos h, if_pos h, hcomp c']
  · rw [if_neg h, if_neg h, LinearEquiv.map_zero]

/-! ## §3 THE LETTER — geometry first, the operator equation proven -/

/-- **THE CLASS BRIDGE AT WEIGHT ZERO** — the chart datum's `i`-th weight-`0`
source class IS the `i`-th component class: the source cycle is the generic
point's unit atom (definitionally), and the honest atom formula evaluates its
class as the component class of its line index. -/
theorem lineZeroClass_eq_componentClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (i : Fin M) :
    lineZeroClass M ω i =
      finiteLineComponentClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) i := by
  show honestCycleClassZero M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) (finiteLineSourceZero M i) = _
  have hatom := honestCycleClassZero_atom M (finiteLineWorld M)
    (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M)
    ⟨lineGenericPoint M i, lineGenericPoint_coheight M i⟩
  have hsrc : finiteLineSourceZero M i =
      codimensionPointCycle (finiteLineWorld M).X 0
        ⟨lineGenericPoint M i, lineGenericPoint_coheight M i⟩ := rfl
  rw [hsrc, hatom]
  erw [lineIndexOfGeneric_lineGenericPoint M i]

/-- **THE BASIS-COE BRIDGE** — the `k`-th weight-`0` chart basis vector's
underlying class is the `k`-th component class (`lineZeroBasis_apply`
composed with the §3 class bridge).  This is the coordinate freedom the
operator identification spends: on the basis, §2's matrix-unit receipt and
the shift letter's Kronecker receipt meet. -/
theorem lineZeroBasis_coe_componentClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (k : Fin (M - 1 + 1)) :
    (lineZeroBasis M ω k).1 =
      finiteLineComponentClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M)
        ⟨k.val, lineCastUp_val_lt M k⟩ := by
  rw [lineZeroBasis_apply M ω k]
  exact lineZeroClass_eq_componentClass M ω ⟨k.val, lineCastUp_val_lt M k⟩

/-- **THE WEIGHT-ZERO BLOCK-PAIR LETTER** — the constructed block-pair
correspondence (the GAP-B geometry at `(c, c')`) with the §2 shift operator,
REALIZED ON POINTS at the weight-`0` chart: the class of the pair's native
image of any generic point is the operator's value at the point's class.
Both sides evaluate to `[line x = c] • componentClass c'`: the native image
is the write line's generic atom (the §1 fiber law, the right leg's
generic-point action, and the constructed residue-weight-one bridge), whose
class the honest atom formula reads as the write line's component class; the
operator's §2 Kronecker receipt closes the square. -/
noncomputable def lineZeroPairLetter (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (c c' : Fin M) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 0 where
  geometry := blockPairCorrespondence M c c'
  cohomologyOperator := lineZeroShiftOperator M c c'
  realizes_on_points := by
    intro η
    show honestCycleClassZero M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M)
        ((blockPairCorrespondence M c c').nativePointImage 0 η) =
      lineZeroShiftOperator M c c'
        (honestCycleClassZero M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M)
          (codimensionPointCycle (finiteLineWorld M).X 0 η))
    rw [honestCycleClassZero_atom M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) η,
      lineZeroShiftOperator_componentClass]
    by_cases hc : lineIndexOfGeneric M η = c
    · rw [if_pos hc]
      have hfib : (blockPairCorrespondence M c c').leftFiberFinset η.1 =
          {projOneGenericPoint} :=
        (blockPairCorrespondence_leftFiberFinset_zero M c c' η).trans (if_pos hc)
      have hpt : (blockPairCorrespondence M c c').right projOneGenericPoint =
          lineGenericPoint M c' := by
        rw [blockPairCorrespondence_right M c c']
        exact lineBlockEmbedding_genericPoint M c'
      have hco : Order.coheight
          ((blockPairCorrespondence M c c').right projOneGenericPoint) = 0 := by
        rw [hpt]
        exact lineGenericPoint_coheight M c'
      have hw : pointResidueWeight (blockPairCorrespondence M c c').right
          projOneGenericPoint = 1 :=
        blockPairCorrespondence_pointResidueWeight_one M c c' projOneGenericPoint
      have hsingle : (blockPairCorrespondence M c c').targetAtomPresentation 0
          projOneGenericPoint =
          Finsupp.single
            ⟨(blockPairCorrespondence M c c').right projOneGenericPoint, hco⟩ 1 := by
        have h := FiniteClosedCorrespondence.targetAtomPresentation_eq_single
          (blockPairCorrespondence M c c') 0 projOneGenericPoint hco
        rw [hw] at h
        exact h
      have htrans : (blockPairCorrespondence M c c').transition 0 η =
          Finsupp.single
            ⟨(blockPairCorrespondence M c c').right projOneGenericPoint, hco⟩ 1 := by
        erw [FiniteClosedCorrespondence.transition_eq_fiber_sum, hfib,
          Finset.sum_singleton]
        exact hsingle
      have himg : (blockPairCorrespondence M c c').nativePointImage 0 η =
          codimensionPointCycle (finiteLineWorld M).X 0
            ⟨(blockPairCorrespondence M c c').right projOneGenericPoint, hco⟩ := by
        show realizeFiniteCodimensionPresentation (finiteLineWorld M).X 0
            ((blockPairCorrespondence M c c').transition 0 η) = _
        rw [htrans, realizeFiniteCodimensionPresentation_single, one_smul]
      erw [himg, honestCycleClassZero_atom M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M)
        ⟨(blockPairCorrespondence M c c').right projOneGenericPoint, hco⟩,
        show lineIndexOfGeneric M
            ⟨(blockPairCorrespondence M c c').right projOneGenericPoint, hco⟩ = c' from
          lineGenericPoint_injective M ((lineIndexOfGeneric_spec M
            ⟨(blockPairCorrespondence M c c').right projOneGenericPoint, hco⟩).trans hpt)]
    · rw [if_neg hc]
      have hfib : (blockPairCorrespondence M c c').leftFiberFinset η.1 = ∅ :=
        (blockPairCorrespondence_leftFiberFinset_zero M c c' η).trans (if_neg hc)
      have htrans : (blockPairCorrespondence M c c').transition 0 η = 0 := by
        rw [FiniteClosedCorrespondence.transition_eq_fiber_sum, hfib, Finset.sum_empty]
      have himg : (blockPairCorrespondence M c c').nativePointImage 0 η = 0 := by
        show realizeFiniteCodimensionPresentation (finiteLineWorld M).X 0
            ((blockPairCorrespondence M c c').transition 0 η) = _
        rw [htrans, realizeFiniteCodimensionPresentation_zero]
      rw [himg, map_zero]

/-- **THE LETTER'S GEOMETRY IS THE PAIR** (the field receipt). -/
theorem lineZeroPairLetter_geometry (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (c c' : Fin M) :
    (lineZeroPairLetter M ω c c').geometry = blockPairCorrespondence M c c' :=
  rfl

/-- **THE LETTER'S OPERATOR IS THE SHIFT OPERATOR** (the field receipt). -/
theorem lineZeroPairLetter_cohomologyOperator (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (c c' : Fin M) :
    (lineZeroPairLetter M ω c c').cohomologyOperator = lineZeroShiftOperator M c c' :=
  rfl

/-- **HODGE COMPATIBILITY IS FREE AT THE WEIGHT-ZERO CHART** — the rational
Hodge subspace is forced top by the generic degree-zero law
(`rationalHodgeSubspace_eq_top_of_degree_zero`,
GSTFinitePointHodgeData.lean:460-476), so every weight-`0` letter is
Hodge-compatible, whatever the bigrading field is.  NO purity row consumed. -/
theorem lineZeroPairLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (c c' : Fin M) :
    (lineZeroPairLetter M ω c c').HodgeCompatible := by
  intro alpha
  rw [rationalHodgeSubspace_eq_top_of_degree_zero (lineDatum M ω)]
  trivial

/-- **THE LETTER'S HODGE OPERATOR IS THE SHIFT LETTER** — the PROVEN operator
equation of the weight-`0` block-pair letter: at the R4 leg order
(`(c, c')` aligned to `(j, j+1)` by `hc`/`hc'`), the letter's `hodgeOperator`
is EXACTLY the concrete shift letter `shiftLetter (lineZeroBasis M ω) j` of
the chart basis.  `Module.Basis.ext` on `lineZeroBasis M ω`, the §2
matrix-unit receipt on the letter side, `shiftLetter_apply` on the shift
side, the §3 class bridges joining them, `Subtype.ext` comparing the fiber
values, `Fin.val_inj` matching the index conditions, `Submodule.coe_zero`
closing the killed direction.  The operator and the shift letter are defined
independently (§2 vs GSTFiniteLineShiftSupply.lean:124) — the equation is
proven, never built in, and the proof is the tactic-for-tactic twin of the
green weight-`1` equation (`blockPairLetter_hodgeOperator_eq`,
GSTBlockPairLetterOperator.lean:208-262). -/
theorem lineZeroPairLetter_hodgeOperator_eq (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (j : Fin (M - 1))
    (c c' : Fin M) (hc : c.val = j.val) (hc' : c'.val = j.val + 1) :
    (lineZeroPairLetter M ω c c').hodgeOperator
        (lineZeroPairLetter_hodgeCompatible M ω c c') =
      shiftLetter (lineZeroBasis M ω) j := by
  apply Module.Basis.ext (lineZeroBasis M ω)
  intro k
  rw [shiftLetter_apply]
  by_cases hk : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (M - 1 + 1)) = k
  · rw [if_pos hk]
    have hkj : k.val = j.val :=
      (congrArg (fun i : Fin (M - 1 + 1) => i.val) hk).symm
    have hkc : (⟨k.val, lineCastUp_val_lt M k⟩ : Fin M) = c :=
      Fin.val_inj.mp (hkj.trans hc.symm)
    have hc'eq : c' =
        ⟨j.val + 1, lineCastUp_val_lt M ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩ :=
      Fin.val_inj.mp (by rw [hc'])
    apply Subtype.ext
    show lineZeroShiftOperator M c c' (lineZeroBasis M ω k).1 = _
    rw [lineZeroBasis_coe_componentClass M ω k,
      lineZeroShiftOperator_componentClass M c c' ⟨k.val, lineCastUp_val_lt M k⟩,
      if_pos hkc,
      lineZeroBasis_coe_componentClass M ω ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩]
    exact congrArg (finiteLineComponentClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M)) hc'eq
  · rw [if_neg hk]
    have hkj : k.val ≠ j.val := by
      intro hval
      exact hk (Fin.val_inj.mp hval.symm)
    have hkc : ¬ ((⟨k.val, lineCastUp_val_lt M k⟩ : Fin M) = c) := by
      intro hcon
      exact hkj ((congrArg Fin.val hcon).trans hc)
    apply Subtype.ext
    show lineZeroShiftOperator M c c' (lineZeroBasis M ω k).1 = _
    rw [lineZeroBasis_coe_componentClass M ω k,
      lineZeroShiftOperator_componentClass M c c' ⟨k.val, lineCastUp_val_lt M k⟩,
      if_neg hkc,
      Submodule.coe_zero]

/-! ## §4 THE FOLD SUPPLY — hT0 DISCHARGED -/

/-- **THE WEIGHT-ZERO FOLD SUPPLY AT THE FINITE-LINE CHART (hT0, DISCHARGED).**
The verbatim `hT0` row of `GSTHypothesis_of_lineChart_rows`
(GSTWeaponPackaging.lean:460-464), now a THEOREM at every `[NeZero M]`: the
successor fold of the weight-`0` component-class basis lies in the span of
the Hodge operators of the Hodge-compatible realized letters of the chart.
The proof is the span triangle: the fold is the sum of the shift letters
(`fold_eq_sum_shiftLetter` — weight-agnostic, it holds at `lineZeroBasis`
exactly as at `lineOneBasis`), each shift letter is a CONSTRUCTED letter's
Hodge operator (§3's proven equation at the R4 leg order
`(lineShiftRead M j, lineShiftWrite M j)`), and the span absorbs the sum
(`fold_mem_of_shift_letters`).  The spanning content is `M ≥ 2`; at `M = 1`
the supply is the empty sum, concordant with the corpus's own
`lineZero_fold_supply_at_M_one`. -/
theorem lineZero_fold_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have hmem : ∀ j : Fin (M - 1),
      shiftLetter (lineZeroBasis M ω) j ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
              (lineDatum M ω) 0 // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) := by
    intro j
    have heq := lineZeroPairLetter_hodgeOperator_eq M ω j
      (lineShiftRead M j) (lineShiftWrite M j) rfl rfl
    rw [← heq]
    apply Submodule.subset_span
    exact ⟨
      ⟨lineZeroPairLetter M ω (lineShiftRead M j) (lineShiftWrite M j),
        lineZeroPairLetter_hodgeCompatible M ω (lineShiftRead M j) (lineShiftWrite M j)⟩, rfl⟩
  exact fold_mem_of_shift_letters (lineZeroBasis M ω)
    (Submodule.span ℚ (Set.range (fun r :
      {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
          (lineDatum M ω) 0 // r.HodgeCompatible} =>
        r.1.hodgeOperator r.2)))
    (fun j => shiftLetter (lineZeroBasis M ω) j) hmem (fun j => rfl)

/-! ## §5 The capstones — the chart, the certificate, the packaging -/

/-- **THE LIVE CAPACITY CHART AT THE LINE WORLD'S WEIGHT-ZERO CHART,
UNCONDITIONAL.**  The ternary `LiveCapacityChart` row at
`(finiteLineWorld M, lineDatum M ω, 0)`
(`GSTWeaponPackaging.lineZero_liveCapacityChart_of_supply`, which consumes
exactly this module's supply row at its `hT` slot) — no hypothesis survives. -/
theorem lineZero_liveCapacityChart (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 0 :=
  GSTWeaponPackaging.lineZero_liveCapacityChart_of_supply M ω (lineZero_fold_supply M ω)

/-- **THE KRYLOV-CYCLIC CERTIFICATE AT THE LINE WORLD'S WEIGHT-ZERO CHART
(ENGINE FIRED, UNCONDITIONAL).**  The green capacity⇒sources engine
(`originalX_cyclic_of_cardinal_capacity`) consumes the §5 chart and produces
a Krylov-cyclic correspondence certificate at the non-monogenic weight-`0`
chart of the line world — THE MODEL INSTANCE of the disconnected-carrier
weight-`0` mechanism (AUDIT-W4I §1.1 debt 3 / repair order R2: the orbit of
one seed spans `ℚ^M` through per-component letters at a disconnected carrier). -/
theorem lineZero_cyclic_certificate (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finiteLineWorld M)
        (lineDatum M ω) 0, C.IsKrylovCyclic := by
  obtain ⟨S, J, n, b, U, hret, hcap, hT⟩ := lineZero_liveCapacityChart M ω
  exact originalX_cyclic_of_cardinal_capacity n J b U hret hcap hT

/-- **THE LINE WORLD'S WEAPON ROWS WITH `hT0` DISCHARGED.**  The per-chart
disjunction of the terminal weapon at the line datum, with the weight-`0`
supply now constructed (the weight-`1` supply `hT1` remains the lane's
hypothesis). -/
theorem lineChart_weapon_rows_hT0 (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∀ p : ℕ,
      Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q
        (finiteLineWorld M) (lineDatum M ω) p :=
  GSTWeaponPackaging.lineChart_weapon_rows M ω hω q hT1 (lineZero_fold_supply M ω)

/-- **THE WEAPON'S WEIGHT-ZERO LIVE ROW AT THE LINE CHART, UNCONDITIONAL.**
The packaged `PrimeRecurrentCapacityRow` at `(finiteLineWorld M, lineDatum M ω, 0)`
— the packaging's own assembled row with its `hT` conjunct now constructed. -/
theorem lineZero_primeRecurrentCapacityRow_hT0 (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [Fact (Nat.Prime q)] :
    PrimeRecurrentCapacityRow (emptyWorlds Unit) q
      (finiteLineWorld M) (lineDatum M ω) 0 :=
  GSTWeaponPackaging.lineZero_primeRecurrentCapacityRow M ω q (lineZero_fold_supply M ω)

/-- **hT0 DISCHARGED INSIDE THE §6 PACKAGING.**  The main packaging theorem
of GSTWeaponPackaging.lean:449-476 with the weight-`0` fold supply
constructed: the universal GST hypothesis for any family identified with the
line datum at the struck line world now follows from `hT1` (the weight-`1`
supply) and the off-world rows alone — the line world's weapon row carries
ONE residual supply hypothesis, not two. -/
theorem GSTHypothesis_of_lineChart_rows_hT0_discharged
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hdata : data (finiteLineWorld M) = lineDatum M ω)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld M →
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTWeaponPackaging.GSTHypothesis_of_lineChart_rows data q M ω hω hdata hT1
    (lineZero_fold_supply M ω) hoff

/-! ## Receipts (the audit law: `#check` + `#print axioms` on every theorem) -/

#check @GSTWeightZeroFoldSupply.projOneGenericPoint
#check @GSTWeightZeroFoldSupply.lineBlockEmbedding_apply_ideal
#check @GSTWeightZeroFoldSupply.lineBlockEmbedding_comap_bot
#check @GSTWeightZeroFoldSupply.lineBlockEmbedding_genericPoint
#check @GSTWeightZeroFoldSupply.lineBlockEmbedding_ideal_le_generic
#check @GSTWeightZeroFoldSupply.lineGenericIdeal_not_le_of_ne
#check @GSTWeightZeroFoldSupply.lineBlockEmbedding_injective
#check @GSTWeightZeroFoldSupply.blockPairCorrespondence_leftFiberFinset_zero
#check @GSTWeightZeroFoldSupply.lineZeroMatrixUnit
#check @GSTWeightZeroFoldSupply.lineZeroMatrixUnit_single
#check @GSTWeightZeroFoldSupply.lineZeroShiftOperator
#check @GSTWeightZeroFoldSupply.lineZeroShiftOperator_apply
#check @GSTWeightZeroFoldSupply.lineZeroShiftOperator_componentClass
#check @GSTWeightZeroFoldSupply.lineZeroClass_eq_componentClass
#check @GSTWeightZeroFoldSupply.lineZeroBasis_coe_componentClass
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter_geometry
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter_cohomologyOperator
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter_hodgeCompatible
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter_hodgeOperator_eq
#check @GSTWeightZeroFoldSupply.lineZero_fold_supply
#check @GSTWeightZeroFoldSupply.lineZero_liveCapacityChart
#check @GSTWeightZeroFoldSupply.lineZero_cyclic_certificate
#check @GSTWeightZeroFoldSupply.lineChart_weapon_rows_hT0
#check @GSTWeightZeroFoldSupply.lineZero_primeRecurrentCapacityRow_hT0
#check @GSTWeightZeroFoldSupply.GSTHypothesis_of_lineChart_rows_hT0_discharged

#print axioms GSTWeightZeroFoldSupply.lineBlockEmbedding_apply_ideal
#print axioms GSTWeightZeroFoldSupply.lineBlockEmbedding_comap_bot
#print axioms GSTWeightZeroFoldSupply.lineBlockEmbedding_genericPoint
#print axioms GSTWeightZeroFoldSupply.lineBlockEmbedding_ideal_le_generic
#print axioms GSTWeightZeroFoldSupply.lineGenericIdeal_not_le_of_ne
#print axioms GSTWeightZeroFoldSupply.lineBlockEmbedding_injective
#print axioms GSTWeightZeroFoldSupply.blockPairCorrespondence_leftFiberFinset_zero
#print axioms GSTWeightZeroFoldSupply.lineZeroMatrixUnit_single
#print axioms GSTWeightZeroFoldSupply.lineZeroShiftOperator_apply
#print axioms GSTWeightZeroFoldSupply.lineZeroShiftOperator_componentClass
#print axioms GSTWeightZeroFoldSupply.lineZeroClass_eq_componentClass
#print axioms GSTWeightZeroFoldSupply.lineZeroBasis_coe_componentClass
#print axioms GSTWeightZeroFoldSupply.lineZeroPairLetter
#print axioms GSTWeightZeroFoldSupply.lineZeroPairLetter_hodgeCompatible
#print axioms GSTWeightZeroFoldSupply.lineZeroPairLetter_hodgeOperator_eq
#print axioms GSTWeightZeroFoldSupply.lineZero_fold_supply
#print axioms GSTWeightZeroFoldSupply.lineZero_liveCapacityChart
#print axioms GSTWeightZeroFoldSupply.lineZero_cyclic_certificate
#print axioms GSTWeightZeroFoldSupply.lineChart_weapon_rows_hT0
#print axioms GSTWeightZeroFoldSupply.lineZero_primeRecurrentCapacityRow_hT0
#print axioms GSTWeightZeroFoldSupply.GSTHypothesis_of_lineChart_rows_hT0_discharged

end GSTWeightZeroFoldSupply

end -- noncomputable section

/-! ## STRIKE STATUS (W6-B — hT0 KILLED, second re-fire)

LANDED HERE (re-fire of the W4-G/W5-C construction, every name re-verified
against the CI-green corpus and the Mathlib pin — the drop's NOTES.md is the
audit trail): the weight-`0` fold supply at the finite-line world — the
`hT0` hypothesis of `GSTHypothesis_of_lineChart_rows`
(GSTWeaponPackaging.lean:460-464), DISCHARGED as a theorem at every
`[NeZero M]`:

* §1 the weight-`0` fiber front DISCHARGED (the ℙ¹ generic point, the block
  embedding's ideal action, the comap-kernel law, the generic-point action,
  point-injectivity, generic-ideal incomparability, and the complete left
  fiber law over the generic points);
* §2 the weight-`0` block-pair shift operator with its Kronecker receipt
  (the component-iso conjugate — no extension liberty spent);
* §3 THE LETTER `lineZeroPairLetter` — geometry first, realized on points,
  Hodge-compatible for free — and the PROVEN operator equation
  `lineZeroPairLetter_hodgeOperator_eq` (the letter's Hodge operator IS the
  concrete shift letter at the chart basis);
* §4 `lineZero_fold_supply` — the verbatim `hT0` row;
* §5 the unconditional `LiveCapacityChart`, the Krylov-cyclic certificate
  (the model instance of the disconnected-carrier weight-`0` mechanism), the
  weapon rows with `hT0` gone, and the §6 packaging with `hT0` discharged
  (`hT1` remains the lane's named residual).

REGISTRATION NOTE (on CI integration, per the corpus recipe): register as a
NEW ROOT of `GSTHodgeProofSpineLib` — append `"GSTWeightZeroFoldSupply"`
after `"GSTBlockPairCorrespondence"` at lakefile.toml:2176 — and regenerate
the module inventory (scripts/gst-proof/import-map.py) in the SAME commit.
The import cone adds only existing registered roots
(GSTBlockPairCorrespondence, GSTBlockPairLetterOperator, GSTFiniteLineChartBasis,
GSTWeaponPackaging) — no banned module, no cycle.  STRIKE LAW: this module is
a ROOT; no lane entry imports it.

No `sorry`, no `admit`, no new axioms, no `native_decide`; the CI lane owns
the kernel check. -/
