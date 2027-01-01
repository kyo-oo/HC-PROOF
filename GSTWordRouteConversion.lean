/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# SWARM G5-6 — THE WORD-ROUTE CONVERSION AT THE MODEL WORLDS

THE SEAM.  The D-fold composition generalization
(GSTCompositionDFoldGeneralization.lean, W5-I) built the operator supply at ALL
word depths: `WordSupplySpan V H p` — the rational span of the Hodge operators of
all finite WORDS of Hodge-compatible realized letters (`SupplySpan` its depth-1
slice, `ComposedSupplySpan` its depth-2 slice), with the unconditional
inclusions `SupplySpan ≤ WordSupplySpan` and `ComposedSupplySpan ≤
WordSupplySpan`, and the crossing `WordSupplySpan ≤ SupplySpan` held ONLY
behind the corpus's named S1 input `PairwiseCompositeRealized V H p`
(GSTCorrespondenceComp.lean:284 — every pairwise composition of
Hodge-compatible realized letters is realized by a SINGLE genuine closed
correspondence).  This module closes the conversion — `WordSupplySpan =
SupplySpan`, the composed words become single letters — at the model worlds,
by DISCHARGING the input where the corpus's own rows reach it and by firing
the fiber-shape/squeeze engines where no composite geometry is ever needed.

THE THREE CONVERSION ENGINES (every one corpus-supported, zero new geometry):

* §1 THE VANISHING DISCHARGE.  A subsingleton degree-`2p` cohomology makes
  `RealizesAmbientOnPoints` a statement in a one-element module: the composite
  operator is realized on points by the INNER letter's OWN geometry
  (`CompositeRealized` for every pair, so `PairwiseCompositeRealized` holds
  outright).  The kernel-certified vanishing rows `finitePointCohomology_subsingleton`
  (GSTFinitePointCohomology.lean:607) and `twelvePointCohomology_subsingleton`
  (GSTTwelvePointCohomology.lean:539) discharge it at EVERY positive weight of
  the two point worlds — the conversion there is a THEOREM, no hypothesis.

* §2 THE FIBER-SHAPE ROWS.  A subsingleton FIBER needs no composite geometry
  at all: the supply span is `⊤` (W6-G's `supplySpan_eq_top_of_fiber_subsingleton`)
  and the word span is squeezed to it (`SupplySpan ≤ WordSupplySpan ≤ ⊤`).  The
  line world's dead weights `p ≥ 2` enter through the stash row
  (`rationalHodgeSubspace_stash_eq_bot`, GSTPositiveDimensionalLiveCoreKit.lean:239).
  The rank-1 twin: at a `Fin 1`-based fiber the identity letter alone spans the
  whole endomorphism algebra (`end_eq_sum_chartMatrixUnits` at `Fin 1`, the
  single unit IS the identity, `supplySpan_id` GSTCorrespondenceComp.lean:258).

* §3 THE MATRIX-UNIT SQUEEZE AT A DATUM.  Where the chart matrix units of the
  datum's basis are ALL single letters (the S-2 spanning face), the supply span
  is `⊤` and the conversion fires with NO composite geometry: the words were
  already inside the single-letter algebra.  At the line world's weight-0
  chart the premise is DISCHARGED here from the landed weight-0 block-pair
  letters (`lineZeroPairLetter`, GSTWeightZeroFoldSupply.lean:506 — the
  geometry EXISTS for every leg pair `(c, c')`), by proving the full-family
  operator equation (the general leg twin of the landed shift-leg equation
  `lineZeroPairLetter_hodgeOperator_eq`, :618).  At ℙⁿ the premise is the
  GL-2 matrix-unit supply — the named input of G5-8 — and the row stands
  conditional on exactly that.

THE MODEL-WORLD LEDGER (§4, the conversion table):

| world (constructed datum)          | weight      | row                                        | status      |
|-------------------------------------|-------------|--------------------------------------------|-------------|
| finite-point (`finitePointHodgeData N`) | `q+1`   | `finitePoint_wordRoute_conversion`         | THEOREM     |
| twelve-point (`twelvePointHodgeData`)   | `q+1`   | `twelvePoint_wordRoute_conversion`         | THEOREM     |
| line (`lineDatum M ω`)              | `q+2`       | `lineDatum_wordRoute_conversion_dead`      | THEOREM     |
| line (`lineDatum M ω`)              | `0`         | `lineDatum_wordRoute_conversion_zero`      | THEOREM     |
| line (`lineDatum 1 ω`)              | `1`         | `lineDatum_wordRoute_conversion_one`      | THEOREM     |
| line (`lineDatum M ω`)              | `1` (live)  | `lineDatum_wordRoute_conversion`          | under `PairwiseCompositeRealized` |
| ℙⁿ (`projectivePureDatum n` / `ambientGenuineDatum n D`) | all | `projective_wordRoute_conversion_*` | under matrix-unit letters (G5-8) |

THE OPEN INPUTS (§5, named exactly, no hiding): the line world's LIVE weight-1
chart (the composite bookkeeping G1/G2/G3 — the `residueDegree` composition law
exists in neither the corpus nor the pinned Mathlib); the point worlds' weight
0 (the per-component projector letters — G5-7's disconnected-carrier supply);
ℙⁿ's matrix-unit letters (G5-8); the quadric world rides the corpus's own §4
seam rows (GSTCorrespondenceComp.lean:340/:389 + GSTQuadricRulingLetterSupply's
three gates) and this module's instrument applies verbatim there.

THE ECS INTERPLAY (W5-I §3, restated so nobody reads a contradiction here):
at an ECS letter family the successor fold lies in NO word span of ANY depth —
the conversion transfers ONLY what the word route actually lands; it never
manufactures a fold supply.  Where the fold IS in the word span (the composed
supply, the D-fold response reading), the conversion rows below carry it into
the terminal weapon's SINGLE supply span — the line-chart rows
`lineOne_fold_supply_of_wordSupplySpan`/`_of_wordRoute` are exactly that, the
all-depth generalization of the landed depth-2 seam
`lineOne_fold_supply_of_composedSupplySpan` (GSTLineOneFoldSupply.lean:267).

STRUCTURAL TRUTH, STATED PLAINLY (twin of W6-G §3b): a subsingleton fiber
carries no `Fin (k+1)`-basis, so the vanishing-stratum conversion rows are
span-level receipts — the (iii) row can never be the obstruction at a dead
weight; the live charts are the line's `0` and `1` and ℙⁿ's every weight,
exactly where the table's nontrivial rows live.

ZERO `sorry`, ZERO `admit`, ZERO new axioms, no `native_decide`; the CI lane
owns the kernel check (repo law: no local Lean).
-/

import GSTCompositionDFoldGeneralization
import GSTGraphLetterLiaisonModelWorlds
import GSTWeightZeroFoldSupply

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTPersistentHilbertReturn
open GSTQuadricSupplyDischarge
open GSTCorrespondenceComp
open GSTCompositionDFoldGeneralization
open GSTCanonicalGraphLetterSupply
open GSTGraphLetterLiaisonModelWorlds
open GSTWeightZeroFoldSupply
open GSTProjectiveHodgeBigrading
open GSTG0DebtPn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTPositiveDimensionalLiveCoreKit

namespace GSTWordRouteConversion

/-! ## §0 The conversion instrument (any chart, the named input carried) -/

/-- **THE WORD-ROUTE CONVERSION.**  Under the corpus's own S1 input
`PairwiseCompositeRealized` (every pairwise composition of Hodge-compatible
realized letters is realized by a single genuine closed correspondence), the
all-depth word span COLLAPSES to the single-letter supply span: the composed
words become single letters.  Antisymmetry of W5-I's two inclusions — the
unconditional `supplySpan_le_wordSupplySpan` and the conditional
`wordSupplySpan_le_supplySpan` (which rides the corpus's word theorem
`supplySpan_of_compositeWord`, GSTCanonicalGraphLetterSupply.lean:678). -/
theorem wordRoute_conversion (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ)
    (hpair : PairwiseCompositeRealized V H p) :
    WordSupplySpan V H p = SupplySpan V H p :=
  le_antisymm (wordSupplySpan_le_supplySpan V H p hpair)
    (supplySpan_le_wordSupplySpan V H p)

/-- Element form of the conversion: whatever the word route (composed supply,
D-fold response reading, any finite word of letters) lands in the word span
crosses into the terminal weapon's SINGLE supply span. -/
theorem mem_supplySpan_of_mem_wordSupplySpan
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hpair : PairwiseCompositeRealized V H p)
    {L : Module.End ℚ (ClassicalHodgeFiber V H p)}
    (hL : L ∈ WordSupplySpan V H p) :
    L ∈ SupplySpan V H p :=
  wordSupplySpan_le_supplySpan V H p hpair hL

/-! ## §1 The vanishing discharge (the point worlds' dead strata) -/

/-- **THE VANISHING DISCHARGE OF THE COMPOSITE.**  At a subsingleton
degree-`2p` cohomology the pointwise realization equation
(`RealizesAmbientOnPoints`, GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231)
is a statement in a ONE-ELEMENT module: both of its sides are the unique class.
The INNER letter's OWN geometry realizes the composite operator on points, so
`CompositeRealized` holds for EVERY pair of letters — no composite carrier, no
closed immersion, no residue bookkeeping is ever read. -/
theorem compositeRealized_of_cohomology_subsingleton
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p)))
    (R T : RealizedFiniteClosedCorrespondence V H p) :
    CompositeRealized R T := by
  refine ⟨T.geometry, ?_⟩
  intro x
  exact @Subsingleton.elim _ hsub _ _

/-- **`PairwiseCompositeRealized` IS A THEOREM AT A VANISHING WEIGHT.**  The
S1 input discharged outright: every pairwise composition of Hodge-compatible
letters is compositely realized, because at a subsingleton degree-`2p`
cohomology everything is. -/
theorem pairwiseCompositeRealized_of_cohomology_subsingleton
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    PairwiseCompositeRealized V H p :=
  fun r₁ r₂ => compositeRealized_of_cohomology_subsingleton hsub r₁.1 r₂.1

/-- **THE CONVERSION AT A VANISHING WEIGHT.**  The word route converts with no
geometric input: the composed words are single letters because every
statement about classes is trivial there. -/
theorem wordRoute_conversion_of_cohomology_subsingleton
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    WordSupplySpan V H p = SupplySpan V H p :=
  wordRoute_conversion V H p
    (pairwiseCompositeRealized_of_cohomology_subsingleton hsub)

/-! ## §2 The fiber-shape rows (conversion without composite geometry) -/

/-- **THE `⊥`-FIBER SUBSINGLETON BRIDGE.**  A zero rational Hodge fiber is a
subsingleton: every member is `0`.  (The twin of W6-G's
`fiber_eq_bot_of_fiber_subsingleton`, the direction the dead-weight conversion
consumes.) -/
theorem fiber_subsingleton_of_fiber_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hbot : rationalHodgeSubspace (H.hodgeBigrading p) = ⊥) :
    Subsingleton (ClassicalHodgeFiber V H p) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have ha : a.1 ∈ (⊥ : Submodule ℚ
      (RationalSingularCohomology H.analytification (2 * p))) := by
    rw [← hbot]; exact a.2
  have hb : b.1 ∈ (⊥ : Submodule ℚ
      (RationalSingularCohomology H.analytification (2 * p))) := by
    rw [← hbot]; exact b.2
  have haeq : a.1 = 0 := (Submodule.mem_bot ℚ).mp ha
  have hbeq : b.1 = 0 := (Submodule.mem_bot ℚ).mp hb
  rw [haeq, hbeq]

/-- **THE SQUEEZE.**  A `⊤` supply span forces the word span onto it: the
single letters already span everything, so the all-depth word span — which
contains them — is exactly the same top.  This is the conversion at the S-2
spanning face, with NO composite geometry and NO vanishing. -/
theorem wordRoute_conversion_of_supplySpan_eq_top
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (htop : SupplySpan V H p = ⊤) :
    WordSupplySpan V H p = SupplySpan V H p := by
  have hle := supplySpan_le_wordSupplySpan V H p
  rw [htop] at hle
  exact (top_unique hle).trans htop.symm

/-- **THE CONVERSION AT A SUBSINGLETON FIBER.**  The dead-weight engine
(W6-G's `supplySpan_eq_top_of_fiber_subsingleton`) makes the supply span `⊤`,
the squeeze closes the conversion.  The composite-geometry question never
arises: the endomorphism algebra of a subsingleton fiber is itself trivial. -/
theorem wordRoute_conversion_of_fiber_subsingleton
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hsub : Subsingleton (ClassicalHodgeFiber V H p)) :
    WordSupplySpan V H p = SupplySpan V H p :=
  wordRoute_conversion_of_supplySpan_eq_top V H p
    (GSTGraphLetterLiaisonModelWorlds.supplySpan_eq_top_of_fiber_subsingleton hsub)

/-- **THE SUPPLY SPAN AT A RANK-1 FIBER IS `⊤`.**  At a one-dimensional fiber
the chart's single matrix unit IS the identity, and the identity is the
diagonal letter's own Hodge operator (`supplySpan_id`,
GSTCorrespondenceComp.lean:258 — the one unconditional letter): the
`Fin 1` matrix-unit decomposition writes every endomorphism as a multiple of
the identity.  (Structural twin of W6-G's dead-weight receipts: the subsingleton
fiber carries no chart at all, and the rank-1 fiber is the smallest chart that
does — the monogenic boundary.) -/
theorem supplySpan_eq_top_of_rank_one
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (b : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber V H p)) :
    SupplySpan V H p = ⊤ := by
  have b' : Module.Basis (Fin (0 + 1)) ℚ (ClassicalHodgeFiber V H p) := b
  have hunit : ∀ j k : Fin (0 + 1),
      chartMatrixUnit b' j k = LinearMap.id := by
    intro j k
    apply Module.Basis.ext b'
    intro i
    have hi : i.val = 0 := by have := i.isLt; omega
    have hj : j.val = 0 := by have := j.isLt; omega
    have hk : k.val = 0 := by have := k.isLt; omega
    have hik : i = k := Fin.val_inj.mp (by rw [hi, hk])
    have hij : i = j := Fin.val_inj.mp (by rw [hi, hj])
    subst hik
    subst hij
    rw [chartMatrixUnit_apply, if_pos rfl, LinearMap.id_apply]
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits b' T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  rw [hunit j k]
  exact supplySpan_id V H p

/-- **THE CONVERSION AT A RANK-1 FIBER.**  The monogenic boundary converts
unconditionally: the identity letter alone spans the endomorphism algebra. -/
theorem wordRoute_conversion_of_rank_one
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (b : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber V H p)) :
    WordSupplySpan V H p = SupplySpan V H p :=
  wordRoute_conversion_of_supplySpan_eq_top V H p (supplySpan_eq_top_of_rank_one b)

/-! ## §3 The matrix-unit squeeze at a datum (the S-2 spanning face) -/

/-- **MATRIX-UNIT LETTER SUPPLY AT A DATUM.**  Every chart matrix unit
`E_{j,k}` of the datum's fiber basis is the Hodge operator of a
Hodge-compatible realized letter — W2-D's `CanonicalMatrixUnitLetterSupply`
(GSTCanonicalGraphLetterSupply.lean:566) at an arbitrary datum.  This is the
GL-2/S-2 spanning premise the conversion squeeze consumes. -/
def DatumMatrixUnitLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)) : Prop :=
  ∀ q : Fin (n + 1) × Fin (n + 1),
    ∃ R : RealizedFiniteClosedCorrespondence V D p, ∃ hR : R.HodgeCompatible,
      R.hodgeOperator hR = chartMatrixUnit b q.1 q.2

/-- **MATRIX-UNIT LETTERS ⇒ THE SUPPLY SPAN IS `⊤`** — the datum-level twin of
`canonical_supplySpan_eq_top_of_matrixUnitLetters`
(GSTCanonicalGraphLetterSupply.lean:580): the double-sum decomposition
`end_eq_sum_chartMatrixUnits` writes every endomorphism as a rational
combination of supplied unit letters. -/
theorem supplySpan_eq_top_of_datumMatrixUnitLetters
    {V : SmoothProjectiveComplexScheme} {D : HodgeBigradedBettiData V}
    {p n : Nat} {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (h : DatumMatrixUnitLetterSupply V D p n b) :
    SupplySpan V D p = ⊤ := by
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits b T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨R, hR, hRop⟩ := h (j, k)
  rw [← hRop]
  exact Submodule.subset_span ⟨⟨R,hR⟩,rfl⟩

/-- **THE CONVERSION AT THE S-2 SPANNING FACE.**  Where the chart matrix units
are all single letters, the word route converts: the supply span is `⊤`, the
squeeze fires.  NO composite correspondence is built or assumed — the composed
words were inside the single-letter algebra all along. -/
theorem wordRoute_conversion_of_matrixUnitLetters
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (p n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (h : DatumMatrixUnitLetterSupply V D p n b) :
    WordSupplySpan V D p = SupplySpan V D p :=
  wordRoute_conversion_of_supplySpan_eq_top V D p
    (supplySpan_eq_top_of_datumMatrixUnitLetters h)

/-! ## §4 The model-world table -/

/-! ### §4.1 The finite-point world (every positive weight, no premise) -/

/-- **`PairwiseCompositeRealized` AT THE FINITE-POINT DATUM, EVERY POSITIVE
WEIGHT.**  The kernel-certified vanishing
(`finitePointCohomology_subsingleton`, GSTFinitePointCohomology.lean:607 —
the degree-`2p` cohomology of the discrete analytification is trivial for
`p ≥ 1`) discharges the S1 input through the §1 engine.  (Weight `0` is the
connected-component stratum: its letters are G5-7's per-component projector
supply — the named input, not claimed here.) -/
theorem finitePoint_pairwiseCompositeRealized (N : ℕ) [NeZero N] (q : ℕ) :
    PairwiseCompositeRealized (GSTFinitePointWorldCarrier.finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) (q + 1) := by
  have hsub : Subsingleton (RationalSingularCohomology
      (GSTFinitePointHodgeData.finitePointHodgeData N).analytification
        (2 * (q + 1))) := by
    rw [GSTFinitePointHodgeData.finitePointHodgeData_analytification_eq]
    exact GSTFinitePointCohomology.finitePointCohomology_subsingleton N
      (2 * (q + 1)) (by omega)
  exact pairwiseCompositeRealized_of_cohomology_subsingleton hsub

/-- **THE WORD-ROUTE CONVERSION AT THE FINITE-POINT DATUM, EVERY POSITIVE
WEIGHT — A THEOREM.**  The composed words are single letters at every dead
weight of the finite-point model world.  (Span-level receipt: the subsingleton
fiber carries no `Fin (k+1)`-basis — the dead weights admit no chart; the row
records that the word route can never be the obstruction there.) -/
theorem finitePoint_wordRoute_conversion (N : ℕ) [NeZero N] (q : ℕ) :
    WordSupplySpan (GSTFinitePointWorldCarrier.finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) (q + 1) =
    SupplySpan (GSTFinitePointWorldCarrier.finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) (q + 1) :=
  wordRoute_conversion _ _ _ (finitePoint_pairwiseCompositeRealized N q)

/-! ### §4.2 The twelve-point world (every positive weight, no premise) -/

/-- **`PairwiseCompositeRealized` AT THE TWELVE-POINT DATUM, EVERY POSITIVE
WEIGHT.**  The twelve-point twin of §4.1, riding
`twelvePointCohomology_subsingleton` (GSTTwelvePointCohomology.lean:539). -/
theorem twelvePoint_pairwiseCompositeRealized (q : ℕ) :
    PairwiseCompositeRealized GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) := by
  have hsub : Subsingleton (RationalSingularCohomology
      GSTTwelvePointHodgeData.twelvePointHodgeData.analytification
        (2 * (q + 1))) := by
    rw [GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq]
    exact GSTTwelvePointCohomology.twelvePointCohomology_subsingleton
      (2 * (q + 1)) (by omega)
  exact pairwiseCompositeRealized_of_cohomology_subsingleton hsub

/-- **THE WORD-ROUTE CONVERSION AT THE TWELVE-POINT DATUM, EVERY POSITIVE
WEIGHT — A THEOREM.** -/
theorem twelvePoint_wordRoute_conversion (q : ℕ) :
    WordSupplySpan GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) =
    SupplySpan GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) :=
  wordRoute_conversion _ _ _ (twelvePoint_pairwiseCompositeRealized q)

/-! ### §4.3 The line world: dead weights, weight 0, the monogenic boundary, the live chart -/

/-- **THE LINE DATUM'S DEAD FIBERS ARE SUBSINGLETONS.**  Weights `p ≥ 2` are
the stash (`stashBigrading` at degree `2p`, the datum's own `match`), whose
rational fiber is `⊥` (`rationalHodgeSubspace_stash_eq_bot`,
GSTPositiveDimensionalLiveCoreKit.lean:239 — the W6-G sector-criterion row
re-derived at the dead weights). -/
theorem lineDatum_deadFiber_subsingleton (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (q : ℕ) :
    Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) (q + 2)) := by
  have hbot : rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading (q + 2)) = ⊥ := by
    have hstash : (lineDatum M ω).hodgeBigrading (q + 2) =
        stashBigrading _ (2 * (q + 2)) := rfl
    rw [hstash]
    exact rationalHodgeSubspace_stash_eq_bot (q + 2) (by omega)
  exact fiber_subsingleton_of_fiber_eq_bot hbot

/-- **THE WORD-ROUTE CONVERSION AT THE LINE DATUM'S DEAD WEIGHTS — A
THEOREM.**  Weights `p ≥ 2`: the fiber is `⊥`, both spans are the top of the
trivial endomorphism algebra. -/
theorem lineDatum_wordRoute_conversion_dead (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (q : ℕ) :
    WordSupplySpan (finiteLineWorld M) (lineDatum M ω) (q + 2) =
    SupplySpan (finiteLineWorld M) (lineDatum M ω) (q + 2) :=
  wordRoute_conversion_of_fiber_subsingleton (lineDatum_deadFiber_subsingleton M ω q)

/-- **THE WEIGHT-0 BLOCK-PAIR LETTER'S HODGE OPERATOR IS THE FULL CHART MATRIX
UNIT `E_{j,k}`** — the general-leg twin of the landed shift-leg equation
(`lineZeroPairLetter_hodgeOperator_eq`, GSTWeightZeroFoldSupply.lean:618, the
tactic-for-tactic same proof with `chartMatrixUnit_apply` in place of
`shiftLetter_apply` and no index arithmetic): the letter that reads the
`k`-th component coordinate and writes the `j`-th component class IS the
chart unit that reads `k` and writes `j`, at every leg pair — the
full-family operator equation the weight-0 squeeze premise consumes. -/
theorem lineZeroPairLetter_hodgeOperator_eq_chartMatrixUnit (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (j k : Fin (M - 1 + 1)) :
    (lineZeroPairLetter M ω ⟨k.val, lineCastUp_val_lt M k⟩
        ⟨j.val, lineCastUp_val_lt M j⟩).hodgeOperator
      (lineZeroPairLetter_hodgeCompatible M ω ⟨k.val, lineCastUp_val_lt M k⟩
        ⟨j.val, lineCastUp_val_lt M j⟩) =
      chartMatrixUnit (lineZeroBasis M ω) j k := by
  apply Module.Basis.ext (lineZeroBasis M ω)
  intro i
  rw [chartMatrixUnit_apply]
  by_cases hik : i = k
  · rw [if_pos hik]
    have hic : (⟨i.val, lineCastUp_val_lt M i⟩ : Fin M) =
        ⟨k.val, lineCastUp_val_lt M k⟩ := by rw [hik]
    apply Subtype.ext
    show lineZeroShiftOperator M ⟨k.val, lineCastUp_val_lt M k⟩
        ⟨j.val, lineCastUp_val_lt M j⟩ (lineZeroBasis M ω i).1 = _
    rw [lineZeroBasis_coe_componentClass M ω i,
      lineZeroShiftOperator_componentClass M ⟨k.val, lineCastUp_val_lt M k⟩
        ⟨j.val, lineCastUp_val_lt M j⟩ ⟨i.val, lineCastUp_val_lt M i⟩,
      if_pos hic,
      lineZeroBasis_coe_componentClass M ω j]
  · rw [if_neg hik]
    have hic : ¬ ((⟨i.val, lineCastUp_val_lt M i⟩ : Fin M) =
        ⟨k.val, lineCastUp_val_lt M k⟩) := by
      intro hcon
      have he := congrArg (fun z : Fin M => z.val) hcon
      exact hik (Fin.ext he)
    apply Subtype.ext
    show lineZeroShiftOperator M ⟨k.val, lineCastUp_val_lt M k⟩
        ⟨j.val, lineCastUp_val_lt M j⟩ (lineZeroBasis M ω i).1 = _
    rw [lineZeroBasis_coe_componentClass M ω i,
      lineZeroShiftOperator_componentClass M ⟨k.val, lineCastUp_val_lt M k⟩
        ⟨j.val, lineCastUp_val_lt M j⟩ ⟨i.val, lineCastUp_val_lt M i⟩,
      if_neg hic,
      Submodule.coe_zero]

/-- **THE S-2 SPANNING PREMISE AT THE LINE WORLD'S WEIGHT-0 CHART IS
DISCHARGED.**  Every chart matrix unit of `lineZeroBasis` is the Hodge
operator of the landed weight-0 block-pair letter at the corresponding legs —
the full `M × M` unit family, from W6-B's constructed geometry (the letters
exist at every leg pair, only the operator equation was unstated until the
receipt above). -/
theorem lineDatum_matrixUnitLetterSupply_zero (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    DatumMatrixUnitLetterSupply (finiteLineWorld M) (lineDatum M ω) 0 (M - 1)
      (lineZeroBasis M ω) := by
  intro q
  refine ⟨lineZeroPairLetter M ω ⟨q.2.val, lineCastUp_val_lt M q.2⟩
      ⟨q.1.val, lineCastUp_val_lt M q.1⟩,
    lineZeroPairLetter_hodgeCompatible M ω ⟨q.2.val, lineCastUp_val_lt M q.2⟩
      ⟨q.1.val, lineCastUp_val_lt M q.1⟩, ?_⟩
  exact lineZeroPairLetter_hodgeOperator_eq_chartMatrixUnit M ω q.1 q.2

/-- **THE WORD-ROUTE CONVERSION AT THE LINE WORLD'S WEIGHT-0 CHART — A
THEOREM, NO HYPOTHESIS.**  The full matrix-unit family is supplied by the
landed block-pair letters, the supply span is `⊤`, the squeeze fires: at
weight `0` the composed words were single letters all along. -/
theorem lineDatum_wordRoute_conversion_zero (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    WordSupplySpan (finiteLineWorld M) (lineDatum M ω) 0 =
    SupplySpan (finiteLineWorld M) (lineDatum M ω) 0 :=
  wordRoute_conversion_of_matrixUnitLetters (finiteLineWorld M) (lineDatum M ω) 0
    (M - 1) (lineZeroBasis M ω) (lineDatum_matrixUnitLetterSupply_zero M ω)

/-- **THE WORD-ROUTE CONVERSION AT THE MONOGENIC LINE CHART (`M = 1`) — A
THEOREM.**  The weight-1 fiber of the one-line world carries the `Fin 1`
chart basis (`lineOneBasis`), the identity letter alone spans the
endomorphism algebra (§2's rank-1 row). -/
theorem lineDatum_wordRoute_conversion_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    WordSupplySpan (finiteLineWorld 1) (lineDatum 1 ω) 1 =
    SupplySpan (finiteLineWorld 1) (lineDatum 1 ω) 1 :=
  wordRoute_conversion_of_rank_one (lineOneBasis 1 ω hω)

/-- **THE WORD-ROUTE CONVERSION AT THE LINE WORLD'S LIVE WEIGHT-1 CHART — THE
NAMED S1 INPUT CARRIED OPENLY.**  This is the campaign's honest chart, and
here the composite geometry is REAL: the inner letter's native point image
need not realize the composite operator's class (the middle residue weights,
G3 — the `residueDegree` composition law exists in neither the corpus nor
the pinned Mathlib).  The conversion stands as the exact seam it is, and the
fold rows below consume it. -/
theorem lineDatum_wordRoute_conversion (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    WordSupplySpan (finiteLineWorld M) (lineDatum M ω) 1 =
    SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
  wordRoute_conversion (finiteLineWorld M) (lineDatum M ω) 1 hpair

/-- **THE FOLD SUPPLY TRANSFER AT THE LIVE CHART, ALL DEPTHS.**  Under the
named input, whatever the word route lands — a composed supply, a D-fold
response reading, any finite word of letters — carries into the terminal
weapon's SINGLE supply span.  The all-depth generalization of the landed
depth-2 seam `lineOne_fold_supply_of_composedSupplySpan`
(GSTLineOneFoldSupply.lean:267). -/
theorem lineOne_fold_supply_of_wordSupplySpan (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1)
    (hword : successorFold (M - 1) (lineOneBasis M ω hω)
        (lineOneBasis M ω hω).coord ∈
      WordSupplySpan (finiteLineWorld M) (lineDatum M ω) 1) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
  wordSupplySpan_le_supplySpan (finiteLineWorld M) (lineDatum M ω) 1 hpair hword

/-- The same transfer in the weapon's raw-span spelling (the campaign's exact
`lineOne_fold_supply` target shape). -/
theorem lineOne_fold_supply_of_wordRoute (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1)
    (hword : successorFold (M - 1) (lineOneBasis M ω hω)
        (lineOneBasis M ω hω).coord ∈
      WordSupplySpan (finiteLineWorld M) (lineDatum M ω) 1) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  lineOne_fold_supply_of_wordSupplySpan M ω hω hpair hword

/-! ### §4.4 The ambient projective worlds (the squeeze, under the GL-2 letters) -/

/-- **THE CONVERSION AT ℙⁿ'S CONSTRUCTED DATUM, UNDER THE MATRIX-UNIT
LETTERS.**  At the pure datum every realized letter is Hodge-compatible
(W6-G: the fiber is `⊤`), so the S-2 premise is purely operator content — the
GL-2 matrix-unit supply at the projective worlds (G5-8's named instances).
Under it the conversion fires: the words collapse into the single-letter
algebra. -/
theorem projective_wordRoute_conversion_pureDatum (n : ℕ) (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (projectivePureDatum n) p))
    (h : DatumMatrixUnitLetterSupply (projectiveWorld n) (projectivePureDatum n)
      p k b) :
    WordSupplySpan (projectiveWorld n) (projectivePureDatum n) p =
    SupplySpan (projectiveWorld n) (projectivePureDatum n) p :=
  wordRoute_conversion_of_matrixUnitLetters (projectiveWorld n)
    (projectivePureDatum n) p k b h

/-- **THE CONVERSION AT ℙⁿ'S AMBIENT DATUM** — the `ambientGenuineDatum n D`
twin (the G0-C-carrying carrier of GSTG0DebtPn §2). -/
theorem projective_wordRoute_conversion_ambientDatum (n : ℕ)
    (D : AmbientLinearSubspaceClassData) (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (ambientGenuineDatum n D) p))
    (h : DatumMatrixUnitLetterSupply (projectiveWorld n) (ambientGenuineDatum n D)
      p k b) :
    WordSupplySpan (projectiveWorld n) (ambientGenuineDatum n D) p =
    SupplySpan (projectiveWorld n) (ambientGenuineDatum n D) p :=
  wordRoute_conversion_of_matrixUnitLetters (projectiveWorld n)
    (ambientGenuineDatum n D) p k b h

/-! ## §5 The open-input ledger (named exactly, zero hiding)

L1 — THE LINE WORLD'S LIVE WEIGHT-1 CHART.  `PairwiseCompositeRealized
(finiteLineWorld M) (lineDatum M ω) 1` is the campaign's S1 seam at its
hottest point: G1/G2 (the composite carrier's closed immersion — refuted in
general by the `Δ ∪ Γ_τ` double cover, GSTCorrespondenceComp.lean:26-40) and
G3 (the middle residue bookkeeping — the `residueDegree` composition law,
absent from the corpus and the pinned Mathlib alike).  The DIRECT route to
the fold supply there is G5-1's S1-B2 rows (single block-pair letters, no
composition at all); the conversion rows above stand ready for whichever
route lands first.

L2 — THE POINT WORLDS' WEIGHT 0.  The conversion there needs the
per-component projector letters (G5-7's disconnected-carrier supply, the
Vandermonde engine): with the diagonal matrix units supplied, §3's squeeze
fires at weight `0` exactly as it does at the line world's.

L3 — ℙⁿ'S MATRIX-UNIT LETTERS.  The GL-2 supply at the projective worlds
(G5-8's named instances at the rank ≥ 2 charts) is the exact premise of §4.4;
at rank 1 §2's rank-one row already converts with no letters beyond the
diagonal.

L4 — THE QUADRIC WORLD.  G4's lane: the corpus's own seam rows
(`quadric_supplySpan_of_singleComposite` /
`quadric_supplySpan_of_pairwiseComposite`, GSTCorrespondenceComp.lean:340/:389,
and `QuadricRulingLetterSupply`'s three gates, GSTQuadricRulingLetterSupply.lean:545-565)
already carry the depth-1/depth-2 crossings under their named geometric
inputs; §0's instrument applies verbatim at the quadric datum.

L5 — THE ECS VERDICT STANDS UNTOUCHED.  At an ECS letter family the fold lies
in NO word span at ANY depth (GSTCompositionDFoldGeneralization.lean:567);
the conversion never contradicts it — it transfers membership, it does not
create it. -/

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/
#check GSTWordRouteConversion.wordRoute_conversion
#check GSTWordRouteConversion.mem_supplySpan_of_mem_wordSupplySpan
#check GSTWordRouteConversion.compositeRealized_of_cohomology_subsingleton
#check GSTWordRouteConversion.pairwiseCompositeRealized_of_cohomology_subsingleton
#check GSTWordRouteConversion.wordRoute_conversion_of_cohomology_subsingleton
#check GSTWordRouteConversion.fiber_subsingleton_of_fiber_eq_bot
#check GSTWordRouteConversion.wordRoute_conversion_of_supplySpan_eq_top
#check GSTWordRouteConversion.wordRoute_conversion_of_fiber_subsingleton
#check GSTWordRouteConversion.supplySpan_eq_top_of_rank_one
#check GSTWordRouteConversion.wordRoute_conversion_of_rank_one
#check GSTWordRouteConversion.DatumMatrixUnitLetterSupply
#check GSTWordRouteConversion.supplySpan_eq_top_of_datumMatrixUnitLetters
#check GSTWordRouteConversion.wordRoute_conversion_of_matrixUnitLetters
#check GSTWordRouteConversion.finitePoint_pairwiseCompositeRealized
#check GSTWordRouteConversion.finitePoint_wordRoute_conversion
#check GSTWordRouteConversion.twelvePoint_pairwiseCompositeRealized
#check GSTWordRouteConversion.twelvePoint_wordRoute_conversion
#check GSTWordRouteConversion.lineDatum_deadFiber_subsingleton
#check GSTWordRouteConversion.lineDatum_wordRoute_conversion_dead
#check GSTWordRouteConversion.lineZeroPairLetter_hodgeOperator_eq_chartMatrixUnit
#check GSTWordRouteConversion.lineDatum_matrixUnitLetterSupply_zero
#check GSTWordRouteConversion.lineDatum_wordRoute_conversion_zero
#check GSTWordRouteConversion.lineDatum_wordRoute_conversion_one
#check GSTWordRouteConversion.lineDatum_wordRoute_conversion
#check GSTWordRouteConversion.lineOne_fold_supply_of_wordSupplySpan
#check GSTWordRouteConversion.lineOne_fold_supply_of_wordRoute
#check GSTWordRouteConversion.projective_wordRoute_conversion_pureDatum
#check GSTWordRouteConversion.projective_wordRoute_conversion_ambientDatum

#print axioms GSTWordRouteConversion.wordRoute_conversion
#print axioms GSTWordRouteConversion.mem_supplySpan_of_mem_wordSupplySpan
#print axioms GSTWordRouteConversion.compositeRealized_of_cohomology_subsingleton
#print axioms GSTWordRouteConversion.pairwiseCompositeRealized_of_cohomology_subsingleton
#print axioms GSTWordRouteConversion.wordRoute_conversion_of_cohomology_subsingleton
#print axioms GSTWordRouteConversion.fiber_subsingleton_of_fiber_eq_bot
#print axioms GSTWordRouteConversion.wordRoute_conversion_of_supplySpan_eq_top
#print axioms GSTWordRouteConversion.wordRoute_conversion_of_fiber_subsingleton
#print axioms GSTWordRouteConversion.supplySpan_eq_top_of_rank_one
#print axioms GSTWordRouteConversion.wordRoute_conversion_of_rank_one
#print axioms GSTWordRouteConversion.supplySpan_eq_top_of_datumMatrixUnitLetters
#print axioms GSTWordRouteConversion.wordRoute_conversion_of_matrixUnitLetters
#print axioms GSTWordRouteConversion.finitePoint_pairwiseCompositeRealized
#print axioms GSTWordRouteConversion.finitePoint_wordRoute_conversion
#print axioms GSTWordRouteConversion.twelvePoint_pairwiseCompositeRealized
#print axioms GSTWordRouteConversion.twelvePoint_wordRoute_conversion
#print axioms GSTWordRouteConversion.lineDatum_deadFiber_subsingleton
#print axioms GSTWordRouteConversion.lineDatum_wordRoute_conversion_dead
#print axioms GSTWordRouteConversion.lineZeroPairLetter_hodgeOperator_eq_chartMatrixUnit
#print axioms GSTWordRouteConversion.lineDatum_matrixUnitLetterSupply_zero
#print axioms GSTWordRouteConversion.lineDatum_wordRoute_conversion_zero
#print axioms GSTWordRouteConversion.lineDatum_wordRoute_conversion_one
#print axioms GSTWordRouteConversion.lineDatum_wordRoute_conversion
#print axioms GSTWordRouteConversion.lineOne_fold_supply_of_wordSupplySpan
#print axioms GSTWordRouteConversion.lineOne_fold_supply_of_wordRoute
#print axioms GSTWordRouteConversion.projective_wordRoute_conversion_pureDatum
#print axioms GSTWordRouteConversion.projective_wordRoute_conversion_ambientDatum

end GSTWordRouteConversion

end -- noncomputable section

/-!
REGISTRATION NOTE (the push protocol): when promoted out of the draft lane,
register as a NEW ROOT of the `HCProof` library in lakefile.toml AFTER
`"GSTExoticDefectOperator"` in `GSTHodgeProofSpineLib` and in
`GSTSourceConstructionLib` (the double-registration pattern of 0bce330 /
522742c / 0b7a8ab), add the trigger path to the source-construction list,
`git add` BEFORE the inventory regen, regenerate
(scripts/gst-proof/import-map.py), Total +1, gates exit 0, ONE commit.
Expected CI repairs, if any, are naming/unfolding only:
(i) `intro x` after `refine ⟨T.geometry, ?_⟩` unfolds the plain def
`RealizesAmbientOnPoints`; if the elaborator refuses the unfold, preface the
`intro` with `show ∀ x : CodimensionPoint V.X p, _`;
(ii) `lineDatum_wordRoute_conversion_one`'s `lineOneBasis 1 ω hω` rides the
defeq `Fin (1 - 1 + 1) ≡ Fin 1` — if the elaborator balks, insert
`have hb : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber (finiteLineWorld 1)
(lineDatum 1 ω) 1) := lineOneBasis 1 ω hω` and pass `hb`;
(iii) `supplySpan_eq_top_of_rank_one`'s `have b' : ... := b` rides `Fin 1 ≡
Fin (0 + 1)` — the same `show`-cast cures it;
(iv) `lineZeroPairLetter_hodgeOperator_eq_chartMatrixUnit` is the
tactic-for-tactic twin of GSTWeightZeroFoldSupply.lean:618-658 — any red
there is repaired by the same move (the `if_pos`/`if_neg` spellings at
:629/:646);
(v) the `rw [← hbot]` inside `fiber_subsingleton_of_fiber_eq_bot` — if `rw`
refuses, replace by `hbot ▸ a.2`.
-/
