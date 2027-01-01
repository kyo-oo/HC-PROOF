import GLMProposed.GLMS38W06
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTClassicalHodgeCoherentNativeDescent

open scoped Classical

/-!
# GLM-PROPOSED — LEAN-UNCHECKED (session 038, W10)

The original-X atom compiler (assignment 10): from a point specification to the owner's
realized word, at the level of the owner's own carriers (`FiniteClosedCorrespondence`,
`graphCorrespondence`) and point images (`nativePointImage`, `targetAtomPresentation`).

* (1) LINEARITY — `cycleClass_pointImage_of_sum`: the map
  `K ↦ (x ↦ H.cycleClass p (K.nativePointImage p x))` sends a finite ℚ-combination of
  carriers to the same combination of point actions.  The owner sums words ONLY through the
  fold `realizedWordPair` (Algebra:256-262) and has no lemma at the point-image level, so this
  is proved from `List.sum` linearity and `map_add`/`map_smul`.  `realizedWord_pointAction`
  is the bridge: the owner's word acts on a point exactly by the same combination.
* (2) GRAPH RESIDUE LAW — `graph_nativePointImage_eq_zero`, `graph_nativePointImage_eq_smul`,
  `graph_pointAction`: for `K = graphCorrespondence φ` the owner's `nativePointImage p x` is
  `0` when `coheight (φ x) ≠ p` and `pointResidueWeight φ x • [φ x]` when `coheight (φ x) = p`.
  Only the RIGHT residue degree occurs (W7: a left multiplicity is missing for non-graph
  carriers).  `GraphResidueLaw` is the abstract interface; `realizes_of_graphResidueLaw` is
  its consequence (the point action of `K` is `x ↦ m_x • cl [φ x]` on the stratum, `0` off it).
* (3) SCALAR-WORD CRITERION — `point_identity_of_carrier_word`, `point_identity_of_word`,
  `point_identity_of_graph_word`: if a finite family of carriers with weights `q i` has
  point action `r (cl x) • cl c` at every genuine point (left side computed from the carriers,
  right side from a read fixed in advance), the owner's word built from those carriers
  realizes the BRIEF point identity.  `licensed_of_graph_word` adds the Hodge half.
  Every carrier in the family must be a LETTER (`IsCarrierLetter`): a pinned G0 input.

REPAIR NOTE (R-E, session 038): `open` block copied from W06 (its compile-green form), plus
`GSTClassicalHodgeProjectivePointTransport` (`pointResidueWeight`, `nativePointPushforward`,
`pointPushforwardPresentation_*`) and the nested namespace
`GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence` (`graphCorrespondence`).
`List.sum` takes no function in this Mathlib: every sum is written `(l.map f).sum` as in W06.
Statements are unchanged in meaning.
-/

open GSTProjectiveOverC
open AlgebraicGeometry
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeCoherentNativeDescent
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTPermanentDivision.S
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence

namespace GLMS38W10

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-! ### (1) Linearity of the point action -/

/-- Point image of a finite ℚ-word in carriers: the weighted sum of the carriers' point images. -/
noncomputable def wordPointImage (W : List (ℚ × FiniteClosedCorrespondence V)) (x : CodimensionPoint V.X p) :
    codimensionCycles V.X p :=
  (W.map fun w => w.1 • w.2.nativePointImage p x).sum

/-- The same ℚ-combination of point actions `K ↦ (x ↦ H.cycleClass p (K.nativePointImage p x))`. -/
noncomputable def wordPointAction (W : List (ℚ × FiniteClosedCorrespondence V)) (x : CodimensionPoint V.X p) :
    RationalSingularCohomology H.analytification (2 * p) :=
  (W.map fun w => w.1 • H.cycleClass p (w.2.nativePointImage p x)).sum

/-- **(1) LINEARITY OF THE POINT ACTION.** The class of the point image of a finite ℚ-word in
carriers is the same ℚ-combination of the point actions. -/
theorem cycleClass_pointImage_of_sum (W : List (ℚ × FiniteClosedCorrespondence V))
    (x : CodimensionPoint V.X p) :
    H.cycleClass p (wordPointImage W x) = wordPointAction W x := by
  induction W with
  | nil => simp only [wordPointImage, wordPointAction, List.map_nil, List.sum_nil, map_zero]
  | cons w t ih =>
    obtain ⟨a, K⟩ := w
    have h1 : wordPointImage ((a, K) :: t) x =
        a • K.nativePointImage p x + wordPointImage t x := rfl
    have h2 : wordPointAction ((a, K) :: t) x =
        a • H.cycleClass p (K.nativePointImage p x) + wordPointAction t x := rfl
    rw [h1, h2, map_add, map_smul, ih]

/-- **Bridge to the owner's word sum.** The owner's `realizedWordPair` folds a word of
letters with `CycleClassOperatorPair.add`/`smul`; on a genuine point class the result is
exactly `wordPointAction` of the carriers of the letters (with their weights). -/
theorem realizedWord_pointAction (W : RealizedCorrespondenceWord V H p)
    (x : CodimensionPoint V.X p) :
    (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
      wordPointAction (W.map (fun w => (w.1, w.2.geometry))) x := by
  induction W with
  | nil =>
    change (0 : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)) _ = _
    simp only [LinearMap.zero_apply, wordPointAction, List.map_nil, List.sum_nil]
  | cons w t ih =>
    obtain ⟨q, R⟩ := w
    have ha : R.cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
        H.cycleClass p (R.geometry.nativePointImage p x) := (R.realizes_on_points x).symm
    change (q • R.operatorPair.cohomologyOperator
        (H.cycleClass p (codimensionPointCycle V.X p x))) +
        (realizedWordPair t).cohomologyOperator
          (H.cycleClass p (codimensionPointCycle V.X p x)) = _
    rw [RealizedFiniteClosedCorrespondence.operatorPair_cohomology, ha, ih]
    simp only [wordPointAction, List.map_cons, List.sum_cons]

/-- Combined form: the owner's word acts on a point by the class of the point image of the
ℚ-combination of its carriers. -/
theorem realizedWord_pointAction' (W : RealizedCorrespondenceWord V H p)
    (x : CodimensionPoint V.X p) :
    (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
      H.cycleClass p (wordPointImage (W.map (fun w => (w.1, w.2.geometry))) x) :=
  (realizedWord_pointAction W x).trans (cycleClass_pointImage_of_sum _ x).symm

/-! ### (2) The graph residue law at the owner's definitions -/

/-- **Off the stratum the point image of a graph carrier vanishes.** The owner's
`targetAtomPresentation` (FCC:126-130) is `0` unless `coheight (K.right z) = p`, and for a
graph the left fibre is the singleton `{x}` (FCC:247-258). -/
theorem graph_nativePointImage_eq_zero
    (φ : GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (x : CodimensionPoint V.X p) (h : Order.coheight (φ.hom x.1) ≠ p) :
    (graphCorrespondence φ).nativePointImage p x = 0 := by
  rw [FiniteClosedCorrespondence.graphCorrespondence_nativePointImage_eq, nativePointPushforward,
    pointPushforwardPresentation_eq_zero φ.hom p x h, realizeFiniteCodimensionPresentation,
    Finsupp.sum, Finsupp.support_zero, Finset.sum_empty]

/-- **On the stratum the point image of a graph carrier is the residue-degree multiple of the
image point.**  ONLY the right residue degree `[κ(x) : κ(φ x)]` occurs; there is no left
multiplicity (for a graph the left degree is `1`, so this is the correct pushforward). -/
theorem graph_nativePointImage_eq_smul
    (φ : GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (x : CodimensionPoint V.X p) (h : Order.coheight (φ.hom x.1) = p) :
    (graphCorrespondence φ).nativePointImage p x =
      pointResidueWeight φ.hom x.1 • codimensionPointCycle V.X p ⟨φ.hom x.1, h⟩ := by
  rw [FiniteClosedCorrespondence.graphCorrespondence_nativePointImage_eq, nativePointPushforward,
    pointPushforwardPresentation_eq_single φ.hom p x h, realizeFiniteCodimensionPresentation_single]

/-- The graph residue law at the class level: the point action of `graphCorrespondence φ` is
`x ↦ pointResidueWeight φ x • cl [φ x]` on the stratum `coheight (φ x) = p` and `0` off it. -/
theorem graph_pointAction
    (φ : GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (x : CodimensionPoint V.X p) :
    H.cycleClass p ((graphCorrespondence φ).nativePointImage p x) =
      (if h : Order.coheight (φ.hom x.1) = p then
        pointResidueWeight φ.hom x.1 •
          H.cycleClass p (codimensionPointCycle V.X p ⟨φ.hom x.1, h⟩)
      else 0) := by
  by_cases h : Order.coheight (φ.hom x.1) = p
  · rw [graph_nativePointImage_eq_smul φ x h, map_smul]
    simp only [dif_pos h]
  · rw [graph_nativePointImage_eq_zero φ x h, map_zero]
    simp only [dif_neg h]

/-- **ABSTRACT RESIDUE LAW (interface for a general carrier).** A carrier `K` obeys the graph
residue law with target map `φ : V.X → V.X` and multiplicity `m : V.X → ℚ` when its point image
is `m x • [φ x]` on the stratum `coheight (φ x) = p` and `0` off it.  Graph carriers satisfy it
(`graphResidueLaw_graph`).  For a NON-graph carrier the owner's `targetAtomPresentation`
(FCC:120-130) keeps only the RIGHT residue degree of each fibre point, so the left
multiplicity is absent (W7: `C = {y² = x}` gives `1·[pt]`, not `2[pt]`). -/
def GraphResidueLaw (V : SmoothProjectiveComplexScheme) (p : ℕ) (K : FiniteClosedCorrespondence V)
    (φ : V.X → V.X) (m : V.X → ℚ) : Prop :=
  ∀ x : CodimensionPoint V.X p,
    K.nativePointImage p x =
      (if h : Order.coheight (φ x.1) = p then
        m x.1 • codimensionPointCycle V.X p ⟨φ x.1, h⟩
      else 0)

/-- Graph carriers obey the abstract residue law with `φ = f.hom` and the right residue degree. -/
theorem graphResidueLaw_graph
    (φ : GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V) :
    GraphResidueLaw V p (graphCorrespondence φ) φ.hom (fun y => pointResidueWeight φ.hom y) := by
  intro x
  by_cases h : Order.coheight (φ.hom x.1) = p
  · rw [graph_nativePointImage_eq_smul φ x h]
    exact (dif_pos h).symm
  · rw [graph_nativePointImage_eq_zero φ x h]
    exact (dif_neg h).symm

/-- **Consequence of the residue law:** the point action of `K` is `m_x • cl [φ x]` on the
stratum and `0` off it. -/
theorem pointAction_of_graphResidueLaw {K : FiniteClosedCorrespondence V} {φ : V.X → V.X}
    {m : V.X → ℚ} (hK : GraphResidueLaw V p K φ m) (x : CodimensionPoint V.X p) :
    H.cycleClass p (K.nativePointImage p x) =
      (if h : Order.coheight (φ x.1) = p then
        m x.1 • H.cycleClass p (codimensionPointCycle V.X p ⟨φ x.1, h⟩)
      else 0) := by
  rw [hK x]
  by_cases h : Order.coheight (φ x.1) = p
  · simp only [dif_pos h, map_smul]
  · simp only [dif_neg h, map_zero]

/-- **Realization from the residue law.** If on the stratum `m_x • cl [φ x]` is the scalar
word `r (cl x) • cl c`, and off the stratum the scalar word vanishes on the point classes,
then `K` realizes the scalar word `r ⊗ cl c` on points. -/
theorem realizes_of_graphResidueLaw {K : FiniteClosedCorrespondence V} {φ : V.X → V.X}
    {m : V.X → ℚ} (hK : GraphResidueLaw V p K φ m)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hstratum : ∀ x : CodimensionPoint V.X p, ∀ h : Order.coheight (φ x.1) = p,
      m x.1 • H.cycleClass p (codimensionPointCycle V.X p ⟨φ x.1, h⟩) =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c)
    (hoff : ∀ x : CodimensionPoint V.X p, Order.coheight (φ x.1) ≠ p →
      r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c = 0) :
    K.RealizesAmbientOnPoints (H := H) (LinearMap.smulRight r (H.cycleClass p c)) := by
  intro x
  rw [pointAction_of_graphResidueLaw hK x, LinearMap.smulRight_apply]
  by_cases h : Order.coheight (φ x.1) = p
  · simp only [dif_pos h, map_smul]
    exact hstratum x h
  · simp only [dif_neg h, map_zero]
    exact hoff x h

/-- Hence a carrier obeying the residue law gives the EXACT owner word for `r ⊗ cl c`
(W6's `word_of_carrier`). -/
theorem word_of_graphResidueLaw {K : FiniteClosedCorrespondence V} {φ : V.X → V.X}
    {m : V.X → ℚ} (hK : GraphResidueLaw V p K φ m)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hstratum : ∀ x : CodimensionPoint V.X p, ∀ h : Order.coheight (φ x.1) = p,
      m x.1 • H.cycleClass p (codimensionPointCycle V.X p ⟨φ x.1, h⟩) =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c)
    (hoff : ∀ x : CodimensionPoint V.X p, Order.coheight (φ x.1) ≠ p →
      r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c = 0) :
    ∃ W : RealizedCorrespondenceWord V H p,
      (realizedWordPair W).cohomologyOperator = LinearMap.smulRight r (H.cycleClass p c) :=
  GLMS38W06.word_of_carrier K r c (realizes_of_graphResidueLaw hK r c hstratum hoff)

/-! ### (3) The scalar-word criterion for finite families of carriers -/

/-- **PINNED G0 INPUT (per carrier).** A carrier is a LETTER when SOME linear operator is
licensed by it on points.  For the owner's FREE `cycleClass` this is not automatic: the point
action `x ↦ cl (K.nativePointImage p x)` must be consistent under ℚ-relations among point
classes (`ker cl ≤ ker (cl ∘ K.nativeOperator p)`). -/
def IsCarrierLetter (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (K : FiniteClosedCorrespondence V) : Prop :=
  ∃ T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p),
    K.RealizesAmbientOnPoints (H := H) T

/-- **(3) SCALAR-WORD CRITERION (operator form).** Let `l` be a finite family of carriers `K i`
with weights `q i`, each licensed on points by an operator `T i`.  If the ℚ-combination of the
carriers' point actions equals the scalar word `r (cl x) • cl c` at EVERY genuine codimension-`p`
point — the left side computed from the carriers, the right side from the read `r` and the
cycle `c` fixed in advance — then the owner's word built from the letters
`(q i, ⟨K i, T i, hK i⟩)` realizes the BRIEF point identity. -/
theorem point_identity_of_carrier_word {ι : Type*} (q : ι → ℚ)
    (K : ι → FiniteClosedCorrespondence V)
    (T : ι → RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p))
    (hK : ∀ i, (K i).RealizesAmbientOnPoints (H := H) (T i))
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (l : List ι)
    (hspec : ∀ x : CodimensionPoint V.X p,
      (l.map fun i => q i • H.cycleClass p ((K i).nativePointImage p x)).sum =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c) :
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ x : CodimensionPoint V.X p,
        (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
          r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c :=
  ⟨l.map fun i => (q i, ⟨K i, T i, hK i⟩),
    fun x => (GLMS38W06.word_eval_of_letters q K T hK l x).trans (hspec x)⟩

/-- **(3) SCALAR-WORD CRITERION (letter form).** Same statement with the operators supplied by
the letter hypothesis `IsCarrierLetter`. -/
theorem point_identity_of_word {ι : Type*} (l : List ι) (q : ι → ℚ)
    (K : ι → FiniteClosedCorrespondence V)
    (hlet : ∀ i, IsCarrierLetter V H p (K i))
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hspec : ∀ x : CodimensionPoint V.X p,
      (l.map fun i => q i • H.cycleClass p ((K i).nativePointImage p x)).sum =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c) :
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ x : CodimensionPoint V.X p,
        (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
          r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c := by
  have h : ∀ i, ∃ T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p),
      (K i).RealizesAmbientOnPoints (H := H) T := hlet
  choose T hK using h
  exact point_identity_of_carrier_word q K T hK r c l hspec

/-- The point action of a family of GRAPH carriers, written with the residue degrees:
`Σ_i q i • (m_i(x) • cl [φ_i x])` on the stratum, `0` for contracted points. -/
theorem graph_word_pointAction {ι : Type*} (l : List ι) (q : ι → ℚ)
    (φ : ι → GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (x : CodimensionPoint V.X p) :
    (l.map fun i => q i •
        H.cycleClass p ((graphCorrespondence (φ i)).nativePointImage p x)).sum =
      (l.map fun i => q i •
        (if h : Order.coheight ((φ i).hom x.1) = p then
          pointResidueWeight (φ i).hom x.1 •
            H.cycleClass p (codimensionPointCycle V.X p ⟨(φ i).hom x.1, h⟩)
        else 0)).sum := by
  simp only [graph_pointAction]

/-- **(3) SCALAR-WORD CRITERION FOR GRAPHS (residue form).** For a finite family of graph
carriers `graphCorrespondence (φ i)` with weights `q i`: if
`Σ_i q i • m_i(x) • cl [φ_i x] = r (cl x) • cl c` at every genuine point (with the convention
`0` for contracted points, `m_i(x) = pointResidueWeight (φ i) x = [κ(x) : κ(φ_i x)]`), and
every graph carrier in the family is a letter, then the owner's word `Σ_i q i • Γ_{φ_i}`
realizes the BRIEF point identity for `(r, c)`. -/
theorem point_identity_of_graph_word {ι : Type*} (l : List ι) (q : ι → ℚ)
    (φ : ι → GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (hlet : ∀ i, IsCarrierLetter V H p (graphCorrespondence (φ i)))
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hspec : ∀ x : CodimensionPoint V.X p,
      (l.map fun i => q i •
        (if h : Order.coheight ((φ i).hom x.1) = p then
          pointResidueWeight (φ i).hom x.1 •
            H.cycleClass p (codimensionPointCycle V.X p ⟨(φ i).hom x.1, h⟩)
        else 0)).sum =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c) :
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ x : CodimensionPoint V.X p,
        (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
          r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c :=
  point_identity_of_word l q (fun i => graphCorrespondence (φ i)) hlet r c
    (fun x => (graph_word_pointAction l q φ x).trans (hspec x))

/-- **From the point identity to the license (the `(r, c)`-local form of W6's
`licensed_of_pointIdentityToWord`).**  The owner's `point_adjust` (GSTSWordFusion.lean:572-580)
promotes the point identity to the EXACT operator `r ⊗ cl c`; Hodge stability holds because
`cl c` is Hodge.  One genuine letter is needed for `point_adjust`. -/
theorem licensed_of_graph_word {ι : Type*} (l : List ι) (q : ι → ℚ)
    (φ : ι → GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (hlet : ∀ i, IsCarrierLetter V H p (graphCorrespondence (φ i)))
    (hR : Nonempty (RealizedFiniteClosedCorrespondence V H p))
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hcHodge : H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hspec : ∀ x : CodimensionPoint V.X p,
      (l.map fun i => q i •
        (if h : Order.coheight ((φ i).hom x.1) = p then
          pointResidueWeight (φ i).hom x.1 •
            H.cycleClass p (codimensionPointCycle V.X p ⟨(φ i).hom x.1, h⟩)
        else 0)).sum =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c) :
    licensed H p (LinearMap.smulRight r (H.cycleClass p c)) := by
  obtain ⟨W, hW⟩ := point_identity_of_graph_word l q φ hlet r c hspec
  obtain ⟨R⟩ := hR
  obtain ⟨W', -, hW'⟩ :=
    GSTSConstructionField.QuantaFlux.Fusion.point_adjust H p
      (LinearMap.smulRight r (H.cycleClass p c)) W R hW
  refine ⟨⟨W', hW'⟩, ?_⟩
  intro y _
  rw [LinearMap.smulRight_apply]
  exact (rationalHodgeSubspace (H.hodgeBigrading p)).smul_mem (r y) hcHodge

end GLMS38W10

#print axioms GLMS38W10.cycleClass_pointImage_of_sum
#print axioms GLMS38W10.realizedWord_pointAction
#print axioms GLMS38W10.realizedWord_pointAction'
#print axioms GLMS38W10.graph_nativePointImage_eq_zero
#print axioms GLMS38W10.graph_nativePointImage_eq_smul
#print axioms GLMS38W10.graph_pointAction
#print axioms GLMS38W10.graphResidueLaw_graph
#print axioms GLMS38W10.pointAction_of_graphResidueLaw
#print axioms GLMS38W10.realizes_of_graphResidueLaw
#print axioms GLMS38W10.word_of_graphResidueLaw
#print axioms GLMS38W10.point_identity_of_carrier_word
#print axioms GLMS38W10.point_identity_of_word
#print axioms GLMS38W10.graph_word_pointAction
#print axioms GLMS38W10.point_identity_of_graph_word
#print axioms GLMS38W10.licensed_of_graph_word
