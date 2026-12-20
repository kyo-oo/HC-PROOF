/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTTwelvePointFoldWord
import GSTTwelvePointCohomology
import GSTTwelvePointWorldCarrier
import GSTTwelvePointAnalytification
import GSTTwelvePointHodgeData
import GSTFinitePointHodgeData
import GSTPersistentHilbertReturn
import GSTCanonicalGraphLetterSupply
import GSTCanonicalGenuineFamily
import GSTQuadricSupplyDischarge
import GSTLiveChartCollapse
import GSTStratificationGate

/-!
# G5-4 — GL-1 (THE GRAPH-LETTER HODGE LIAISON) AT TWELVE-POINT — THE DEDICATED WORLD MODULE

THE TARGET: GL-1 of `GSTCanonicalGraphLetterSupply` (W2-D §3) at
`twelvePointWorld` — the degree-0-correspondence Hodge law at the first
genuine world of the corpus: the spine's supplied pushforward operators
(G0-D) preserve the true rational Hodge sectors (G0-B) of
`twelvePointHodgeData`.  This is the per-world re-fire the swarm brief
orders: ONE world, ONE module, SELF-CONTAINED — the module imports the
twelve-point corpus and the supply instruments directly and never touches
`GSTGraphLetterLiaisonModelWorlds`, so the twelve-point row survives any
casualty in the multi-world module as an independently registered root.

THE WORLD'S FIBER LEDGER (all constructed, all kernel-certified upstream):
weight `0` is the LIVE rank-12 fiber — the entire `H⁰`, `⊤` by the generic
degree-zero law (`rationalHodgeSubspace_eq_top_of_degree_zero`, the
`Fin (2·0+1)` single-slot forcing) — and every positive weight is dead by
the honest cohomology vanishing (`H^{2p} = 0` for `2p ≥ 2`,
`deadFiber_subsingleton`).  So the liaison is derived at EVERY weight with
NO premise, NO identification, NO spine law beyond its fields:

* §1 the datum-level liaison `GraphLetterHodgeLiaisonAt` (every spine of
  the datum bound at once — the premises never mention a spine) with the
  two sector engines: a `⊤` fiber is preserved by every operator, a
  subsingleton fiber is `⊥` and a member's image is zero;
* §2 GL-1 at `twelvePointHodgeData` at every weight; every graph letter
  (`graphRealized G f`, every spine, every endomorphism) is
  `HodgeCompatible`; at weight `0` EVERY realized letter is compatible —
  the compatibility gate evaporates at the twelve-point world's live
  weight, exactly as at ℙⁿ;
* §3 the world's OWN letters: the 144 point-pair letters
  (`GSTTwelvePointFoldWord.pointPairLetter r c`, the closed point-pair
  subscheme with the matrix-unit operator `matrixUnitOp r c`) get their
  compatibility certificates, their operator receipts, the class-level
  matrix-unit law, and the POINT-CLASS BASIS of the live fiber
  (`twelvePointClassBasis`, the wave-13 repr-structure constructor over
  the honest `H⁰` iso — the `corePointClassBasis` twin at the fixed
  twelve-point datum);
* §4 THE SUPPLY AT THE LIVE WEIGHT-0 CHART (the C-2(iii) row, the
  twelve-point's own): the successor fold of the point-class basis IS the
  sum of the 11 off-diagonal point-pair letters' Hodge operators
  (`twelvePoint_successorFold_eq_letterSum`), hence lies in the weapon's
  exact span — UNCONDITIONALLY: the letters are CONSTRUCTED (the
  FoldWord geometry), compatibility is FREE at the `⊤` fiber.  The
  finite-point world's `finite_world_supply` is the twin; the twelve-point
  world never had this row.  Then the S-2 SPANNING FACE: all 144 letters
  realize all chart matrix units, so `SupplySpan = ⊤` — the FULL
  endomorphism algebra of the live fiber is supplied
  (`twelvePoint_supplySpan_eq_top`, W2-D's
  `canonical_supplySpan_eq_top_of_matrixUnitLetters` made UNCONDITIONAL
  at this world).  The dead weights: the fold is zero, in the span for
  free;
* §5 THE C-2 CHART CONFIGURATION at the live weight: the chart-level Hodge
  statement (every weight-0 class is a genuine point-cycle combination —
  the mass-map decomposition) and the full `LiveCapacityChart` at
  twelvePointWorld weight 0 through the wave-12 collapse
  (`liveCapacityChart_iff`) — the world's orbit law was landed by the
  Krylov route (`GSTTwelvePointLawLanding`); THIS module lands the
  C-2-route configuration at the same chart;
* §6 THE CANONICAL RECORD (the seam, named as the seam it is): the
  per-world slice of W2-D's global gate; the weight-0 artery and the
  vanishing engine at the record; the `hA`-alone row (the purest seam in
  the corpus — G0-A at the world, the record's analytification IS the
  discrete one); the datum-equality transport; the canonical graph
  letters' compatibility under `hA`.

DESIGNATED CI REPAIR POINTS (naming/unfolding only, no proof content):
* P1 — the auto-`rfl` tails after `rw [twelvePointClassBasis_apply]`
  (a `Subtype.val` of an anonymous constructor reduces by structure eta;
  if `rw`'s discharger leaves the goal, append an explicit `rfl`; if it
  already closed it, DELETE the trailing `rfl`).
* P2 — the `(2 * 0)`-vs-`0` analytification-clan mix in the fiber-level
  `show`s: state ground haves at the goal's own clan (the FoldWord W1-D
  R4/R5 discipline); every `exact` crosses clans at DEFAULT transparency.
* P3 — the `zeroCycleClass_point` seam (its LHS spells the HodgeData
  `def twelvePointPt`, this module spells the FoldWord qualified name):
  every rewrite consumes it through the hoisted `hpt` have (exact-level
  defeq elaboration, syntactic match afterwards), never directly.
* P4 — `if_pos`/`if_neg` on `Fin 12` equalities ride the decidable
  instance of `chartMatrixUnit_apply`'s statement (`Fin.instDecidableEq`);
  if `by_cases`'s instance differs, `classical` first (the HodgeData:239
  idiom).
* P5 — `canonical_liaisonAt_of_datum` is the W6-G P5 fallback shape (the
  `intro`/`exact` form, one defeq check through `canonicalGenuineFamilyOf`
  projections at default transparency).
* P6 — the `trivial` closers after the `⊤`-fiber rewrites (mem_top's
  element is implicit at the pin, Submodule/Lattice.lean:143); the repair
  is `exact Submodule.mem_top`.
* P7 — `equivFun_symm_apply` closes `first | rfl | simp [...]` (the
  corpus two-shot).
* P8 — `Subsingleton.elim _ _` in the dead-weight rows needs the local
  instance in scope (`haveI := ...`); the `@`-spelling is the fallback.

Zero placeholder tokens, zero kernel-bridging tactics, zero new axioms, no
decision-procedure bridges.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTPersistentHilbertReturn
open GSTCanonicalGenuineFamily
open GSTCanonicalGraphLetterSupply
open GSTQuadricSupplyDischarge
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTStratificationGate
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData

namespace GSTGL1TwelvePoint

/-! ## §1 The datum-level liaison — GL-1 at a datum, every spine at once -/

/-- **GL-1 AT A DATUM.**  At the datum `D` and weight `p`: for EVERY
geometric cycle-class spine `G` of `D`, every actual scheme endomorphism
`f`, and every rational class `alpha` of the `(p,p)` fiber, the spine's
supplied pushforward operator (G0-D) sends `alpha` back into the fiber
(G0-B).  The premises never mention a spine — the §1 engines derive the
law from the fiber's SHAPE alone — and the conclusion binds every spine at
once, so the row is exactly W2-D's sector law at the datum, whichever
spine a consumer installs.  (Body-twin of the multi-world module's
`GraphLetterHodgeLiaisonAt`; this module never imports that one.) -/
def GraphLetterHodgeLiaisonAt (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  ∀ (G : GeometricCycleClassSpine V D) (f : ComplexSchemeEndomorphism V),
    ∀ alpha : RationalSingularCohomology D.analytification (2 * p),
      alpha ∈ rationalHodgeSubspace (D.hodgeBigrading p) →
      (G.pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
        rationalHodgeSubspace (D.hodgeBigrading p)

/-- **THE PURITY ENGINE.**  A `⊤` fiber is preserved by every operator;
the datum-level liaison at `(D, p)` follows from the fiber alone. -/
theorem gl1_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤) :
    GraphLetterHodgeLiaisonAt V D p := by
  intro G f alpha _
  rw [htop]
  exact Submodule.mem_top

/-- **THE DEAD-FIBER ENGINE.**  A `⊥` fiber is preserved by every
operator: a member is zero, its image is zero, zero is a member. -/
theorem gl1_of_fiber_bot {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hbot : rationalHodgeSubspace (D.hodgeBigrading p) = ⊥) :
    GraphLetterHodgeLiaisonAt V D p := by
  intro G f alpha halpha
  rw [hbot] at halpha
  have h0 : alpha = 0 := (Submodule.mem_bot ℚ).mp halpha
  rw [h0, map_zero, hbot]
  exact Submodule.zero_mem _

/-- A subsingleton fiber is the zero fiber (`⊥`) for EVERY bigrading. -/
theorem fiber_eq_bot_of_fiber_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    rationalHodgeSubspace (D.hodgeBigrading p) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have h : (⟨v, hv⟩ : ClassicalHodgeFiber V D p) =
      (⟨0, Submodule.zero_mem _⟩ : ClassicalHodgeFiber V D p) :=
    Subsingleton.elim _ _
  exact congrArg Subtype.val h

/-- **THE VANISHING ENGINE.**  A subsingleton fiber is `⊥`, and the
dead-fiber engine fires: GL-1 at `(D, p)` from the vanishing alone. -/
theorem gl1_of_fiber_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    GraphLetterHodgeLiaisonAt V D p :=
  gl1_of_fiber_bot (fiber_eq_bot_of_fiber_subsingleton hsub)

/-- A subsingleton degree-`2p` cohomology forces a subsingleton fiber:
the fiber is a submodule of it. -/
theorem fiber_subsingleton_of_cohomology_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (RationalSingularCohomology D.analytification (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V D p) :=
  ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hsub a.1 b.1)⟩

/-- The vanishing engine in cohomology form. -/
theorem gl1_of_cohomology_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (RationalSingularCohomology D.analytification (2 * p))) :
    GraphLetterHodgeLiaisonAt V D p :=
  gl1_of_fiber_subsingleton (fiber_subsingleton_of_cohomology_subsingleton hsub)

/-- **THE WEIGHT-ZERO ARTERY AT EVERY DATUM — GL-1 AT WEIGHT 0, NO
PREMISE.**  For ANY datum the rational Hodge fiber at degree `2·0` is the
whole `H⁰` (`rationalHodgeSubspace_eq_top_of_degree_zero`: the `spans`
field over the singleton index type `Fin (2·0+1)`), and a `⊤` fiber is
preserved by every operator.  The audit-certified row (AUDIT-W4I §2.4),
at the datum. -/
theorem gl1_weight_zero (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) : GraphLetterHodgeLiaisonAt V D 0 :=
  gl1_of_fiber_top (GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero D)

/-! ## §2 GL-1 at the twelve-point datum — every weight, no premise -/

/-- The weight-0 rational Hodge fiber of the twelve-point datum is the
whole `H⁰` — the generic degree-zero law at the world's own datum. -/
theorem twelvePoint_fiber_eq_top :
    rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0) = ⊤ :=
  GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero twelvePointHodgeData

/-- **GL-1 AT THE TWELVE-POINT DATUM — EVERY WEIGHT, NO PREMISE.**
Weight `0` is the artery (the live rank-12 fiber is `⊤`); every positive
weight rides the kernel-certified vanishing (`deadFiber_subsingleton`:
`H^{2p} = 0` for the discrete analytification) through the vanishing
engine.  Nothing about the record, nothing about a spine, nothing
identified. -/
theorem twelvePoint_gl1 (p : ℕ) :
    GraphLetterHodgeLiaisonAt twelvePointWorld twelvePointHodgeData p := by
  rcases p with _ | q
  · exact gl1_weight_zero twelvePointWorld twelvePointHodgeData
  · exact gl1_of_fiber_subsingleton (deadFiber_subsingleton (q + 1) (by omega))

/-- **EVERY GRAPH LETTER AT THE TWELVE-POINT DATUM IS HODGE-COMPATIBLE**
— every weight, every spine of the datum, every endomorphism.  The
letter's operator IS the spine pushforward (`rfl`, the `graphRealized`
literal), so the liaison manufactures the certificate. -/
theorem twelvePoint_graphLetter_hodgeCompatible (p : ℕ)
    (G : GeometricCycleClassSpine twelvePointWorld twelvePointHodgeData)
    (f : ComplexSchemeEndomorphism twelvePointWorld) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact twelvePoint_gl1 p G f alpha.1 alpha.2

/-- **AT THE LIVE WEIGHT EVERY REALIZED LETTER IS HODGE-COMPATIBLE —
GRAPH OR NOT.**  At weight `0` the twelve-point fiber is `⊤`, so the
compatibility gate evaporates for EVERY realized closed correspondence;
what survives at this world's live weight is purely the
operator-realization content (GL-2), and §4 supplies it. -/
theorem twelvePoint_letter_hodgeCompatible_weight_zero
    (R : RealizedFiniteClosedCorrespondence twelvePointWorld twelvePointHodgeData 0) :
    R.HodgeCompatible := by
  intro alpha
  rw [twelvePoint_fiber_eq_top]
  trivial

/-- The twelve-point world's positive-weight fibers are subsingletons
(the receipt form of `deadFiber_subsingleton`). -/
theorem twelvePoint_fiber_pos_subsingleton (q : ℕ) :
    Subsingleton (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData (q + 1)) :=
  deadFiber_subsingleton (q + 1) (by omega)

/-! ## §3 The world's own letters — compatibility, operator receipts, the point-class basis -/

/-- **HODGE COMPATIBILITY IS FREE FOR THE TWELVE-POINT'S OWN LETTERS.**
Every point-pair letter (diagonal or not) is Hodge-compatible: the
weight-`0` rational Hodge fiber is `⊤` by the generic degree-zero law.
The 144 matrix-unit letters of the twelve-point world carry their
certificates — the finite-point world's `pointPairLetter_hodgeCompatible`
twin at the fixed genuine datum. -/
theorem pointPairLetter_hodgeCompatible (r c : Fin 12) :
    (GSTTwelvePointFoldWord.pointPairLetter r c).HodgeCompatible := by
  intro alpha
  rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero twelvePointHodgeData]
  trivial

/-- The letter's Hodge operator value: the cohomological matrix unit read
through the fiber (definitional — the `hodgeOperator` anon-constructor
over the letter's `cohomologyOperator` field, which IS `matrixUnitOp`). -/
theorem pointPairLetter_hodgeOperator_val (r c : Fin 12)
    (x : ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0) :
    ((GSTTwelvePointFoldWord.pointPairLetter r c).hodgeOperator
        (pointPairLetter_hodgeCompatible r c) x).1 =
      GSTTwelvePointFoldWord.matrixUnitOp r c x.1 :=
  rfl

/-- **THE CLASS-LEVEL MATRIX-UNIT LAW.**  The letter operator sends the
`j`-th point class to the `r`-th point class when `c = j`.  Derived from
the FoldWord iso-level law (`matrixUnitOp_pointClass`) pulled back through
the honest `H⁰` iso and the point-class equation. -/
theorem matrixUnitOp_ptClass_eq (r c j : Fin 12) (h : c = j) :
    GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j))) =
      zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt r)) := by
  have h1 : twelvePointCohomologyIso
      (GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))) =
      if c = j then Pi.single r (1 : ℚ) else 0 :=
    GSTTwelvePointFoldWord.matrixUnitOp_pointClass r c j
  have h2 : twelvePointCohomologyIso.symm (Pi.single r (1 : ℚ)) =
      zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt r)) := by
    -- P3 (the def/abbrev twelve-point seam): the `rw [← zeroCycleClass_point r]`
    -- lands the point-class term at the HodgeData `def` spelling; the closing
    -- `exact` crosses the seam at DEFAULT transparency (both spellings are
    -- the same anonymous structure).
    rw [← zeroCycleClass_point r]
    exact LinearEquiv.symm_apply_apply _ _
  calc GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))
      = twelvePointCohomologyIso.symm
          (twelvePointCohomologyIso
            (GSTTwelvePointFoldWord.matrixUnitOp r c
              (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
                (GSTTwelvePointFoldWord.twelvePointPt j))))) :=
          (LinearEquiv.symm_apply_apply _ _).symm
    _ = twelvePointCohomologyIso.symm
          (if c = j then Pi.single r (1 : ℚ) else 0) := by rw [h1]
    _ = zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt r)) := by
          rw [if_pos h, h2]

/-- The zero twin: off the column the letter operator kills the point
class. -/
theorem matrixUnitOp_ptClass_eq_zero (r c j : Fin 12) (h : c ≠ j) :
    GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j))) = 0 := by
  have h1 : twelvePointCohomologyIso
      (GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))) =
      if c = j then Pi.single r (1 : ℚ) else 0 :=
    GSTTwelvePointFoldWord.matrixUnitOp_pointClass r c j
  calc GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))
      = twelvePointCohomologyIso.symm
          (twelvePointCohomologyIso
            (GSTTwelvePointFoldWord.matrixUnitOp r c
              (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
                (GSTTwelvePointFoldWord.twelvePointPt j))))) :=
          (LinearEquiv.symm_apply_apply _ _).symm
    _ = twelvePointCohomologyIso.symm
          (if c = j then Pi.single r (1 : ℚ) else 0) := by rw [h1]
    _ = 0 := by
          rw [if_neg h]
          exact LinearEquiv.map_zero twelvePointCohomologyIso.symm

/-- The `i`-th point class as a member of the live weight-0 fiber
(membership by the generic degree-zero top law — the Hodge hypothesis is
vacuous at weight zero, for ANY datum). -/
noncomputable def twelvePointClass (i : Fin 12) :
    ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 :=
  ⟨zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
      (GSTTwelvePointFoldWord.twelvePointPt i)), by
    show zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt i)) ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0)
    rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
      twelvePointHodgeData]
    trivial⟩

/-- The `i`-th point class reads as the `i`-th indicator vector under the
honest `H⁰` iso. -/
theorem twelvePointClass_iso (i : Fin 12) :
    twelvePointCohomologyIso (twelvePointClass i).1 = Pi.single i (1 : ℚ) :=
  zeroCycleClass_point i

/-- The generic weight-zero fiber of the twelve-point datum is the
function space: the honest `H⁰` iso with membership by the generic
degree-zero top law (the `coreFiberEquiv` twin at the fixed datum). -/
noncomputable def twelvePointFiberEquiv :
    (Fin 12 → ℚ) ≃ₗ[ℚ]
      ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 where
  toFun g := ⟨twelvePointCohomologyIso.symm g, by
    show twelvePointCohomologyIso.symm g ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0)
    rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
      twelvePointHodgeData]
    trivial⟩
  map_add' := by
    intro g k
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm.map_add g k
  map_smul' := by
    intro q g
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm.map_smul q g
  invFun x := twelvePointCohomologyIso x.1
  left_inv g := twelvePointCohomologyIso.apply_symm_apply g
  right_inv x := by
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm_apply_apply x.1

/-- Application bridge of the finite-support structure map (the corpus
two-shot). -/
private theorem equivFun_symm_apply (g : Fin 12 → ℚ) (i : Fin 12) :
    (Finsupp.equivFunOnFinite.symm g) i = g i := by
  first
  | rfl
  | simp [Finsupp.equivFunOnFinite]

/-- The coordinate linear map of the live fiber: the composite of the
fiber read with the Finsupp structure of the finite coordinate space
(`Finsupp.equivFunOnFinite`, the corpus-attested bridge). -/
noncomputable def twelvePointBasisRepr :
    ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 →ₗ[ℚ]
      (Fin 12 →₀ ℚ) where
  toFun x := Finsupp.equivFunOnFinite.symm (twelvePointFiberEquiv.symm x)
  map_add' := by
    intro x y
    ext i
    have hlin : twelvePointFiberEquiv.symm (x + y) =
        twelvePointFiberEquiv.symm x + twelvePointFiberEquiv.symm y :=
      twelvePointFiberEquiv.symm.map_add x y
    rw [hlin, equivFun_symm_apply, Pi.add_apply, Finsupp.add_apply,
      equivFun_symm_apply, equivFun_symm_apply]
  map_smul' := by
    intro q x
    ext i
    have hlin : twelvePointFiberEquiv.symm (q • x) =
        q • twelvePointFiberEquiv.symm x :=
      twelvePointFiberEquiv.symm.map_smul q x
    rw [hlin, equivFun_symm_apply, Pi.smul_apply, Finsupp.smul_apply,
      equivFun_symm_apply, RingHom.id_apply]

theorem twelvePointBasisRepr_injective :
    Function.Injective (twelvePointBasisRepr) := by
  intro x y hxy
  have h : ∀ i : Fin 12,
      (twelvePointBasisRepr x) i = (twelvePointBasisRepr y) i := by
    intro i
    rw [hxy]
  have hfe : twelvePointFiberEquiv.symm x = twelvePointFiberEquiv.symm y :=
    funext h
  calc x = twelvePointFiberEquiv (twelvePointFiberEquiv.symm x) :=
        (twelvePointFiberEquiv.apply_symm_apply x).symm
    _ = twelvePointFiberEquiv (twelvePointFiberEquiv.symm y) := by rw [hfe]
    _ = y := twelvePointFiberEquiv.apply_symm_apply y

theorem twelvePointBasisRepr_surjective :
    Function.Surjective (twelvePointBasisRepr) := by
  intro g
  refine ⟨twelvePointFiberEquiv (g : Fin 12 → ℚ), ?_⟩
  ext i
  have hsymm : twelvePointFiberEquiv.symm
      (twelvePointFiberEquiv (g : Fin 12 → ℚ)) = (g : Fin 12 → ℚ) :=
    twelvePointFiberEquiv.symm_apply_apply (g : Fin 12 → ℚ)
  show (Finsupp.equivFunOnFinite.symm
      (twelvePointFiberEquiv.symm
        (twelvePointFiberEquiv (g : Fin 12 → ℚ)))) i = g i
  rw [equivFun_symm_apply, hsymm]

/-- **THE POINT-CLASS BASIS OF THE LIVE FIBER** — the anonymous
repr-structure constructor (the wave-13 discipline: this vintage's
`Module.Basis` takes the single `M ≃ₗ[ℚ] (ι →₀ ℚ)` field, so the bijective
coordinate map IS the basis).  The `corePointClassBasis` twin at the
fixed twelve-point datum. -/
noncomputable def twelvePointClassBasis :
    Module.Basis (Fin 12) ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0) :=
  ⟨LinearEquiv.ofBijective (twelvePointBasisRepr)
    ⟨twelvePointBasisRepr_injective, twelvePointBasisRepr_surjective⟩⟩

/-- **THE `j`-TH BASIS VECTOR IS THE `j`-TH POINT CLASS.**  The basis read
of the point class is the `j`-th Kronecker Finsupp, the basis vector's
read is the same Kronecker, and the repr is injective. -/
theorem twelvePointClassBasis_apply (j : Fin 12) :
    twelvePointClassBasis j = twelvePointClass j := by
  have h1 : twelvePointClassBasis.repr (twelvePointClass j) =
      Finsupp.single j (1 : ℚ) := by
    have hE : twelvePointFiberEquiv.symm (twelvePointClass j) =
        Pi.single j (1 : ℚ) :=
      twelvePointClass_iso j
    show Finsupp.equivFunOnFinite.symm
        (twelvePointFiberEquiv.symm (twelvePointClass j)) = _
    rw [hE]
    ext k
    rw [equivFun_symm_apply, Pi.single_apply, Finsupp.single_apply]
    by_cases hk : k = j
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hbs : twelvePointClassBasis.repr.symm
      (Finsupp.single j (1 : ℚ)) = twelvePointClassBasis j := by
    first
    | rfl
    | exact Module.Basis.repr_symm_apply twelvePointClassBasis j
  have hps : twelvePointClassBasis.repr.symm
      (Finsupp.single j (1 : ℚ)) = twelvePointClass j := by
    rw [← h1]
    exact twelvePointClassBasis.repr.symm_apply_apply (twelvePointClass j)
  exact hbs.symm.trans hps

/-- **THE BASIS-READ EQUATION.**  The `j`-th basis vector reads as the
`j`-th indicator vector under the honest `H⁰` iso. -/
theorem twelvePointClassBasis_iso (j : Fin 12) :
    twelvePointCohomologyIso (twelvePointClassBasis j).1 = Pi.single j (1 : ℚ) := by
  rw [twelvePointClassBasis_apply]
  exact twelvePointClass_iso j

/-- **THE LETTER OPERATOR IS THE CHART MATRIX UNIT.**  The point-pair
letter `E_{r,c}` of the twelve-point world IS the chart matrix unit of
the point-class basis: both read coordinate `c` and write the `r`-th
point class (the `basis`-ext plus the class-level matrix-unit law). -/
theorem pointPairLetter_hodgeOperator_eq (r c : Fin 12) :
    (GSTTwelvePointFoldWord.pointPairLetter r c).hodgeOperator
        (pointPairLetter_hodgeCompatible r c) =
      chartMatrixUnit twelvePointClassBasis r c := by
  apply Module.Basis.ext twelvePointClassBasis
  intro i
  apply Subtype.ext
  show GSTTwelvePointFoldWord.matrixUnitOp r c (twelvePointClassBasis i).1 =
      (chartMatrixUnit twelvePointClassBasis r c (twelvePointClassBasis i)).1
  rw [chartMatrixUnit_apply twelvePointClassBasis r c i]
  rw [twelvePointClassBasis_apply]
  -- P1: the two fiber-value bridges are TERM-MODE rfl haves (the `Subtype.val`
  -- of the anonymous point-class constructor reduces by structure eta), so no
  -- `rw` discharger gamble ever runs on a projection-of-a-def.
  have hci : (twelvePointClass i).1 =
      zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt i)) := rfl
  have hcr : zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
      (GSTTwelvePointFoldWord.twelvePointPt r)) = (twelvePointClass r).1 := rfl
  have hz : ((0 : ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0)).1 =
      (0 : RationalSingularCohomology twelvePointHodgeData.analytification 0) := rfl
  by_cases hic : i = c
  · rw [if_pos hic, hci, matrixUnitOp_ptClass_eq r c i hic.symm]
    exact hcr
  · rw [if_neg hic, hci, matrixUnitOp_ptClass_eq_zero r c i (fun h => hic h.symm),
      hz]

/-! ## §4 The supply at the live weight-0 chart — the C-2(iii) row at the twelve-point world -/

/-- **(iii) THE SUCCESSOR-FOLD OPERATOR SUPPLY AT THE LIVE CHART, AS A
LETTER SUM.**  The nilpotent successor fold of the point-class basis is
the finite sum of the 11 genuine off-diagonal point-pair letters' Hodge
operators — the twelve-point twin of the finite-point world's
`coreSuccessorFold_eq_letterSum` (the corpus's first supply-membership
theorem at rank ≥ 2), now at the world whose 144 letters are ALL
constructed and ALL compatible (the `⊤` fiber).  The proof injects
through the fiber read: both sides send the `j`-th point class to the
`(j+1)`-st (or zero at the cliff edge). -/
theorem twelvePoint_successorFold_eq_letterSum :
    successorFold 11 twelvePointClassBasis twelvePointClassBasis.coord =
      ∑ i : Fin 11,
        (GSTTwelvePointFoldWord.pointPairLetter ⟨i.val + 1, by omega⟩
          ⟨i.val, by omega⟩).hodgeOperator
          (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩) := by
  refine Module.Basis.ext twelvePointClassBasis (fun j => ?_)
  have hdual : ∀ i k : Fin 12, twelvePointClassBasis.coord i
      (twelvePointClassBasis k) = if i = k then 1 else 0 := by
    intro i k
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  have hfold := successorFold_generator 11 twelvePointClassBasis
    twelvePointClassBasis.coord hdual j
  rw [hfold, LinearMap.sum_apply]
  have hbj : (twelvePointClassBasis j).1 =
      zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt j)) := by
    -- P1: the term-mode congruence bridge (no `rw` discharger gamble: the
    -- val-of-anon reduction closes at DEFAULT transparency inside `exact`).
    exact congrArg Subtype.val (twelvePointClassBasis_apply j)
  have hpt : ∀ k : Fin 12, twelvePointCohomologyIso
      (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt k))) = Pi.single k (1 : ℚ) :=
    fun k => zeroCycleClass_point k
  have hval : ∀ i : Fin 11,
      ((GSTTwelvePointFoldWord.pointPairLetter ⟨i.val + 1, by omega⟩
          ⟨i.val, by omega⟩).hodgeOperator
        (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
          ⟨i.val, by omega⟩)
        (twelvePointClassBasis j)).1 =
      if i.val = j.val then
        zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt ⟨i.val + 1, by omega⟩))
      else 0 := by
    intro i
    rw [pointPairLetter_hodgeOperator_val, hbj]
    by_cases hiv : i.val = j.val
    · rw [if_pos hiv]
      have hfi : (⟨i.val, by omega⟩ : Fin 12) = j := by
        apply Fin.ext
        omega
      rw [matrixUnitOp_ptClass_eq _ _ _ hfi]
    · rw [if_neg hiv]
      have hfi : (⟨i.val, by omega⟩ : Fin 12) ≠ j := by
        intro hcon
        apply hiv
        have hvalconv := congrArg Fin.val hcon
        simpa using hvalconv
      rw [matrixUnitOp_ptClass_eq_zero _ _ _ hfi]
      -- P2: the trailing zero clans (the lemma's projection-spelled `0` vs the
      -- ite's constant-spelled `0`) are defeq but not syntactic — the explicit
      -- `rfl` crosses at default transparency (the corpus twin's own tail).
      rfl
  by_cases hj : j.val + 1 < 12
  · rw [dif_pos hj]
    apply twelvePointFiberEquiv.symm.injective
    have hLread : twelvePointFiberEquiv.symm
        (twelvePointClassBasis ⟨j.val + 1, hj⟩) =
        Pi.single ⟨j.val + 1, hj⟩ (1 : ℚ) := by
      show twelvePointCohomologyIso
          (twelvePointClassBasis ⟨j.val + 1, hj⟩).1 = _
      exact twelvePointClassBasis_iso ⟨j.val + 1, hj⟩
    have hRread : twelvePointFiberEquiv.symm
        (∑ i : Fin 11,
          (GSTTwelvePointFoldWord.pointPairLetter ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩).hodgeOperator
          (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩)
          (twelvePointClassBasis j)) =
        Pi.single ⟨j.val + 1, hj⟩ (1 : ℚ) := by
      rw [map_sum]
      show ∑ i : Fin 11, twelvePointCohomologyIso
          ((GSTTwelvePointFoldWord.pointPairLetter ⟨i.val + 1, by omega⟩
              ⟨i.val, by omega⟩).hodgeOperator
            (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
              ⟨i.val, by omega⟩)
            (twelvePointClassBasis j)).1 = _
      rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin 11)]
      · have hterm := hval ⟨j.val, by omega⟩
        rw [if_pos rfl] at hterm
        rw [hterm, hpt ⟨j.val + 1, by omega⟩]
      · intro i _ hne
        have hne' : i.val ≠ j.val := by
          intro hcon
          apply hne
          apply Fin.ext
          omega
        have hz := hval i
        rw [if_neg hne'] at hz
        rw [hz]
        exact twelvePointCohomologyIso.map_zero
      · intro hcon
        exact absurd (Finset.mem_univ _) hcon
    rw [hLread, hRread]
  · rw [dif_neg hj]
    apply twelvePointFiberEquiv.symm.injective
    rw [twelvePointFiberEquiv.symm.map_zero, map_sum]
    rw [Finset.sum_eq_zero]
    intro i _
    have hiv : i.val ≠ j.val := by omega
    have hz := hval i
    rw [if_neg hiv] at hz
    show twelvePointCohomologyIso
        ((GSTTwelvePointFoldWord.pointPairLetter ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩).hodgeOperator
          (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩)
          (twelvePointClassBasis j)).1 = _
    rw [hz]
    exact twelvePointCohomologyIso.map_zero

/-- **THE SUPPLY-MEMBERSHIP ROW (the weapon's exact span).**  The
successor fold of the point-class basis lies in the span of the
Hodge-compatible realized letters' operators — the finite sum of the 11
genuine off-diagonal letters.  The C-2(iii) conjunct at the twelve-point
world's LIVE weight-0 chart, UNCONDITIONAL: letters constructed
(`pointPairLetter`), compatibility free (the `⊤` fiber), operators pinned
(`twelvePoint_successorFold_eq_letterSum`).  This row never existed at
this world before this module. -/
theorem twelvePoint_fold_mem_span :
    successorFold 11 twelvePointClassBasis twelvePointClassBasis.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence twelvePointWorld
            twelvePointHodgeData 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  rw [twelvePoint_successorFold_eq_letterSum]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    (Set.mem_range_self (⟨GSTTwelvePointFoldWord.pointPairLetter
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩,
      pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
        ⟨i.val, by omega⟩⟩ :
      {r : RealizedFiniteClosedCorrespondence twelvePointWorld
          twelvePointHodgeData 0 // r.HodgeCompatible}))

/-- **THE SUPPLY-MEMBERSHIP ROW, `SupplySpan` SPELLING** — definitionally
the same span (`residual_supplySpan_iff`, GSTQuadricSupplyDischarge.lean:51). -/
theorem twelvePoint_fold_supply :
    successorFold 11 twelvePointClassBasis twelvePointClassBasis.coord ∈
      SupplySpan twelvePointWorld twelvePointHodgeData 0 :=
  twelvePoint_fold_mem_span

/-- Every chart matrix unit of the point-class basis is in the supply
span: it is the Hodge operator of the point-pair letter
`pointPairLetter r c` (all 144 of them, all compatible). -/
theorem twelvePoint_chartMatrixUnit_mem_supplySpan (r c : Fin 12) :
    chartMatrixUnit twelvePointClassBasis r c ∈
      SupplySpan twelvePointWorld twelvePointHodgeData 0 :=
  SupplySpan_of_letter twelvePointWorld twelvePointHodgeData 0
    ⟨GSTTwelvePointFoldWord.pointPairLetter r c, pointPairLetter_hodgeCompatible r c,
      pointPairLetter_hodgeOperator_eq r c⟩

/-- **THE S-2 SPANNING FACE AT THE TWELVE-POINT WORLD — UNCONDITIONAL.**
The supply span at the live weight-0 chart is the FULL endomorphism
algebra: every endomorphism decomposes into chart matrix units
(`end_eq_sum_chartMatrixUnits`), and every chart matrix unit is a
constructed letter's Hodge operator (`pointPairLetter_hodgeOperator_eq`).
W2-D's `canonical_supplySpan_eq_top_of_matrixUnitLetters` needed the
matrix-unit letter supply as a NAMED GATE at arbitrary worlds; at the
twelve-point world the gate is DISCHARGED by the 144 point-pair letters.
Every operator on the live fiber — the owner's fold word's fiber operator
included — is therefore supplied. -/
theorem twelvePoint_supplySpan_eq_top :
    SupplySpan twelvePointWorld twelvePointHodgeData 0 = ⊤ := by
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits twelvePointClassBasis T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  exact twelvePoint_chartMatrixUnit_mem_supplySpan j k

/-- **EVERY OPERATOR ON THE LIVE FIBER IS SUPPLIED** — the per-operator
form of the spanning face. -/
theorem twelvePoint_every_operator_mem_supplySpan
    (T : Module.End ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0)) :
    T ∈ SupplySpan twelvePointWorld twelvePointHodgeData 0 := by
  rw [twelvePoint_supplySpan_eq_top]
  exact Submodule.mem_top

/-- **THE FOLD IS ZERO AT THE DEAD WEIGHTS.**  At every positive weight
the twelve-point fiber is a subsingleton, so the successor fold of ANY
chart basis is the zero operator (both values live in a subsingleton
fiber). -/
theorem twelvePoint_fold_eq_zero_pos (q k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData (q + 1))) :
    successorFold k b b.coord = 0 := by
  haveI hsub := twelvePoint_fiber_pos_subsingleton q
  apply LinearMap.ext
  intro x
  exact @Subsingleton.elim _ hsub _ _

/-- **THE FOLD SUPPLY AT THE DEAD WEIGHTS — NO LETTERS.**  The zero
operator is in every span. -/
theorem twelvePoint_fold_mem_span_pos (q k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData (q + 1))) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence twelvePointWorld
            twelvePointHodgeData (q + 1) // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  rw [twelvePoint_fold_eq_zero_pos q k b]
  exact Submodule.zero_mem _

/-! ## §5 The C-2 chart configuration at the live weight-0 chart -/

/-- **THE CHART-LEVEL HODGE STATEMENT AT THE TWELVE-POINT WORLD.**  Every
rational Hodge class of the weight-`0` chart is the class of a genuine
codimension-`0` cycle: the mass-map decomposition — every `H⁰` vector is
its own coordinate combination of the 12 genuine point classes (the
`coreChartHodge` twin at the fixed datum). -/
theorem twelvePoint_chartHodge :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData 0 := by
  intro x hx
  refine LinearMap.mem_range.mpr ⟨∑ i : Fin 12, twelvePointCohomologyIso x i •
      codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt i), ?_⟩
  show twelvePointHodgeData.cycleClass 0 (∑ i : Fin 12,
      twelvePointCohomologyIso x i •
      codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt i)) = x
  rw [twelvePointHodgeData_cycleClass_zero, map_sum]
  apply twelvePointCohomologyIso.injective
  rw [map_sum]
  have hpt : ∀ i : Fin 12, twelvePointCohomologyIso
      (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt i))) = Pi.single i (1 : ℚ) :=
    fun i => zeroCycleClass_point i
  have hfin : ∑ i : Fin 12,
      ((twelvePointCohomologyIso x) i) • Pi.single i (1 : ℚ) =
      twelvePointCohomologyIso x := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  calc ∑ i : Fin 12, twelvePointCohomologyIso
          (zeroCycleClass (twelvePointCohomologyIso x i •
            codimensionPointCycle twelvePointWorld.X 0
              (GSTTwelvePointFoldWord.twelvePointPt i)))
      = ∑ i : Fin 12, twelvePointCohomologyIso x i •
          twelvePointCohomologyIso
            (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
              (GSTTwelvePointFoldWord.twelvePointPt i))) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
    _ = ∑ i : Fin 12, twelvePointCohomologyIso x i •
          Pi.single i (1 : ℚ) :=
          Finset.sum_congr rfl fun i _ => by rw [hpt i]
    _ = twelvePointCohomologyIso x := hfin

/-- **THE LIVE CAPACITY CHART AT THE TWELVE-POINT WORLD'S LIVE WEIGHT.**
The full cardinal capacity configuration of the C-2 gate at the live
rank-12 weight-0 chart, through the wave-12 collapse: the point-class
basis carries the strict successor-fold operator supply (§4, constructed
letters, no gate) and the chart-level Hodge statement holds (§5, the
mass-map decomposition).  The world's orbit law was landed by the Krylov
route (`GSTTwelvePointLawLanding`); this is the C-2-route configuration
at the same chart — the `coreLiveCapacityChart` twin. -/
theorem twelvePoint_liveCapacityChart :
    LiveCapacityChart twelvePointWorld twelvePointHodgeData 0 :=
  (liveCapacityChart_iff twelvePointWorld twelvePointHodgeData 0).mpr
    ⟨11, twelvePointClassBasis, twelvePoint_fold_mem_span, twelvePoint_chartHodge⟩

/-! ## §6 The canonical record — the seam, named as the seam it is -/

/-- **W2-D's GATE, SLICED TO THE TWELVE-POINT WORLD.**  The canonical
graph-letter Hodge liaison at `inp`, at this one world and weight: for
every actual scheme endomorphism, the record's spine pushforward
preserves the record's rational Hodge sector.  W2-D's global gate
`CanonicalGraphLetterHodgeLiaison inp` is exactly this predicate at every
world and weight, so a per-world derivation is a per-world instance of
the gate — nothing weaker. -/
def CanonicalGraphLetterLiaisonAt (inp : ClassicalG0Inputs) (p : Nat) : Prop :=
  ∀ (f : ComplexSchemeEndomorphism twelvePointWorld),
    ∀ alpha : RationalSingularCohomology
        (inp.analytification twelvePointWorld) (2 * p),
      alpha ∈ rationalHodgeSubspace (inp.hodgeBigrading twelvePointWorld p) →
      ((inp.spine twelvePointWorld).pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
        rationalHodgeSubspace (inp.hodgeBigrading twelvePointWorld p)

/-- **THE SLICING RECEIPT.**  The global gate at `inp` instantiates to this
world's slice — definitional. -/
theorem canonical_liaison_of_global (inp : ClassicalG0Inputs) (p : Nat)
    (h : CanonicalGraphLetterHodgeLiaison inp) :
    CanonicalGraphLetterLiaisonAt inp p :=
  h twelvePointWorld p

/-- **THE RECORD INSTANTIATES ITS OWN DATUM'S LIAISON.**  The canonical
family's datum at this world is assembled from the record's three fields
by `rfl` (`canonicalGenuineFamilyOf`), and the record's spine field is a
spine of that datum — so the datum-level liaison at the record datum is
the record-level law at `inp`, definitionally (the W6-G P5 fallback
shape: one defeq check through the projections at default transparency). -/
theorem canonical_liaisonAt_of_datum (inp : ClassicalG0Inputs) (p : Nat)
    (h : GraphLetterHodgeLiaisonAt twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) p) :
    CanonicalGraphLetterLiaisonAt inp p := by
  intro f alpha halpha
  exact h (inp.spine twelvePointWorld) f alpha halpha

/-- **THE WEIGHT-ZERO ARTERY AT THE RECORD — GL-1 AT WEIGHT 0, NO
PREMISE** (the audit-certified row, at its record spelling for this
world). -/
theorem canonical_liaison_weight_zero (inp : ClassicalG0Inputs) :
    CanonicalGraphLetterLiaisonAt inp 0 :=
  canonical_liaisonAt_of_datum inp 0
    (gl1_weight_zero twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld))

/-- **THE VANISHING ENGINE AT THE RECORD.**  If the degree-`2p` cohomology
of the record's analytification at this world is subsingleton, the
record's fiber at `p` is a subsingleton and the dead-fiber engine fires —
GL-1 at `(inp, p)` from the analytification alone. -/
theorem canonical_liaison_of_cohomology_subsingleton (inp : ClassicalG0Inputs)
    (p : Nat)
    (hsub : Subsingleton (RationalSingularCohomology
      (inp.analytification twelvePointWorld) (2 * p))) :
    CanonicalGraphLetterLiaisonAt inp p :=
  canonical_liaisonAt_of_datum inp p (gl1_of_cohomology_subsingleton hsub)

/-- **GL-1 AT THE TWELVE-POINT WORLD, CANONICAL FORM — THE ANALYTIFICATION
IDENTIFICATION ALONE.**  Under `hA` (the G0-A row at this world — the
record's analytification is the discrete one), GL-1 holds at the canonical
datum at EVERY weight: weight `0` is the artery, every positive weight
rides the kernel-certified vanishing through the record-level vanishing
engine.  No `hbig`, no `hcl`: this row is a pure G0-A receipt. -/
theorem canonical_twelvePoint_gl1 (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (p : Nat) : CanonicalGraphLetterLiaisonAt inp p := by
  rcases p with _ | q
  · exact canonical_liaison_weight_zero inp
  · exact canonical_liaison_of_cohomology_subsingleton inp (q + 1)
      (by
        rw [hA]
        exact twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega))

/-- **THE DATUM-EQUALITY TRANSPORT.**  If the canonical family's datum at
this world IS `twelvePointHodgeData` (an equality of datums — the
composed wave-11 field identification `hA`/`hbig`/`hcl` reaches exactly
this shape through `canonicalGenuineFamilyOf_eq_of_fields`), the
CONSTRUCTED datum's §2 liaison is the record's gate at every weight: the
record's spine field is a spine of the identified datum and the fibers
coincide.  This is the strongest seam — the constructed-datum row
transported whole. -/
theorem canonical_gl1_of_datum_eq (inp : ClassicalG0Inputs) (p : Nat)
    (hD : canonicalGenuineFamilyOf inp twelvePointWorld = twelvePointHodgeData) :
    CanonicalGraphLetterLiaisonAt inp p := by
  refine canonical_liaisonAt_of_datum inp p ?_
  rw [hD]
  exact twelvePoint_gl1 p

/-- **THE CANONICAL GRAPH LETTERS' COMPATIBILITY AT THE TWELVE-POINT
WORLD.**  W2-D's `canonicalGraphLetter_hodgeCompatible_of_liaison`
consumes the record-level law, which §6's `hA` row supplies at every
weight. -/
theorem canonical_twelvePoint_graphLetter_hodgeCompatible
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (p : ℕ) (f : ComplexSchemeEndomorphism twelvePointWorld) :
    (canonicalGraphLetter inp twelvePointWorld f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp twelvePointWorld p f
    (canonical_twelvePoint_gl1 inp hA p f)

/-! ## Receipts (the audit law) -/

#check GraphLetterHodgeLiaisonAt
#check gl1_of_fiber_top
#check gl1_of_fiber_subsingleton
#check gl1_of_cohomology_subsingleton
#check gl1_weight_zero
#check twelvePoint_fiber_eq_top
#check twelvePoint_gl1
#check twelvePoint_graphLetter_hodgeCompatible
#check twelvePoint_letter_hodgeCompatible_weight_zero
#check pointPairLetter_hodgeCompatible
#check pointPairLetter_hodgeOperator_val
#check matrixUnitOp_ptClass_eq
#check matrixUnitOp_ptClass_eq_zero
#check twelvePointClass
#check twelvePointClass_iso
#check twelvePointFiberEquiv
#check twelvePointClassBasis
#check twelvePointClassBasis_apply
#check twelvePointClassBasis_iso
#check pointPairLetter_hodgeOperator_eq
#check twelvePoint_successorFold_eq_letterSum
#check twelvePoint_fold_mem_span
#check twelvePoint_fold_supply
#check twelvePoint_chartMatrixUnit_mem_supplySpan
#check twelvePoint_supplySpan_eq_top
#check twelvePoint_every_operator_mem_supplySpan
#check twelvePoint_fold_eq_zero_pos
#check twelvePoint_fold_mem_span_pos
#check twelvePoint_chartHodge
#check twelvePoint_liveCapacityChart
#check CanonicalGraphLetterLiaisonAt
#check canonical_liaison_of_global
#check canonical_liaisonAt_of_datum
#check canonical_liaison_weight_zero
#check canonical_liaison_of_cohomology_subsingleton
#check canonical_twelvePoint_gl1
#check canonical_gl1_of_datum_eq
#check canonical_twelvePoint_graphLetter_hodgeCompatible

#print axioms gl1_of_fiber_top
#print axioms gl1_of_fiber_bot
#print axioms fiber_eq_bot_of_fiber_subsingleton
#print axioms gl1_of_fiber_subsingleton
#print axioms fiber_subsingleton_of_cohomology_subsingleton
#print axioms gl1_of_cohomology_subsingleton
#print axioms gl1_weight_zero
#print axioms twelvePoint_gl1
#print axioms twelvePoint_graphLetter_hodgeCompatible
#print axioms twelvePoint_letter_hodgeCompatible_weight_zero
#print axioms pointPairLetter_hodgeCompatible
#print axioms pointPairLetter_hodgeOperator_val
#print axioms matrixUnitOp_ptClass_eq
#print axioms matrixUnitOp_ptClass_eq_zero
#print axioms twelvePointClass_iso
#print axioms twelvePointClassBasis_apply
#print axioms twelvePointClassBasis_iso
#print axioms pointPairLetter_hodgeOperator_eq
#print axioms twelvePoint_successorFold_eq_letterSum
#print axioms twelvePoint_fold_mem_span
#print axioms twelvePoint_fold_supply
#print axioms twelvePoint_supplySpan_eq_top
#print axioms twelvePoint_every_operator_mem_supplySpan
#print axioms twelvePoint_fold_eq_zero_pos
#print axioms twelvePoint_fold_mem_span_pos
#print axioms twelvePoint_chartHodge
#print axioms twelvePoint_liveCapacityChart
#print axioms canonical_liaison_of_global
#print axioms canonical_liaisonAt_of_datum
#print axioms canonical_liaison_weight_zero
#print axioms canonical_liaison_of_cohomology_subsingleton
#print axioms canonical_twelvePoint_gl1
#print axioms canonical_gl1_of_datum_eq
#print axioms canonical_twelvePoint_graphLetter_hodgeCompatible
#print axioms twelvePoint_fiber_eq_top
#print axioms twelvePoint_letter_hodgeCompatible_weight_zero
#print axioms twelvePoint_chartMatrixUnit_mem_supplySpan
#print axioms twelvePoint_fiber_pos_subsingleton

end GSTGL1TwelvePoint

end -- noncomputable section
