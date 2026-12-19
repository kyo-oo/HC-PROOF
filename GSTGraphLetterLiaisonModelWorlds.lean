/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W6-G — GL-1 (THE GRAPH-LETTER HODGE LIAISON) AT THE MODEL WORLDS — THE THIRD RE-FIRE

THE TARGET: GL-1 — `CanonicalGraphLetterHodgeLiaison inp` of
`GSTCanonicalGraphLetterSupply.lean` (W2-D §3) — the degree-0-correspondence
Hodge law: the spine's supplied pushforward operators (G0-D) preserve the true
rational Hodge sectors (G0-B).  W2-D froze it as the named
classical-unimplemented gate at ARBITRARY worlds — the zero spine satisfies every
spine field with the zero operator — and located the residue EXACTLY at the
non-algebraic sector (`canonicalGraphLetter_maps_algebraicHodgeSubspace`).

THE STRIKE STATE.  The weight-0 artery is CERTIFIED (AUDIT-W4I §2.4: the
weight-`0` fiber is `⊤` for EVERY datum, so every letter is compatible there for
free).  The positive-weight front is OPEN.  The standing orders on the model
worlds (AUDIT-W1G R2, AUDIT-W2I R6) rule that a canonical-family row at a model
world rides its identification premises — `hA`/`hbig`/`hcl` are M1 instances,
"a transport, not a Hodge-content win", and at the line world `hbig` at `p = 1`
already carries that chart's Hodge statement for the canonical datum.

THIS MODULE strikes the front WHERE THE BIGRADING IS CONSTRUCTED — at the model
DATUMS themselves, with NO identification premise in the main rows — and carries
the canonical record only afterwards, along a DATUM EQUALITY that is named as
exactly the seam it is:

* §1 THE DATUM-LEVEL LIAISON `GraphLetterHodgeLiaisonAt V D p`: for EVERY
  geometric cycle-class spine `G` at the datum `D`, EVERY actual scheme
  endomorphism `f`, and EVERY rational class `alpha` in the `(p,p)` fiber, the
  spine's pushforward sends `alpha` back into the fiber.  Spine-free premises
  (the fiber shape alone), spine-uniform conclusion.  Three engines transport
  it — a `⊤` fiber (`liaisonAt_of_fiber_top`), a `⊥` fiber
  (`liaisonAt_of_fiber_bot`), a fiber inside the cycle-class range
  (`liaisonAt_of_algebraicRange`: the spine's own `algebraic_is_hodge` +
  `pushforward_naturality.naturality`) — plus the weight-0 artery at every datum
  (`liaisonAt_weight_zero`, the certified row) and the vanishing bridge
  (`liaisonAt_of_fiber_subsingleton`, `liaisonAt_of_cohomology_subsingleton`).

* §2 ℙⁿ: the constructed pure-`(p,p)` bigrading has `⊤` fiber at every weight
  (`projectiveHodgeFiber_eq_top`) — GL-1 holds at `projectivePureDatum n` (the
  constructed-bigrading carrier) and at `ambientGenuineDatum n D` (the
  `AmbientLinearSubspaceClassData` carrier) at EVERY weight, under NO gate.

* §3 THE VANISHING WORLDS: `finitePointHodgeData N` and `twelvePointHodgeData`
  have subsingleton fibers at every positive weight (`deadFiber_subsingleton`,
  the kernel-certified vanishings) — GL-1 holds at every weight under NO
  premise; weight 0 is the artery.

* §4 THE LINE WORLD'S WEIGHT-1 CHART: at `lineDatum M ω` weight 0 is `⊤` (the
  artery), weight 1 is the span of the point classes (`lineOneFiber_eq_span`)
  and every point class IS a cycle class (`lineOneClass` is the abbrev of
  `cycleClass 1 (finiteLineSourceOne M i)`) — the fiber lies inside the
  cycle-class range; weights `≥ 2` are the stash (`⊥`).  GL-1 holds at
  `lineDatum M ω` at EVERY weight.

* §5 THE GRAPH LETTERS' COMPATIBILITY AT THE CONSTRUCTED BIGRADING: the letter
  `graphRealized G f`'s operator IS the spine pushforward (`rfl`, the
  `graphRealized` literal), so the liaison manufactures `HodgeCompatible` for
  every graph letter at every model datum (`graphRealized_hodgeCompatible_of_liaisonAt`
  + the per-world rows).  At ℙⁿ the fiber is `⊤`, so EVERY realized letter —
  graph or not — is compatible (`hodgeCompatible_of_fiber_top`).

* §6 THE SUPPLY COROLLARIES AT THE DATUMS: `DatumShiftLetterSupply` (GL-2 at a
  datum) ⇒ the fold lies in `SupplySpan` (the span triangle — the W2-D
  `canonical_fold_supply_of_shiftLetterSupply` mechanism at a datum); the
  liaison + the shift-letter operator identities ⇒ the supply (GL-1 discharged,
  only GL-2's operator content survives); the `⊤`-fiber form (the compatibility
  gate evaporates); the dead-weight receipts (at a subsingleton fiber the fold
  is zero and `SupplySpan = ⊤`).

* §7 THE CANONICAL RECORD (the seam, named): W2-D's gate sliced per world
  (`CanonicalGraphLetterHodgeLiaisonAt`, `Iff.rfl` to the global gate); the
  transport along a datum equality `canonicalGenuineFamilyOf inp V = D`
  (`canonicalGraphLetterHodgeLiaisonAt_of_datum_eq`); the wave-11
  field-identification constructor `canonicalGenuineFamilyOf_eq_of_fields`
  (`hA`/`hbig`/`hcl` — the exact premises of `canonical_orbitLaw_of_identification`);
  the `hA`-only vanishing rows at the finite-point and twelve-point worlds; the
  `hA`/`hbig`-only purity row at ℙⁿ (the class map is never read).  With the
  liaison derived, W2-D's `CanonicalGraphShiftLetterSupply` is manufactured from
  the operator identities alone and `canonical_fold_supply_of_shiftLetterSupply`
  FIRES; the `LiveCapacityChart` assembly follows.

Zero placeholder tokens, zero kernel-bridging tactics, zero new axioms, no
decision-procedure bridges.
-/

import GSTCanonicalGraphLetterSupply
import GSTCanonicalGenuineFamily
import GSTCanonicalOrbitLaws
import GSTProjectiveHodgeBigrading
import GSTG0DebtPn
import GSTPositiveDimensionalLiveCoreKit
import GSTFiniteLineChartBasis
import GSTFinitePointHodgeData
import GSTFinitePointCohomology
import GSTFinitePointWorldCarrier
import GSTFinitePointAnalytification
import GSTTwelvePointCohomology
import GSTTwelvePointWorldCarrier
import GSTTwelvePointAnalytification
import GSTTwelvePointHodgeData
import GSTQuadricSupplyDischarge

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
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTPersistentHilbertReturn
open GSTCanonicalGenuineFamily
open GSTQuadricSupplyDischarge
open GSTUniversalGenuineClosure
open GSTCanonicalGraphLetterSupply
open GSTCanonicalOrbitLaws
open GSTProjectiveHodgeBigrading
open GSTG0DebtPn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis

namespace GSTGraphLetterLiaisonModelWorlds

/-! ## §0 The datum-level liaison — GL-1 at a constructed datum, every spine at once -/

/-- **GL-1 AT A DATUM.**  At the datum `D` and weight `p`: for EVERY geometric
cycle-class spine `G` of `D`, every actual scheme endomorphism `f`, and every
rational class `alpha` of the `(p,p)` fiber, the spine's supplied pushforward
operator (G0-D) sends `alpha` back into the fiber (G0-B).  The premises never
mention a spine — the §1 engines derive the law from the fiber's SHAPE alone —
and the conclusion binds every spine at once, so the row is exactly W2-D's
sector law at the datum, whichever spine a consumer installs. -/
def GraphLetterHodgeLiaisonAt (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  ∀ (G : GeometricCycleClassSpine V D) (f : ComplexSchemeEndomorphism V),
    ∀ alpha : RationalSingularCohomology D.analytification (2 * p),
      alpha ∈ rationalHodgeSubspace (D.hodgeBigrading p) →
      (G.pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
        rationalHodgeSubspace (D.hodgeBigrading p)

/-! ## §1 The sector engines — three fiber shapes, no spine law beyond its fields -/

/-- **THE PURITY ENGINE.**  A `⊤` fiber is preserved by every operator; the
  datum-level liaison at `(D, p)` follows from the fiber alone. -/
theorem liaisonAt_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤) :
    GraphLetterHodgeLiaisonAt V D p := by
  intro G f alpha _
  rw [htop]
  exact Submodule.mem_top

/-- **THE DEAD-FIBER ENGINE.**  A `⊥` fiber is preserved by every operator: a
  member is zero, its image is zero, zero is a member. -/
theorem liaisonAt_of_fiber_bot {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hbot : rationalHodgeSubspace (D.hodgeBigrading p) = ⊥) :
    GraphLetterHodgeLiaisonAt V D p := by
  intro G f alpha halpha
  rw [hbot] at halpha
  have h0 : alpha = 0 := (Submodule.mem_bot ℚ).mp halpha
  rw [h0, map_zero, hbot]
  exact Submodule.zero_mem _

/-- **THE ALGEBRAIC-GENERATION ENGINE.**  If the rational Hodge sector at
`(D, p)` lies inside the range of the cycle-class map, the spine's own two
fields transport the sector law: write `alpha = cl Z`, push the spine's
naturality square (`cl (f_* Z) = P (cl Z)`), close by `algebraic_is_hodge`
(the pushed cycle's class is Hodge).  The structural converse of W2-D's
algebraic-sector theorem: there the graph letters preserved the algebraic
subspace with no hypothesis; here the WHOLE fiber is inside the algebraic
range, so the same two spine fields carry the full sector law. -/
theorem liaisonAt_of_algebraicRange {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (halg : rationalHodgeSubspace (D.hodgeBigrading p) ≤ LinearMap.range (D.cycleClass p)) :
    GraphLetterHodgeLiaisonAt V D p := by
  intro G f alpha halpha
  obtain ⟨Z, hZ⟩ := LinearMap.mem_range.mp (halg halpha)
  have hnat := (G.pushforward_naturality p f.hom).naturality Z
  rw [← hZ, ← hnat]
  exact G.algebraic_is_hodge p _

/-- **THE WEIGHT-ZERO ARTERY AT EVERY DATUM — GL-1 AT WEIGHT 0, NO PREMISE.**
For ANY datum the rational Hodge fiber at weight `2·0` is the whole `H⁰`
(`rationalHodgeSubspace_eq_top_of_degree_zero`: the `spans` field over the
singleton index type `Fin (2·0+1)`), and a `⊤` fiber is preserved by every
operator.  The audit-certified row (AUDIT-W4I §2.4), at the datum. -/
theorem liaisonAt_weight_zero (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) : GraphLetterHodgeLiaisonAt V D 0 :=
  liaisonAt_of_fiber_top (GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero D)

/-- A subsingleton degree-`2p` cohomology forces a subsingleton fiber: the
fiber is a submodule of it. -/
theorem fiber_subsingleton_of_cohomology_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (RationalSingularCohomology D.analytification (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V D p) :=
  ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hsub a.1 b.1)⟩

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

/-- **THE VANISHING ENGINE.**  A subsingleton fiber is `⊥`, and the dead-fiber
engine fires: GL-1 at `(D, p)` from the vanishing alone — no bigrading
identification, no class-map identification, no spine property beyond its
fields. -/
theorem liaisonAt_of_fiber_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    GraphLetterHodgeLiaisonAt V D p :=
  liaisonAt_of_fiber_bot (fiber_eq_bot_of_fiber_subsingleton hsub)

/-- The vanishing engine in cohomology form: a subsingleton degree-`2p`
cohomology discharges GL-1 at `(D, p)`. -/
theorem liaisonAt_of_cohomology_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (RationalSingularCohomology D.analytification (2 * p))) :
    GraphLetterHodgeLiaisonAt V D p :=
  liaisonAt_of_fiber_subsingleton (fiber_subsingleton_of_cohomology_subsingleton hsub)

/-- **THE FIBER-`⊤` COMPATIBILITY RECEIPT.**  At a `⊤` fiber EVERY realized
closed correspondence — graph letter or not — is Hodge-compatible:
compatibility is membership in the fiber, and the fiber is everything. -/
theorem hodgeCompatible_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (R : RealizedFiniteClosedCorrespondence V D p)
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤) :
    R.HodgeCompatible := by
  intro alpha
  rw [htop]
  exact Submodule.mem_top

/-! ## §2 The ℙⁿ rows — GL-1 at the ambient projective worlds (the purity route) -/

/-- **THE GATE-FREE CONSTRUCTED-BIGRADING CARRIER AT ℙⁿ.**  The wave-8/9
analytification with the wave-9 pure-`(p,p)` bigrading at every weight; the
cycle-class slot is inert (the zero map) because GL-1 never reads it — this
datum carries the CONSTRUCTED BIGRADING, it is not a G0-C claim.  The
G0-C-carrying twin is `ambientGenuineDatum n D` (GSTG0DebtPn §2). -/
@[reducible] noncomputable def projectivePureDatum (n : ℕ) : HodgeBigradedBettiData (projectiveWorld n) where
  analytification := projectiveWorldAnalytification n
  hodgeBigrading := fun p => theProjectiveHodgeBigrading.bigrading n p
  cycleClass := fun _ => 0

/-- Field receipt: the carrier's analytification IS the wave-8/9 one. -/
theorem projectivePureDatum_analytification (n : ℕ) :
    (projectivePureDatum n).analytification = projectiveWorldAnalytification n :=
  rfl

/-- Field receipt: the carrier's weight-`p` bigrading IS the wave-9 pure one. -/
theorem projectivePureDatum_hodgeBigrading (n : ℕ) (p : ℕ) :
    (projectivePureDatum n).hodgeBigrading p = theProjectiveHodgeBigrading.bigrading n p :=
  rfl

/-- Field receipt: the carrier's fiber is `⊤` at every weight (the wave-9 purity
receipt at the carrier's own spelling). -/
theorem projectivePureDatum_fiber_eq_top (n : ℕ) (p : ℕ) :
    rationalHodgeSubspace ((projectivePureDatum n).hodgeBigrading p) = ⊤ :=
  projectiveHodgeFiber_eq_top n p

/-- **GL-1 AT ℙⁿ, CONSTRUCTED-BIGRADING FORM — EVERY WEIGHT, NO GATE.**  The
pure-`(p,p)` bigrading has `⊤` fiber at every weight, and a `⊤` fiber is
preserved by every operator: the spine pushforwards preserve the rational Hodge
sectors at `projectiveWorld n` at every weight, for every spine of the
constructed datum.  No `AmbientProjectiveCohomologyData` gate enters: this is a
receipt of the CONSTRUCTED bigrading, not of the classical cohomology
computation. -/
theorem projective_liaison_pureDatum (n : ℕ) (p : ℕ) :
    GraphLetterHodgeLiaisonAt (projectiveWorld n) (projectivePureDatum n) p :=
  liaisonAt_of_fiber_top (projectivePureDatum_fiber_eq_top n p)

/-- **GL-1 AT ℙⁿ, AMBIENT-DATUM FORM — EVERY WEIGHT, NO GATE.**  The same row
at the ambient datum `ambientGenuineDatum n D` (the `AmbientLinearSubspaceClassData`
carrier of GSTG0DebtPn §2): its fiber is `⊤` at every weight
(`ambientGenuineDatum_fiber_eq_top`), so the purity engine fires at the
ambient datum's own spelling. -/
theorem projective_liaison_ambientDatum (n : ℕ) (D : AmbientLinearSubspaceClassData)
    (p : ℕ) : GraphLetterHodgeLiaisonAt (projectiveWorld n) (ambientGenuineDatum n D) p :=
  liaisonAt_of_fiber_top (ambientGenuineDatum_fiber_eq_top n D p)

/-- **EVERY GRAPH LETTER AT ℙⁿ IS HODGE-COMPATIBLE — CONSTRUCTED-BIGRADING
FORM.**  The letter's operator IS the spine pushforward (`rfl`), and the
liaison above manufactures its compatibility certificate at every weight. -/
theorem projective_graphLetter_hodgeCompatible_pureDatum (n : ℕ) (p : ℕ)
    (G : GeometricCycleClassSpine (projectiveWorld n) (projectivePureDatum n))
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact projective_liaison_pureDatum n p G f alpha.1 alpha.2

/-- **EVERY GRAPH LETTER AT ℙⁿ IS HODGE-COMPATIBLE — AMBIENT-DATUM FORM.** -/
theorem projective_graphLetter_hodgeCompatible_ambientDatum (n : ℕ)
    (D : AmbientLinearSubspaceClassData) (p : ℕ)
    (G : GeometricCycleClassSpine (projectiveWorld n) (ambientGenuineDatum n D))
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact projective_liaison_ambientDatum n D p G f alpha.1 alpha.2

/-- **EVERY LETTER AT ℙⁿ IS HODGE-COMPATIBLE — GRAPH OR NOT.**  At the
constructed datum the fiber is `⊤`, so the compatibility gate evaporates for
EVERY realized closed correspondence; what survives at ℙⁿ is purely the
operator-realization content (GL-2). -/
theorem projective_letter_hodgeCompatible_pureDatum (n : ℕ) (p : ℕ)
    (R : RealizedFiniteClosedCorrespondence (projectiveWorld n) (projectivePureDatum n) p) :
    R.HodgeCompatible :=
  hodgeCompatible_of_fiber_top R (projectivePureDatum_fiber_eq_top n p)

/-- The ambient-datum twin: every realized letter at `ambientGenuineDatum n D`
is Hodge-compatible at every weight. -/
theorem projective_letter_hodgeCompatible_ambientDatum (n : ℕ) (D : AmbientLinearSubspaceClassData)
    (p : ℕ) (R : RealizedFiniteClosedCorrespondence (projectiveWorld n) (ambientGenuineDatum n D) p) :
    R.HodgeCompatible :=
  hodgeCompatible_of_fiber_top R (ambientGenuineDatum_fiber_eq_top n D p)

/-! ## §3 The vanishing worlds — GL-1 at the finite-point and twelve-point datums -/

/-- **GL-1 AT THE FINITE-POINT DATUM — EVERY WEIGHT, NO PREMISE.**  Weight 0 is
the artery; every positive weight rides the kernel-certified vanishing
(`deadFiber_subsingleton`: the degree-`2p` cohomology of the discrete
analytification vanishes) through the vanishing engine.  Nothing about the
record, nothing about a spine, nothing identified. -/
theorem finitePoint_liaison (N : ℕ) [NeZero N] (p : ℕ) :
    GraphLetterHodgeLiaisonAt (GSTFinitePointWorldCarrier.finitePointWorld N) (GSTFinitePointHodgeData.finitePointHodgeData N) p := by
  rcases p with _ | q
  · exact liaisonAt_weight_zero _ _
  · exact liaisonAt_of_fiber_subsingleton
      (GSTFinitePointHodgeData.deadFiber_subsingleton N (q + 1) (by omega))

/-- **GL-1 AT THE TWELVE-POINT DATUM — EVERY WEIGHT, NO PREMISE.**  The
twelve-point twin of `finitePoint_liaison`. -/
theorem twelvePoint_liaison (p : ℕ) :
    GraphLetterHodgeLiaisonAt GSTTwelvePointWorldCarrier.twelvePointWorld GSTTwelvePointHodgeData.twelvePointHodgeData p := by
  rcases p with _ | q
  · exact liaisonAt_weight_zero _ _
  · exact liaisonAt_of_fiber_subsingleton
      (GSTTwelvePointHodgeData.deadFiber_subsingleton (q + 1) (by omega))

/-- **EVERY GRAPH LETTER AT THE FINITE-POINT DATUM IS HODGE-COMPATIBLE** —
every weight, every spine of the datum, every endomorphism. -/
theorem finitePoint_graphLetter_hodgeCompatible (N : ℕ) [NeZero N] (p : ℕ)
    (G : GeometricCycleClassSpine (GSTFinitePointWorldCarrier.finitePointWorld N) (GSTFinitePointHodgeData.finitePointHodgeData N))
    (f : ComplexSchemeEndomorphism (GSTFinitePointWorldCarrier.finitePointWorld N)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact finitePoint_liaison N p G f alpha.1 alpha.2

/-- **EVERY GRAPH LETTER AT THE TWELVE-POINT DATUM IS HODGE-COMPATIBLE.** -/
theorem twelvePoint_graphLetter_hodgeCompatible (p : ℕ)
    (G : GeometricCycleClassSpine GSTTwelvePointWorldCarrier.twelvePointWorld GSTTwelvePointHodgeData.twelvePointHodgeData)
    (f : ComplexSchemeEndomorphism GSTTwelvePointWorldCarrier.twelvePointWorld) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact twelvePoint_liaison p G f alpha.1 alpha.2

/-! ## §4 The line world's weight-1 chart — GL-1 riding `lineDatum`'s own construction -/

/-- **THE LINE-DATUM SECTOR CRITERION.**  At `lineDatum M ω` every weight's
rational Hodge fiber has one of the three shapes the §1 engines consume:

* weight `0`: the fiber is `⊤` — the weight-zero artery;
* weight `1` (the live weight): the fiber is the span of the point classes
  (`lineOneFiber_eq_span`), and every point class IS the class of the closed
  point cycle `finiteLineSourceOne M i` (`lineOneClass` is that abbrev) — the
  fiber lies inside the cycle-class range;
* weights `p ≥ 2`: the fiber is `⊥` — the stash (`stashBigrading`,
  `rationalHodgeSubspace_stash_eq_bot`).

The construction itself, no orbit law, no capacity, no package. -/
theorem lineDatum_sector_criterion (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading p) = ⊤ ∨
      rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading p) = ⊥ ∨
      rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading p) ≤
        LinearMap.range ((lineDatum M ω).cycleClass p) := by
  by_cases hp1 : p = 1
  · subst hp1
    refine Or.inr (Or.inr ?_)
    rw [lineOneFiber_eq_span M ω]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_range.mpr ⟨GSTFiniteLinePrimitiveXSource.finiteLineSourceOne M i, rfl⟩
  · by_cases hp0 : p = 0
    · subst hp0
      exact Or.inl (GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero _)
    · refine Or.inr (Or.inl ?_)
      obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 2 := ⟨p - 2, by omega⟩
      have hstash : (lineDatum M ω).hodgeBigrading (q + 2) =
          GSTPositiveDimensionalLiveCoreKit.stashBigrading _ (2 * (q + 2)) := rfl
      rw [hstash]
      exact GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_stash_eq_bot (q + 2) (by omega)

/-- **GL-1 AT THE LINE WORLD'S CHART DATUM — EVERY WEIGHT, NO PREMISE.**  At
`lineDatum M ω` the sector criterion feeds the three engines at every weight;
the live weight `1` rides the algebraic-generation engine (the point classes
generate the fiber and are cycle classes), the dead weights the dead-fiber
engine, weight `0` the artery. -/
theorem lineDatum_liaison (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    GraphLetterHodgeLiaisonAt (finiteLineWorld M) (lineDatum M ω) p := by
  rcases lineDatum_sector_criterion M ω p with h | h | h
  · exact liaisonAt_of_fiber_top h
  · exact liaisonAt_of_fiber_bot h
  · exact liaisonAt_of_algebraicRange h

/-- **GL-1 AT THE LINE WORLD'S WEIGHT-ONE CHART** — the live weight on its own. -/
theorem lineDatum_liaison_one (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    GraphLetterHodgeLiaisonAt (finiteLineWorld M) (lineDatum M ω) 1 :=
  lineDatum_liaison M ω 1

/-- **EVERY GRAPH LETTER AT THE LINE WORLD'S CHART DATUM IS HODGE-COMPATIBLE**
— every weight, every spine of `lineDatum M ω`, every endomorphism. -/
theorem lineDatum_graphLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ)
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : ComplexSchemeEndomorphism (finiteLineWorld M)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact lineDatum_liaison M ω p G f alpha.1 alpha.2

/-- **THE COMPATIBILITY MANUFACTURER (generic form).**  The datum-level liaison
at `(D, p)` manufactures the `HodgeCompatible` certificate of every graph
letter of EVERY spine `G` at `D`: the letter's operator IS the spine pushforward
(`rfl`, the `graphRealized` literal), and the sector law is the liaison. -/
theorem graphRealized_hodgeCompatible_of_liaisonAt {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (h : GraphLetterHodgeLiaisonAt V D p) (G : GeometricCycleClassSpine V D)
    (f : ComplexSchemeEndomorphism V) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact h G f alpha.1 alpha.2

/-! ## §5 The supply corollaries at the datums — the C-2(iii) conjunct with GL-1 discharged -/

/-- **GL-2 AT A DATUM.**  Every shift letter `E_{j+1,j}` of the chart basis of
the datum's fiber is the Hodge operator of a Hodge-compatible realized closed
correspondence of the datum — W2-D's `CanonicalShiftLetterSupply` at a datum. -/
def DatumShiftLetterSupply (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (p n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)) : Prop :=
  ∀ j : Fin n, ∃ R : RealizedFiniteClosedCorrespondence V D p, ∃ hR : R.HodgeCompatible,
    R.hodgeOperator hR = GSTFiniteLineShiftSupply.shiftLetter b j

/-- **THE SPAN TRIANGLE AT A DATUM.**  From the datum-level shift-letter supply
(GL-2) the successor fold of the chart basis lies in the datum's supply span —
the W2-D `canonical_fold_supply_of_shiftLetterSupply` mechanism: the fold is
the sum of the shift letters (`fold_eq_sum_shiftLetter`), each shift letter is
a supplied letter operator (`SupplySpan_of_letter`), and the span closes under
sums (`fold_mem_of_shift_letters`). -/
theorem fold_mem_supplySpan_of_shiftLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hletters : DatumShiftLetterSupply V D p n b) :
    successorFold n b b.coord ∈ SupplySpan V D p := by
  have hmem : ∀ j : Fin n, GSTFiniteLineShiftSupply.shiftLetter b j ∈ SupplySpan V D p :=
    fun j => SupplySpan_of_letter V D p (hletters j)
  exact GSTFiniteLineShiftSupply.fold_mem_of_shift_letters b (SupplySpan V D p)
    (fun j => GSTFiniteLineShiftSupply.shiftLetter b j) hmem (fun j => rfl)

/-- The same conjunct in the raw-span spelling (the weapon's exact
supply span; `SupplySpan` is its named spelling, `Iff.rfl`). -/
theorem fold_mem_span_of_shiftLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hletters : DatumShiftLetterSupply V D p n b) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V D p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_supplySpan_of_shiftLetterSupply V D p n b hletters

/-- **GL-2 FROM THE LIAISON AND THE OPERATOR IDENTITIES.**  At a datum where
the liaison holds, a family of endomorphisms whose graph letters realize the
shift letters of the chart basis (the operator identities — GL-2's operator
content) yields the datum-level shift-letter supply: the liaison manufactures
each letter's compatibility certificate, the identities pin the operators. -/
theorem shiftLetterSupply_of_liaison_and_graphOps {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (G : GeometricCycleClassSpine V D) (hG1 : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    DatumShiftLetterSupply V D p n b := by
  intro j
  exact ⟨RealizedFiniteClosedCorrespondence.graphRealized G (f j),
    graphRealized_hodgeCompatible_of_liaisonAt hG1 G (f j), hop j _⟩

/-- **THE FUSED SUPPLY AT A DATUM — THE C-2(iii) CONJUNCT WITH GL-1
DISCHARGED.**  W2-D's `canonical_fold_supply_of_liaison_and_graphShifts`
consumed the GLOBAL liaison gate; at a datum where the liaison is DERIVED
(§2–§4), the same conclusion fires: the surviving hypotheses are the operator
identities (GL-2) — GL-1 is gone. -/
theorem fold_mem_supplySpan_of_liaison_and_graphOps {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (G : GeometricCycleClassSpine V D) (hG1 : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈ SupplySpan V D p :=
  fold_mem_supplySpan_of_shiftLetterSupply V D p n b
    (shiftLetterSupply_of_liaison_and_graphOps G hG1 f hop)

/-- The raw-span spelling of the fused supply. -/
theorem fold_mem_span_of_liaison_and_graphOps {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (G : GeometricCycleClassSpine V D) (hG1 : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V D p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_supplySpan_of_liaison_and_graphOps G hG1 f hop

/-- **THE `⊤`-FIBER SUPPLY — THE COMPATIBILITY GATE EVAPORATES.**  At a `⊤`
fiber every realized letter is Hodge-compatible (`hodgeCompatible_of_fiber_top`),
so the supply needs ONLY the operator identities: any realized letters whose
operators ARE the shift letters land the fold in the supply span.  This is the
ℙⁿ form of the (iii) conjunct. -/
theorem shiftLetterSupply_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤)
    (R : Fin n → RealizedFiniteClosedCorrespondence V D p)
    (hop : ∀ j : Fin n, (R j).hodgeOperator (hodgeCompatible_of_fiber_top (R j) htop) =
      GSTFiniteLineShiftSupply.shiftLetter b j) :
    DatumShiftLetterSupply V D p n b :=
  fun j => ⟨R j, hodgeCompatible_of_fiber_top (R j) htop, hop j⟩

/-- Hence the fold supply at a `⊤` fiber from the operator identities alone. -/
theorem fold_mem_supplySpan_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤)
    (R : Fin n → RealizedFiniteClosedCorrespondence V D p)
    (hop : ∀ j : Fin n, (R j).hodgeOperator (hodgeCompatible_of_fiber_top (R j) htop) =
      GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈ SupplySpan V D p :=
  fold_mem_supplySpan_of_shiftLetterSupply V D p n b (shiftLetterSupply_of_fiber_top htop R hop)

/-- **THE DEAD-WEIGHT RECEIPTS.**  At a subsingleton fiber every endomorphism
is zero — the successor fold is zero, zero lies in every span, and the supply
span is the whole (zero) endomorphism algebra.  The (iii) conjunct can never be
the obstruction at a dead weight. -/
theorem fold_eq_zero_of_fiber_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    successorFold n b b.coord = 0 := by
  refine LinearMap.ext fun x => ?_
  exact Subsingleton.elim _ _

/-- The fold lands in the supply span at a subsingleton fiber with NO letters. -/
theorem fold_mem_supplySpan_of_fiber_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    successorFold n b b.coord ∈ SupplySpan V D p := by
  rw [fold_eq_zero_of_fiber_subsingleton hsub]
  exact Submodule.zero_mem _

/-- At a subsingleton fiber the supply span is the whole endomorphism algebra
(the S-2 spanning face for free). -/
theorem supplySpan_eq_top_of_fiber_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    SupplySpan V D p = ⊤ := by
  apply top_unique
  intro T _
  have hT : T = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [hT]
  exact Submodule.zero_mem _

/-- **THE CHART ASSEMBLY AT A DATUM.**  The `LiveCapacityChart` of a datum at
`(V, D, p)` from rows (i) the return law and (ii) the capacity count (consumed
as premises) plus (iii) the datum-level supply (built from the liaison and the
operator identities).  The datum-level twin of W2-D's
`canonical_liveCapacityChart_of_shiftLetterSupply`. -/
theorem liveCapacityChart_of_liaison_and_graphOps {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (G : GeometricCycleClassSpine V D) (hG1 : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V D p))
    (hdesc : ∀ x : ClassicalHodgeFiber V D p,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V D p)
    (hcap : 3 ^ n < Nat.card (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U)) :
    LiveCapacityChart V D p :=
  ⟨S, J, n, b, U, hdesc, hcap, fold_mem_span_of_liaison_and_graphOps G hG1 f hop⟩

/-! ## §6 The per-world supply rows — ℙⁿ, the line chart, the vanishing worlds -/

/-- **THE FOLD SUPPLY AT ℙⁿ (CONSTRUCTED-BIGRADING FORM).**  The C-2(iii)
conjunct at every ambient projective world and weight: the liaison is derived
(§2), so only the shift-letter operator identities survive. -/
theorem projective_fold_supply_pureDatum (n : ℕ) (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (projectivePureDatum n) p))
    (G : GeometricCycleClassSpine (projectiveWorld n) (projectivePureDatum n))
    (f : Fin k → ComplexSchemeEndomorphism (projectiveWorld n))
    (hop : ∀ j : Fin k, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (projectiveWorld n) (projectivePureDatum n) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_liaison_and_graphOps G (projective_liaison_pureDatum n p) f hop

/-- **THE FOLD SUPPLY AT ℙⁿ, THE `⊤`-FIBER FORM — ANY LETTERS.**  At the
constructed datum every realized letter is compatible, so ANY realized letters
with the shift-letter operators land the fold. -/
theorem projective_fold_supply_pureDatum_of_letters (n : ℕ) (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (projectivePureDatum n) p))
    (R : Fin k → RealizedFiniteClosedCorrespondence (projectiveWorld n) (projectivePureDatum n) p)
    (hop : ∀ j : Fin k, (R j).hodgeOperator
      (projective_letter_hodgeCompatible_pureDatum n p (R j)) =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (projectiveWorld n) (projectivePureDatum n) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_shiftLetterSupply (projectiveWorld n) (projectivePureDatum n) p k b
    (shiftLetterSupply_of_fiber_top (projectivePureDatum_fiber_eq_top n p) R hop)

/-- **THE FOLD SUPPLY AT THE LINE WORLD'S WEIGHT-ONE CHART.**  The C-2(iii)
conjunct at `lineDatum M ω` at the live weight: the liaison is derived (§4),
so only the shift-letter operator identities survive. -/
theorem lineDatum_fold_supply_one (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : Fin k → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin k, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_liaison_and_graphOps G (lineDatum_liaison_one M ω) f hop

/-- **THE DEAD-WEIGHT SUPPLY RECEIPT, RAW-SPELLING FORM.**  At a subsingleton
fiber the fold is zero and lies in the weapon's exact supply span with NO
realization hypothesis.  (Structural note: a subsingleton module carries no
`Fin (k+1)`-basis — a basis vector would force `1 = 0` in ℚ — so the dead
weights carry no chart at all; the receipt records that the (iii) row can
never be the obstruction at a dead weight, whichever way a consumer spells
the chart.) -/
theorem fold_mem_span_of_fiber_subsingleton {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V D p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_supplySpan_of_fiber_subsingleton hsub

/-- **THE FOLD SUPPLY AT THE FINITE-POINT DATUM'S POSITIVE WEIGHTS — NO
LETTERS.**  The fiber is a subsingleton (`deadFiber_subsingleton`), so the
dead-weight receipt fires at every chart basis. -/
theorem finitePoint_fold_supply_of_vanishing (N : ℕ) [NeZero N] (q k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (GSTFinitePointWorldCarrier.finitePointWorld N) (GSTFinitePointHodgeData.finitePointHodgeData N)
        (q + 1))) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (GSTFinitePointWorldCarrier.finitePointWorld N)
            (GSTFinitePointHodgeData.finitePointHodgeData N) (q + 1) // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_fiber_subsingleton
    (GSTFinitePointHodgeData.deadFiber_subsingleton N (q + 1) (by omega))

/-- **THE FOLD SUPPLY AT THE TWELVE-POINT DATUM'S POSITIVE WEIGHTS — NO
LETTERS.**  The twelve-point twin. -/
theorem twelvePoint_fold_supply_of_vanishing (q k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber GSTTwelvePointWorldCarrier.twelvePointWorld GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1))) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence GSTTwelvePointWorldCarrier.twelvePointWorld
            GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_fiber_subsingleton
    (GSTTwelvePointHodgeData.deadFiber_subsingleton (q + 1) (by omega))

/-! ## §7 The canonical record — the seam named, W2-D's battery fired -/

/-- **W2-D's GATE, SLICED TO ONE WORLD AND WEIGHT.**  `CanonicalGraphLetterHodgeLiaison inp`
is EXACTLY this predicate at every world and weight
(`canonicalGraphLetterHodgeLiaison_iff`), so a per-world derivation is a
per-world instance of the gate — nothing weaker. -/
def CanonicalGraphLetterHodgeLiaisonAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) : Prop :=
  ∀ (f : ComplexSchemeEndomorphism V),
    ∀ alpha : RationalSingularCohomology (inp.analytification V) (2 * p),
      alpha ∈ rationalHodgeSubspace (inp.hodgeBigrading V p) →
      ((inp.spine V).pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
        rationalHodgeSubspace (inp.hodgeBigrading V p)

/-- **THE SLICING LAW.**  W2-D's global gate is the per-world predicate at
every world and weight — definitional (`∀`-associativity). -/
theorem canonicalGraphLetterHodgeLiaison_iff (inp : ClassicalG0Inputs) :
    CanonicalGraphLetterHodgeLiaison inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        CanonicalGraphLetterHodgeLiaisonAt inp V p :=
  Iff.rfl

/-- **THE RECORD INSTANTIATES ITS OWN DATUM'S LIAISON.**  The canonical
family's datum at `V` is assembled from the record's three fields by `rfl`
(`canonicalGenuineFamilyOf`), and the record's spine field is a spine of that
datum — so the datum-level liaison at `canonicalGenuineFamilyOf inp V` is the
record-level law at `inp`, definitionally. -/
theorem canonical_liaisonAt_of_datum (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (h : GraphLetterHodgeLiaisonAt V (canonicalGenuineFamilyOf inp V) p) :
    CanonicalGraphLetterHodgeLiaisonAt inp V p :=
  h (inp.spine V)

/-- **THE WEIGHT-ZERO ARTERY AT THE RECORD — GL-1 AT WEIGHT 0, EVERY WORLD,
NO PREMISE** (the audit-certified row, AUDIT-W4I §2.4, at its record spelling). -/
theorem canonical_liaisonAt_weight_zero (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) : CanonicalGraphLetterHodgeLiaisonAt inp V 0 :=
  canonical_liaisonAt_of_datum inp V 0 (liaisonAt_weight_zero V (canonicalGenuineFamilyOf inp V))

/-- **THE VANISHING ENGINE AT THE RECORD.**  If the degree-`2p` cohomology of
the record's analytification is subsingleton, the record's fiber at `p` is a
subsingleton and the dead-fiber engine fires — GL-1 at `(inp, V, p)` from the
analytification alone: no bigrading identification, no class-map
identification. -/
theorem canonical_liaisonAt_of_cohomology_subsingleton (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    CanonicalGraphLetterHodgeLiaisonAt inp V p :=
  canonical_liaisonAt_of_datum inp V p (liaisonAt_of_cohomology_subsingleton hsub)

/-- **THE DATUM-EQUALITY TRANSPORT.**  If the canonical family's datum at `V`
IS the datum `D` (an equality of datums), the datum-level liaison at `D` is
W2-D's gate at `(inp, V, p)`: the record's spine field is a spine of the
identified datum and the fibers coincide.  This is the seam the canonical rows
ride — a datum equality, named as such. -/
theorem canonicalGraphLetterHodgeLiaisonAt_of_datum_eq (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p : Nat)
    (hD : canonicalGenuineFamilyOf inp V = D) (h : GraphLetterHodgeLiaisonAt V D p) :
    CanonicalGraphLetterHodgeLiaisonAt inp V p := by
  subst hD
  exact canonical_liaisonAt_of_datum inp V p h

/-- **THE COMPATIBILITY TRANSPORT.**  Under the datum equality, every canonical
graph letter at `(V, p)` is Hodge-compatible: W2-D's
`canonicalGraphLetter_hodgeCompatible_of_liaison` consumes the record-level
law, which the datum-level liaison supplies. -/
theorem canonical_graphLetter_hodgeCompatible_of_datum_eq (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p : Nat)
    (hD : canonicalGenuineFamilyOf inp V = D) (h : GraphLetterHodgeLiaisonAt V D p)
    (f : ComplexSchemeEndomorphism V) :
    (canonicalGraphLetter inp V f p).HodgeCompatible := by
  subst hD
  exact canonicalGraphLetter_hodgeCompatible_of_liaison inp V p f (h (inp.spine V) f)

/-- **THE MELT BRIDGE (bigrading).**  At a reflexive identification the
cases-defined Along cast is the datum's own bigrading field.  The proof uses
the corpus `_rfl` melt receipt, projection iota, and argument-level proof
irrelevance (the two kernel-certain reductions) — never an iota demand on an
opaque equality proof. -/
private theorem hodgeBigradingAlong_melt {V : SmoothProjectiveComplexScheme}
    (A : AnalytificationData V)
    (bigD : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (clD : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p))
    (hA : A = A) (p : Nat) :
    GSTCanonicalOrbitLaws.hodgeBigradingAlong (⟨A, bigD, clD⟩ : HodgeBigradedBettiData V) hA p =
      bigD p := by
  have h2 : GSTCanonicalOrbitLaws.hodgeBigradingAlong (⟨A, bigD, clD⟩ : HodgeBigradedBettiData V)
      (Eq.refl A) p = bigD p := GSTCanonicalOrbitLaws.hodgeBigradingAlong_rfl _ p
  rw [← h2]
  rfl

/-- **THE MELT BRIDGE (cycle class).**  The cycle-class twin of the melt. -/
private theorem cycleClassAlong_melt {V : SmoothProjectiveComplexScheme}
    (A : AnalytificationData V)
    (bigD : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (clD : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p))
    (hA : A = A) (p : Nat) :
    GSTCanonicalOrbitLaws.cycleClassAlong (⟨A, bigD, clD⟩ : HodgeBigradedBettiData V) hA p =
      clD p := by
  have h2 : GSTCanonicalOrbitLaws.cycleClassAlong (⟨A, bigD, clD⟩ : HodgeBigradedBettiData V)
      (Eq.refl A) p = clD p := GSTCanonicalOrbitLaws.cycleClassAlong_rfl _ p
  rw [← h2]
  rfl

/-- **THE FIELD-IDENTIFICATION CONSTRUCTOR.**  The wave-11 field equations of
the packaging seam (`canonical_orbitLaw_of_identification`'s exact premises —
`hA`, the Along-transported `hbig`, the Along-transported `hcl`) compose into
a DATUM EQUALITY `canonicalGenuineFamilyOf inp V = D`.  Proof: destruct the
datum, `subst` the analytification equation at the variable, melt the Along
casts (the melt bridges above), and close the structure congruence by `funext`
+ `cases` + `rfl` (the corpus's `canonical_orbitLaw_of_identification`
discipline). -/
theorem canonicalGenuineFamilyOf_eq_of_fields (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification)
    (hbig : ∀ p : Nat, inp.hodgeBigrading V p = GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA p)
    (hcl : ∀ p : Nat, inp.cycleClass V p = GSTCanonicalOrbitLaws.cycleClassAlong D hA p) :
    canonicalGenuineFamilyOf inp V = D := by
  obtain ⟨A, bigD, clD⟩ := D
  have hA' : inp.analytification V = A := hA
  subst hA'
  have hbigm : ∀ p : Nat, inp.hodgeBigrading V p = bigD p := fun p =>
    (hbig p).trans (hodgeBigradingAlong_melt (inp.analytification V) bigD clD hA p)
  have hclm : ∀ p : Nat, inp.cycleClass V p = clD p := fun p =>
    (hcl p).trans (cycleClassAlong_melt (inp.analytification V) bigD clD hA p)
  show (⟨inp.analytification V, (fun p : Nat => inp.hodgeBigrading V p),
      (fun p : Nat => inp.cycleClass V p)⟩ : HodgeBigradedBettiData V) =
    ⟨inp.analytification V, bigD, clD⟩
  have hf1 : (fun p : Nat => inp.hodgeBigrading V p) = bigD := funext hbigm
  have hf2 : (fun p : Nat => inp.cycleClass V p) = clD := funext hclm
  cases hf1
  cases hf2
  rfl

/-- **THE CANONICAL LIAISON FROM THE FIELD IDENTIFICATION.**  The per-world
form of the transport: the three wave-11 field equations at `V` plus the
datum-level liaison at `D` give W2-D's gate at `(inp, V, p)`. -/
theorem canonical_liaisonAt_of_fieldIdentification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p : Nat)
    (hA : inp.analytification V = D.analytification)
    (hbig : ∀ p : Nat, inp.hodgeBigrading V p = GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA p)
    (hcl : ∀ p : Nat, inp.cycleClass V p = GSTCanonicalOrbitLaws.cycleClassAlong D hA p)
    (h : GraphLetterHodgeLiaisonAt V D p) :
    CanonicalGraphLetterHodgeLiaisonAt inp V p :=
  canonicalGraphLetterHodgeLiaisonAt_of_datum_eq inp V D p
    (canonicalGenuineFamilyOf_eq_of_fields inp V D hA hbig hcl) h

/-- **THE CANONICAL LIAISON FROM A PURE IDENTIFICATION — NO CLASS-MAP
PREMISE.**  If the datum `D` has `⊤` fibers at every weight and the record's
analytification and bigrading at `V` are `D`'s (the Along-transported field
equations), the record's own fiber at `V` is `⊤` at every weight and the purity
engine fires.  GL-1 does not read the class map, so `hcl` is never consumed —
the ℙⁿ canonical row rides `hA` and `hbig` ALONE. -/
theorem canonical_liaisonAt_of_pureIdentification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p : Nat)
    (hpure : ∀ q : Nat, rationalHodgeSubspace (D.hodgeBigrading q) = ⊤)
    (hA : inp.analytification V = D.analytification)
    (hbig : ∀ q : Nat, inp.hodgeBigrading V q = GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA q) :
    CanonicalGraphLetterHodgeLiaisonAt inp V p := by
  obtain ⟨A, bigD, clD⟩ := D
  have hA' : inp.analytification V = A := hA
  subst hA'
  have hbigm : ∀ q : Nat, inp.hodgeBigrading V q = bigD q := fun q =>
    (hbig q).trans (hodgeBigradingAlong_melt (inp.analytification V) bigD clD hA q)
  intro f alpha halpha
  have htop : rationalHodgeSubspace (inp.hodgeBigrading V p) = ⊤ := by
    rw [hbigm p]
    exact hpure p
  rw [htop]
  exact Submodule.mem_top

/-! ### The per-world canonical rows (the seam carried, never hidden) -/

/-- **GL-1 AT THE FINITE-POINT WORLD, CANONICAL FORM — THE ANALYTIFICATION
IDENTIFICATION ALONE.**  Under `hA` (the G0-A row at this world — the record's
analytification is the discrete one), GL-1 holds at the canonical datum at
EVERY weight: weight 0 is the artery, every positive weight rides the
kernel-certified vanishing through the record-level vanishing engine.  No
`hbig`, no `hcl`: this row is a pure G0-A receipt. -/
theorem canonical_finitePoint_liaison (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (hA : inp.analytification (GSTFinitePointWorldCarrier.finitePointWorld N) = GSTFinitePointAnalytification.finitePointAnalytification N)
    (p : Nat) : CanonicalGraphLetterHodgeLiaisonAt inp (GSTFinitePointWorldCarrier.finitePointWorld N) p := by
  rcases p with _ | q
  · exact canonical_liaisonAt_weight_zero inp (GSTFinitePointWorldCarrier.finitePointWorld N)
  · exact canonical_liaisonAt_of_cohomology_subsingleton inp (GSTFinitePointWorldCarrier.finitePointWorld N) (q + 1)
      (by
        rw [hA]
        exact GSTFinitePointCohomology.finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega))

/-- **GL-1 AT THE TWELVE-POINT WORLD, CANONICAL FORM — THE ANALYTIFICATION
IDENTIFICATION ALONE.**  The twelve-point twin of `canonical_finitePoint_liaison`. -/
theorem canonical_twelvePoint_liaison (inp : ClassicalG0Inputs)
    (hA : inp.analytification GSTTwelvePointWorldCarrier.twelvePointWorld = GSTTwelvePointAnalytification.twelvePointAnalytification)
    (p : Nat) : CanonicalGraphLetterHodgeLiaisonAt inp GSTTwelvePointWorldCarrier.twelvePointWorld p := by
  rcases p with _ | q
  · exact canonical_liaisonAt_weight_zero inp GSTTwelvePointWorldCarrier.twelvePointWorld
  · exact canonical_liaisonAt_of_cohomology_subsingleton inp GSTTwelvePointWorldCarrier.twelvePointWorld (q + 1)
      (by
        rw [hA]
        exact GSTTwelvePointCohomology.twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega))

/-- **GL-1 AT ℙⁿ, CANONICAL FORM — `hA` AND `hbig` ALONE.**  Under the
analytification identification and the Along-transported bigrading
identification with the constructed pure datum, GL-1 holds at the canonical
datum at every weight; the class map is never read (the pure-identification
transport).  The `hbig` premise is the G0-B row at ℙⁿ — the true bigrading of
projective space IS the pure-`(p,p)` one (classical purity, the wave-9
constructed row) — an M1 instance, carried openly. -/
theorem canonical_projective_liaison (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p : ℕ) : CanonicalGraphLetterHodgeLiaisonAt inp (projectiveWorld n) p :=
  canonical_liaisonAt_of_pureIdentification inp (projectiveWorld n) (projectivePureDatum n) p
    (fun q => projectivePureDatum_fiber_eq_top n q) hA hbig

/-- **GL-1 AT ℙⁿ, CANONICAL FORM AT THE AMBIENT DATUM.**  The same row with
the ambient datum `ambientGenuineDatum n D` as the identified datum (its fiber
is `⊤` at every weight; the class map is still never read). -/
theorem canonical_projective_liaison_ambientDatum (n : ℕ) (inp : ClassicalG0Inputs)
    (D : AmbientLinearSubspaceClassData)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (ambientGenuineDatum n D) hA q)
    (p : ℕ) : CanonicalGraphLetterHodgeLiaisonAt inp (projectiveWorld n) p :=
  canonical_liaisonAt_of_pureIdentification inp (projectiveWorld n) (ambientGenuineDatum n D) p
    (fun q => ambientGenuineDatum_fiber_eq_top n D q) hA hbig

/-- **GL-1 AT THE LINE WORLD'S CHART, CANONICAL FORM — THE THREE FIELD
IDENTIFICATIONS.**  Under `hA`, `hbig`, `hcl` with the chart datum `lineDatum M ω`
(the wave-11 field equations), GL-1 holds at the canonical datum at every
weight.  AUDIT-W1G R2, carried openly: `hbig` at `p = 1` is the weight-1 Hodge
statement of the canonical datum at this world — this row is a TRANSPORT of
the datum-level liaison (§4), not a Hodge-content win at the record. -/
theorem canonical_line_liaison (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) =
      (lineDatum M ω).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (lineDatum M ω) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (lineDatum M ω) hA q)
    (p : ℕ) : CanonicalGraphLetterHodgeLiaisonAt inp (finiteLineWorld M) p :=
  canonical_liaisonAt_of_fieldIdentification inp (finiteLineWorld M) (lineDatum M ω) p
    hA hbig hcl (lineDatum_liaison M ω p)

/-- **EVERY CANONICAL GRAPH LETTER AT THE FINITE-POINT WORLD IS
HODGE-COMPATIBLE — `hA` ALONE.** -/
theorem canonical_finitePoint_graphLetter_hodgeCompatible (N : ℕ) [NeZero N]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (GSTFinitePointWorldCarrier.finitePointWorld N) = GSTFinitePointAnalytification.finitePointAnalytification N)
    (p : ℕ) (f : ComplexSchemeEndomorphism (GSTFinitePointWorldCarrier.finitePointWorld N)) :
    (canonicalGraphLetter inp (GSTFinitePointWorldCarrier.finitePointWorld N) f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp (GSTFinitePointWorldCarrier.finitePointWorld N) p f
    (canonical_finitePoint_liaison N inp hA p f)

/-- **EVERY CANONICAL GRAPH LETTER AT THE TWELVE-POINT WORLD IS
HODGE-COMPATIBLE — `hA` ALONE.** -/
theorem canonical_twelvePoint_graphLetter_hodgeCompatible (inp : ClassicalG0Inputs)
    (hA : inp.analytification GSTTwelvePointWorldCarrier.twelvePointWorld = GSTTwelvePointAnalytification.twelvePointAnalytification)
    (p : ℕ) (f : ComplexSchemeEndomorphism GSTTwelvePointWorldCarrier.twelvePointWorld) :
    (canonicalGraphLetter inp GSTTwelvePointWorldCarrier.twelvePointWorld f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp GSTTwelvePointWorldCarrier.twelvePointWorld p f
    (canonical_twelvePoint_liaison inp hA p f)

/-- **EVERY CANONICAL GRAPH LETTER AT ℙⁿ IS HODGE-COMPATIBLE — `hA`/`hbig`.** -/
theorem canonical_projective_graphLetter_hodgeCompatible (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p : ℕ) (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (canonicalGraphLetter inp (projectiveWorld n) f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp (projectiveWorld n) p f
    (canonical_projective_liaison n inp hA hbig p f)

/-- **EVERY CANONICAL GRAPH LETTER AT THE LINE WORLD'S CHART IS
HODGE-COMPATIBLE — THE THREE FIELD IDENTIFICATIONS.** -/
theorem canonical_line_graphLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) = (lineDatum M ω).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (lineDatum M ω) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (lineDatum M ω) hA q)
    (p : ℕ) (f : ComplexSchemeEndomorphism (finiteLineWorld M)) :
    (canonicalGraphLetter inp (finiteLineWorld M) f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp (finiteLineWorld M) p f
    (canonical_line_liaison M inp ω hA hbig hcl p f)

/-! ### The canonical supply battery — W2-D's corollaries with GL-1 discharged -/

/-- **GL-2 (GRAPH FORM) FROM THE DATUM LIAISON AND THE OPERATOR IDENTITIES.**
Under the datum equality `canonicalGenuineFamilyOf inp V = D`, with the
datum-level liaison at `D` and a family of endomorphisms whose canonical graph
letters realize the shift letters of the chart basis (the operator identities),
W2-D's `CanonicalGraphShiftLetterSupply` holds: the liaison manufactures every
letter's compatibility certificate, the identities pin the operators.  The
GL-1-free spelling of the supply front — GL-1 is gone. -/
theorem canonical_graphShiftLetterSupply_of_datum_liaison (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hD : canonicalGenuineFamilyOf inp V = D) (h : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc : (canonicalGraphLetter inp V (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp V (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    CanonicalGraphShiftLetterSupply inp V p n b := by
  subst hD
  intro j
  exact ⟨f j,
    canonicalGraphLetter_hodgeCompatible_of_liaison inp V p (f j) (h (inp.spine V) (f j)),
    hop j _⟩

/-- **THE C-2(iii) CONJUNCT AT THE RECORD — `canonical_fold_supply_of_shiftLetterSupply`
FIRES.**  W2-D's own span triangle consumes the manufactured graph-letter
supply: the successor fold of the chart basis of the canonical fiber lies in
the weapon's exact supply span.  The surviving hypotheses are the datum
equality (the seam) and the operator identities (GL-2). -/
theorem canonical_fold_supply_of_datum_liaison_and_graphOps (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hD : canonicalGenuineFamilyOf inp V = D) (h : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc : (canonicalGraphLetter inp V (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp V (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp V p n b
    (canonicalGraphShiftLetterSupply_imp inp V p n b
      (canonical_graphShiftLetterSupply_of_datum_liaison inp V D p n b hD h f hop))

/-- The same conjunct in the corpus's named-span spelling (`SupplySpan`). -/
theorem canonical_fold_mem_supplySpan_of_datum_liaison_and_graphOps
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hD : canonicalGenuineFamilyOf inp V = D) (h : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc : (canonicalGraphLetter inp V (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp V (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈ SupplySpan V (canonicalGenuineFamilyOf inp V) p :=
  canonical_fold_mem_supplySpan_of_shiftLetterSupply inp V p n b
    (canonicalGraphShiftLetterSupply_imp inp V p n b
      (canonical_graphShiftLetterSupply_of_datum_liaison inp V D p n b hD h f hop))

/-- **THE CHART ASSEMBLY AT THE RECORD.**  W2-D's
`canonical_liveCapacityChart_of_shiftLetterSupply` fires at a world where the
datum-level liaison is derived: rows (i) the return law and (ii) the capacity
count are consumed as premises, row (iii) the supply is manufactured from the
liaison and the operator identities. -/
theorem canonical_liveCapacityChart_of_datum_liaison_and_graphOps
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hD : canonicalGenuineFamilyOf inp V = D) (h : GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc : (canonicalGraphLetter inp V (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp V (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hdesc : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hcap : 3 ^ n <
      Nat.card (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U)) :
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p :=
  canonical_liveCapacityChart_of_shiftLetterSupply inp V p n b S J U hdesc hcap
    (canonicalGraphShiftLetterSupply_imp inp V p n b
      (canonical_graphShiftLetterSupply_of_datum_liaison inp V D p n b hD h f hop))

/-- **THE FOLD SUPPLY AT ℙⁿ, CANONICAL FORM.**  The C-2(iii) conjunct at the
canonical datum of every ambient projective world: the liaison is transported
along the field identification (§7), W2-D's triangle fires, and only the
operator identities survive. -/
theorem canonical_projective_fold_supply (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (canonicalGenuineFamilyOf inp (projectiveWorld n)) p))
    (f : Fin k → ComplexSchemeEndomorphism (projectiveWorld n))
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp (projectiveWorld n) (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp (projectiveWorld n) (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (projectiveWorld n)
            (canonicalGenuineFamilyOf inp (projectiveWorld n)) p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp (projectiveWorld n) p k b
    (canonicalGraphShiftLetterSupply_imp inp (projectiveWorld n) p k b
      (fun j => ⟨f j,
        canonical_projective_graphLetter_hodgeCompatible n inp hA hbig p (f j),
        hop j _⟩))

/-- **THE FOLD SUPPLY AT THE FINITE-POINT WORLD, CANONICAL FORM — `hA`
ALONE.**  The C-2(iii) conjunct at the canonical datum of the finite-point
world at every weight: the compatibility certificates are manufactured from
the `hA`-only liaison, only the operator identities survive. -/
theorem canonical_finitePoint_fold_supply (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (hA : inp.analytification (GSTFinitePointWorldCarrier.finitePointWorld N) = GSTFinitePointAnalytification.finitePointAnalytification N)
    (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (GSTFinitePointWorldCarrier.finitePointWorld N)
        (canonicalGenuineFamilyOf inp (GSTFinitePointWorldCarrier.finitePointWorld N)) p))
    (f : Fin k → ComplexSchemeEndomorphism (GSTFinitePointWorldCarrier.finitePointWorld N))
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp (GSTFinitePointWorldCarrier.finitePointWorld N) (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp (GSTFinitePointWorldCarrier.finitePointWorld N) (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (GSTFinitePointWorldCarrier.finitePointWorld N)
            (canonicalGenuineFamilyOf inp (GSTFinitePointWorldCarrier.finitePointWorld N)) p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp (GSTFinitePointWorldCarrier.finitePointWorld N) p k b
    (canonicalGraphShiftLetterSupply_imp inp (GSTFinitePointWorldCarrier.finitePointWorld N) p k b
      (fun j => ⟨f j,
        canonical_finitePoint_graphLetter_hodgeCompatible N inp hA p (f j),
        hop j _⟩))

/-- **THE FOLD SUPPLY AT THE TWELVE-POINT WORLD, CANONICAL FORM — `hA`
ALONE.**  The twelve-point twin. -/
theorem canonical_twelvePoint_fold_supply (inp : ClassicalG0Inputs)
    (hA : inp.analytification GSTTwelvePointWorldCarrier.twelvePointWorld = GSTTwelvePointAnalytification.twelvePointAnalytification)
    (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber GSTTwelvePointWorldCarrier.twelvePointWorld (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p))
    (f : Fin k → ComplexSchemeEndomorphism GSTTwelvePointWorldCarrier.twelvePointWorld)
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp GSTTwelvePointWorldCarrier.twelvePointWorld (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp GSTTwelvePointWorldCarrier.twelvePointWorld (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence GSTTwelvePointWorldCarrier.twelvePointWorld
            (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp GSTTwelvePointWorldCarrier.twelvePointWorld p k b
    (canonicalGraphShiftLetterSupply_imp inp GSTTwelvePointWorldCarrier.twelvePointWorld p k b
      (fun j => ⟨f j,
        canonical_twelvePoint_graphLetter_hodgeCompatible inp hA p (f j),
        hop j _⟩))

/-- **THE FOLD SUPPLY AT THE LINE WORLD'S WEIGHT-ONE CHART, CANONICAL FORM —
THE THREE FIELD IDENTIFICATIONS.**  The C-2(iii) conjunct at the canonical
datum of the line world's live weight, under the seam carried openly. -/
theorem canonical_line_fold_supply_one (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) = (lineDatum M ω).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (lineDatum M ω) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (lineDatum M ω) hA q)
    (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 1))
    (f : Fin k → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp (finiteLineWorld M) (f j) 1).HodgeCompatible,
      (canonicalGraphLetter inp (finiteLineWorld M) (f j) 1).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp (finiteLineWorld M) 1 k b
    (canonicalGraphShiftLetterSupply_imp inp (finiteLineWorld M) 1 k b
      (fun j => ⟨f j,
        canonical_line_graphLetter_hodgeCompatible M inp ω hA hbig hcl 1 (f j),
        hop j _⟩))

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check GraphLetterHodgeLiaisonAt
#check liaisonAt_of_fiber_top
#check liaisonAt_of_fiber_bot
#check liaisonAt_of_algebraicRange
#check liaisonAt_weight_zero
#check fiber_subsingleton_of_cohomology_subsingleton
#check fiber_eq_bot_of_fiber_subsingleton
#check liaisonAt_of_fiber_subsingleton
#check liaisonAt_of_cohomology_subsingleton
#check hodgeCompatible_of_fiber_top
#check projectivePureDatum
#check projectivePureDatum_analytification
#check projectivePureDatum_hodgeBigrading
#check projectivePureDatum_fiber_eq_top
#check projective_liaison_pureDatum
#check projective_liaison_ambientDatum
#check projective_graphLetter_hodgeCompatible_pureDatum
#check projective_graphLetter_hodgeCompatible_ambientDatum
#check projective_letter_hodgeCompatible_pureDatum
#check projective_letter_hodgeCompatible_ambientDatum
#check finitePoint_liaison
#check twelvePoint_liaison
#check finitePoint_graphLetter_hodgeCompatible
#check twelvePoint_graphLetter_hodgeCompatible
#check lineDatum_sector_criterion
#check lineDatum_liaison
#check lineDatum_liaison_one
#check lineDatum_graphLetter_hodgeCompatible
#check graphRealized_hodgeCompatible_of_liaisonAt
#check DatumShiftLetterSupply
#check fold_mem_supplySpan_of_shiftLetterSupply
#check fold_mem_span_of_shiftLetterSupply
#check shiftLetterSupply_of_liaison_and_graphOps
#check fold_mem_supplySpan_of_liaison_and_graphOps
#check fold_mem_span_of_liaison_and_graphOps
#check shiftLetterSupply_of_fiber_top
#check fold_mem_supplySpan_of_fiber_top
#check fold_eq_zero_of_fiber_subsingleton
#check fold_mem_supplySpan_of_fiber_subsingleton
#check supplySpan_eq_top_of_fiber_subsingleton
#check liveCapacityChart_of_liaison_and_graphOps
#check projective_fold_supply_pureDatum
#check projective_fold_supply_pureDatum_of_letters
#check lineDatum_fold_supply_one
#check fold_mem_span_of_fiber_subsingleton
#check finitePoint_fold_supply_of_vanishing
#check twelvePoint_fold_supply_of_vanishing
#check CanonicalGraphLetterHodgeLiaisonAt
#check canonicalGraphLetterHodgeLiaison_iff
#check canonical_liaisonAt_of_datum
#check canonical_liaisonAt_weight_zero
#check canonical_liaisonAt_of_cohomology_subsingleton
#check canonicalGraphLetterHodgeLiaisonAt_of_datum_eq
#check canonical_graphLetter_hodgeCompatible_of_datum_eq
#check canonicalGenuineFamilyOf_eq_of_fields
#check canonical_liaisonAt_of_fieldIdentification
#check canonical_liaisonAt_of_pureIdentification
#check canonical_finitePoint_liaison
#check canonical_twelvePoint_liaison
#check canonical_projective_liaison
#check canonical_projective_liaison_ambientDatum
#check canonical_line_liaison
#check canonical_finitePoint_graphLetter_hodgeCompatible
#check canonical_twelvePoint_graphLetter_hodgeCompatible
#check canonical_projective_graphLetter_hodgeCompatible
#check canonical_line_graphLetter_hodgeCompatible
#check canonical_graphShiftLetterSupply_of_datum_liaison
#check canonical_fold_supply_of_datum_liaison_and_graphOps
#check canonical_fold_mem_supplySpan_of_datum_liaison_and_graphOps
#check canonical_liveCapacityChart_of_datum_liaison_and_graphOps
#check canonical_projective_fold_supply
#check canonical_finitePoint_fold_supply
#check canonical_twelvePoint_fold_supply
#check canonical_line_fold_supply_one

#print axioms canonicalGraphLetterHodgeLiaison_iff
#print axioms liaisonAt_of_fiber_top
#print axioms liaisonAt_of_fiber_bot
#print axioms liaisonAt_of_algebraicRange
#print axioms liaisonAt_weight_zero
#print axioms liaisonAt_of_fiber_subsingleton
#print axioms liaisonAt_of_cohomology_subsingleton
#print axioms hodgeCompatible_of_fiber_top
#print axioms projective_liaison_pureDatum
#print axioms projective_liaison_ambientDatum
#print axioms projective_letter_hodgeCompatible_pureDatum
#print axioms projective_letter_hodgeCompatible_ambientDatum
#print axioms finitePoint_liaison
#print axioms twelvePoint_liaison
#print axioms lineDatum_sector_criterion
#print axioms lineDatum_liaison
#print axioms graphRealized_hodgeCompatible_of_liaisonAt
#print axioms fold_mem_supplySpan_of_shiftLetterSupply
#print axioms fold_mem_supplySpan_of_liaison_and_graphOps
#print axioms fold_mem_supplySpan_of_fiber_top
#print axioms fold_mem_supplySpan_of_fiber_subsingleton
#print axioms supplySpan_eq_top_of_fiber_subsingleton
#print axioms liveCapacityChart_of_liaison_and_graphOps
#print axioms projective_fold_supply_pureDatum_of_letters
#print axioms lineDatum_fold_supply_one
#print axioms canonical_liaisonAt_weight_zero
#print axioms canonical_liaisonAt_of_cohomology_subsingleton
#print axioms canonicalGraphLetterHodgeLiaisonAt_of_datum_eq
#print axioms canonicalGenuineFamilyOf_eq_of_fields
#print axioms canonical_liaisonAt_of_pureIdentification
#print axioms canonical_finitePoint_liaison
#print axioms canonical_twelvePoint_liaison
#print axioms canonical_projective_liaison
#print axioms canonical_line_liaison
#print axioms canonical_graphShiftLetterSupply_of_datum_liaison
#print axioms canonical_fold_supply_of_datum_liaison_and_graphOps
#print axioms canonical_liveCapacityChart_of_datum_liaison_and_graphOps
#print axioms canonical_projective_fold_supply
#print axioms canonical_finitePoint_fold_supply
#print axioms canonical_twelvePoint_fold_supply
#print axioms canonical_line_fold_supply_one

end GSTGraphLetterLiaisonModelWorlds

end -- noncomputable section

/-!
MODULE STATUS (W6-G — GL-1 at the model worlds; the third re-fire over W3-J/W4-J).

THE DATUM-LEVEL LIAISON (`GraphLetterHodgeLiaisonAt V D p`: every spine of the
datum, every endomorphism, every rational class of the fiber) is DERIVED at
every model world where the bigrading is constructed:

| World (datum) | Row | Mechanism | Premises |
|---|---|---|---|
| EVERY datum, weight 0 | `liaisonAt_weight_zero` | the weight-0 fiber is `⊤` | NONE |
| ℙⁿ (`projectivePureDatum n`) | `projective_liaison_pureDatum` | purity: the wave-9 pure-`(p,p)` fiber is `⊤` at every weight | NONE |
| ℙⁿ (`ambientGenuineDatum n D`) | `projective_liaison_ambientDatum` | purity at the ambient datum | the carrier `D` only |
| finite-point (`finitePointHodgeData N`) | `finitePoint_liaison` | weight-0 artery + the vanishing engine | NONE |
| twelve-point (`twelvePointHodgeData`) | `twelvePoint_liaison` | weight-0 artery + the vanishing engine | NONE |
| line chart (`lineDatum M ω`) | `lineDatum_liaison` | `⊤` at 0, algebraic at 1 (the point classes generate the fiber and are cycle classes), `⊥` above | NONE |

The graph letters' `HodgeCompatible` at the constructed bigrading is
manufactured at every one of these datums (§2–§4,
`graphRealized_hodgeCompatible_of_liaisonAt`); at ℙⁿ EVERY realized letter is
compatible.  The supply corollaries (§5–§6) ride the rows: the datum-level span
triangle (`fold_mem_supplySpan_of_shiftLetterSupply`), the fused supply with
GL-1 discharged (`fold_mem_supplySpan_of_liaison_and_graphOps`), the
`⊤`-fiber supply (`fold_mem_supplySpan_of_fiber_top`), the dead-weight
receipts, and the per-world fold supplies.

THE CANONICAL RECORD (§7) rides the seam openly: the datum equality
`canonicalGenuineFamilyOf inp V = D` (`canonicalGraphLetterHodgeLiaisonAt_of_datum_eq`),
its wave-11 field-identification constructor (`canonicalGenuineFamilyOf_eq_of_fields`:
`hA`/`hbig`/`hcl`), the `hA`-only vanishing rows at the finite-point and twelve-point
worlds, the `hA`/`hbig`-only purity row at ℙⁿ.  W2-D's `CanonicalGraphShiftLetterSupply`
is manufactured from the operator identities and `canonical_fold_supply_of_shiftLetterSupply`
FIRES at every model world; the `LiveCapacityChart` assembly follows.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms, no
`native_decide`; the expected axiom set of every receipt above is
`[propext, Classical.choice, Quot.sound]` together with the consumed corpus
theorems' own sets.

REGISTRATION NOTE (the push protocol): register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTGraphLetterLiaisonModelWorlds"` to the
roots list at lakefile.toml — the append point follows `"GSTCompositionDFoldGeneralization"]`)
and regenerate the module inventory (scripts/gst-proof/import-map.py) in the
SAME commit.  The import cone adds only registered spine roots; root-to-root
imports, the corpus's own green pattern; the cone carries the `GSTTwelvePoint*`
taint, which is LEGAL for a ROOT and ILLEGAL for a lane-entry import (the T1
strike law).  No cycle, no banned lane wiring.
-/
