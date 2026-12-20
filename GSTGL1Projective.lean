/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# G5-3 — GL-1 (THE GRAPH-LETTER HODGE LIAISON) AT THE PROJECTIVE WORLDS

THE TARGET (SWARM-G5 task G5-3, the named front): **GL-1 at ℙⁿ's positive
weights, the ambient data** — the degree-0-correspondence Hodge law of
W2-D's ledger (`CanonicalGraphLetterHodgeLiaison`,
GSTCanonicalGraphLetterSupply.lean:395-412) instantiated at every ambient
projective world `projectiveWorld n` (GSTProjectiveHodgeBigrading.lean:299)
at every POSITIVE weight, at BOTH ℙⁿ carriers of the constructed data:

* `projectivePureDatum n` — the wave-8/9 analytification with the wave-9
  pure-`(p,p)` bigrading and an inert class slot (the constructed-bigrading
  carrier; built here, the G0-C-carrying twin is `ambientGenuineDatum`);
* `ambientGenuineDatum n D` (GSTG0DebtPn.lean:225) — the AMBIENT DATA: the
  same analytification and bigrading with the `AmbientLinearSubspaceClassData`
  fundamental-class maps in the slot (the G0-C gate's carrier, `D`'s only
  role — GL-1 never reads the class map).

THE STATEMENT FROZEN.  At a datum `D` and weight `p`, the liaison
`GraphLetterHodgeLiaisonAt V D p`: for EVERY geometric cycle-class spine `G`
of `D`, EVERY actual scheme endomorphism `f`, and EVERY rational class
`alpha` of the `(p,p)` fiber, the spine's supplied pushforward operator
(G0-D) sends `alpha` back into the fiber (G0-B).  The premises never mention
a spine — the engines read the fiber's SHAPE — and the conclusion binds
every spine at once.  At the canonical record the same law is W2-D's gate
sliced to one world (`CanonicalGraphLetterHodgeLiaisonAt`,
`Iff.rfl` to the global gate), so a datum-level derivation IS the gate's
instance at that world — nothing weaker.

THE MECHANISM MAP (every row is a corpus-green idiom, receipts in the NOTES):

* POSITIVE WEIGHTS, LIVE OR DEAD (p ≥ 1): the wave-9 purity receipt — the
  pure-`(p,p)` fiber of ℙⁿ is `⊤` at EVERY weight
  (`projectiveHodgeFiber_eq_top`, GSTProjectiveHodgeBigrading.lean:370;
  `ambientGenuineDatum_fiber_eq_top`, GSTG0DebtPn.lean:256) — and a `⊤`
  fiber is preserved by EVERY operator (the purity engine).
* POSITIVE WEIGHTS, DEAD, THE GATED ROUTE (n < p): the G0-B computation
  gate's vanishing row (`AmbientProjectiveCohomologyData.vanishing`) kills
  the degree-`2p` cohomology, and the vanishing engine closes the liaison
  with NO purity input — the world-map row for carriers whose bigrading is
  NOT constructed.
* WEIGHT 0: the generic degree-zero artery
  (`rationalHodgeSubspace_eq_top_of_degree_zero`, GSTFinitePointHodgeData.lean:460)
  — no ℙⁿ input at all.
* THE COMPATIBILITY HARVEST: the liaison manufactures `HodgeCompatible`
  for every graph letter of every spine (`graphRealized`'s operator IS the
  spine pushforward, `rfl`); at ℙⁿ the fiber is `⊤`, so EVERY realized
  letter — graph or not — is compatible and the supply question at ℙⁿ is
  purely operator-theoretic (GL-2's residue).
* THE CONSTRUCTED AMBIENT SPINE (the gates assembled): at
  `theAmbientSpine n D G L` (GSTG0DebtPn.lean:474 — the Gysin/Lefschetz
  gates' spine), the pushforward operator IS the G0-D law-2 gate's operator
  (`rfl`), and every graph letter there is compatible at every positive
  weight — the letters a consumer actually installs at ℙⁿ.
* THE SUPPLY FORMS: at a `⊤` fiber any realized letters whose operators ARE
  the shift letters land the successor fold in the supply span — the
  compatibility gate evaporates, only GL-2's operator identities survive.
* THE CANONICAL RECORD: the transports ride the seam OPENLY — `hA` (the
  G0-A row at the world) and `hbig` (the G0-B row: the record's bigrading
  is the pure one — classical purity, an M1 instance), the class map NEVER
  read.  With the liaison derived, W2-D's `CanonicalGraphShiftLetterSupply`
  is manufactured from the operator identities alone,
  `canonical_fold_supply_of_shiftLetterSupply` FIRES (the C-2(iii) conjunct
  at the record), and the `LiveCapacityChart` assembly follows.

Independence receipt: this module does NOT import the model-worlds monolith
(`GSTGraphLetterLiaisonModelWorlds`) — its ℙⁿ rows are re-derived here from
the deep foundations, so the ℙⁿ front stands on its own cone whatever the
monolith's kernel verdict is.  No `GSTTwelvePoint*`, no `GSTFiniteLine*`
world carriers, no `GSTFinitePoint*` world carriers enter the cone.

Zero placeholder tokens, zero kernel-bridging tactics, zero new axioms, no
decision-procedure bridges.
-/

import GSTCanonicalGraphLetterSupply
import GSTCanonicalGenuineFamily
import GSTCanonicalOrbitLaws
import GSTProjectiveHodgeBigrading
import GSTG0DebtPn
import GSTFinitePointHodgeData
import GSTFiniteLineShiftSupply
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

namespace GSTGL1Projective

/-! ## §0 The datum-level liaison and the sector engines -/

/-- **GL-1 AT A DATUM.**  At the datum `D` and weight `p`: for EVERY geometric
cycle-class spine `G` of `D`, every actual scheme endomorphism `f`, and every
rational class `alpha` of the `(p,p)` fiber, the spine's supplied pushforward
operator (G0-D) sends `alpha` back into the fiber (G0-B).  The premises never
mention a spine — the §0 engines read the fiber's SHAPE alone — and the
conclusion binds every spine at once, so the row is W2-D's sector law at the
datum, whichever spine a consumer installs. -/
def GraphLetterHodgeLiaisonAt (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  ∀ (G : GeometricCycleClassSpine V D) (f : ComplexSchemeEndomorphism V),
    ∀ alpha : RationalSingularCohomology D.analytification (2 * p),
      alpha ∈ rationalHodgeSubspace (D.hodgeBigrading p) →
      (G.pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
        rationalHodgeSubspace (D.hodgeBigrading p)

/-- **THE PURITY ENGINE.**  A `⊤` fiber is preserved by every operator: the
datum-level liaison at `(D, p)` from the fiber alone.  THE positive-weight
mechanism at ℙⁿ — the pure-`(p,p)` fiber is everything at every weight. -/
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

/-- **THE WEIGHT-ZERO ARTERY AT EVERY DATUM — GL-1 AT WEIGHT 0, NO PREMISE.**
For ANY datum the rational Hodge fiber at degree `2·0` is the whole `H⁰`
(`rationalHodgeSubspace_eq_top_of_degree_zero`: the `spans` field over the
singleton index type `Fin (2·0+1)`), and a `⊤` fiber is preserved by every
operator.  The audit-certified row (AUDIT-W4I §2.4), at the datum. -/
theorem liaisonAt_weight_zero (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) : GraphLetterHodgeLiaisonAt V D 0 :=
  liaisonAt_of_fiber_top
    (GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero D)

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
compatibility is membership in the fiber, and the fiber is everything.  At ℙⁿ
this is the whole compatibility story at every weight. -/
theorem hodgeCompatible_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (R : RealizedFiniteClosedCorrespondence V D p)
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤) :
    R.HodgeCompatible := by
  intro alpha
  rw [htop]
  exact Submodule.mem_top

/-- **THE COMPATIBILITY MANUFACTURER.**  The datum-level liaison at `(D, p)`
manufactures the `HodgeCompatible` certificate of every graph letter of EVERY
spine `G` at `D`: the letter's operator IS the spine pushforward (`rfl`, the
`graphRealized` literal), and the sector law is the liaison. -/
theorem graphRealized_hodgeCompatible_of_liaisonAt {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (h : GraphLetterHodgeLiaisonAt V D p) (G : GeometricCycleClassSpine V D)
    (f : ComplexSchemeEndomorphism V) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
  intro alpha
  exact h G f alpha.1 alpha.2

/-! ## §1 The projective rows — GL-1 at ℙⁿ at the positive weights (the purity route) -/

/-- **THE GATE-FREE CONSTRUCTED-BIGRADING CARRIER AT ℙⁿ.**  The wave-8/9
analytification with the wave-9 pure-`(p,p)` bigrading at every weight; the
cycle-class slot is inert (the zero map) because GL-1 never reads it — this
datum carries the CONSTRUCTED BIGRADING, it is not a G0-C claim.  The
G0-C-carrying twin is `ambientGenuineDatum n D` (GSTG0DebtPn §2). -/
@[reducible] noncomputable def projectivePureDatum (n : ℕ) :
    HodgeBigradedBettiData (projectiveWorld n) where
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

/-- Field receipt: the carrier's fiber is `⊤` at every weight (the wave-9
purity receipt at the carrier's own spelling). -/
theorem projectivePureDatum_fiber_eq_top (n : ℕ) (p : ℕ) :
    rationalHodgeSubspace ((projectivePureDatum n).hodgeBigrading p) = ⊤ :=
  projectiveHodgeFiber_eq_top n p

/-- **GL-1 AT ℙⁿ'S POSITIVE WEIGHTS, CONSTRUCTED-BIGRADING FORM — NO GATE.**
The pure-`(p,p)` bigrading has `⊤` fiber at every weight, and a `⊤` fiber is
preserved by every operator: the spine pushforwards preserve the rational
Hodge sectors at `projectiveWorld n` at every positive weight, for every
spine of the constructed datum.  No `AmbientProjectiveCohomologyData` gate
enters: this is a receipt of the CONSTRUCTED bigrading, not of the classical
cohomology computation. -/
theorem projective_liaison_pureDatum_pos (n : ℕ) (q : ℕ) :
    GraphLetterHodgeLiaisonAt (projectiveWorld n) (projectivePureDatum n) (q + 1) :=
  liaisonAt_of_fiber_top (projectivePureDatum_fiber_eq_top n (q + 1))

/-- **GL-1 AT ℙⁿ'S POSITIVE WEIGHTS, AMBIENT-DATA FORM — THE CARRIER ONLY.**
The same row at the AMBIENT DATA `ambientGenuineDatum n D` (the
`AmbientLinearSubspaceClassData` carrier of GSTG0DebtPn §2): its fiber is `⊤`
at every weight (`ambientGenuineDatum_fiber_eq_top`), so the purity engine
fires at the ambient datum's own spelling.  `D` is the G0-C carrier; GL-1
never reads the class map. -/
theorem projective_liaison_ambientDatum_pos (n : ℕ) (q : ℕ)
    (D : AmbientLinearSubspaceClassData) :
    GraphLetterHodgeLiaisonAt (projectiveWorld n) (ambientGenuineDatum n D) (q + 1) :=
  liaisonAt_of_fiber_top (ambientGenuineDatum_fiber_eq_top n D (q + 1))

/-- **GL-1 AT ℙⁿ, CONSTRUCTED-BIGRADING FORM — EVERY WEIGHT.**  Weight 0 is
the generic degree-zero artery (no ℙⁿ input); every positive weight is the
purity engine.  The named front of this strike, assembled. -/
theorem projective_liaison_pureDatum (n : ℕ) (p : ℕ) :
    GraphLetterHodgeLiaisonAt (projectiveWorld n) (projectivePureDatum n) p := by
  rcases p with _ | q
  · exact liaisonAt_weight_zero _ _
  · exact projective_liaison_pureDatum_pos n q

/-- **GL-1 AT ℙⁿ, AMBIENT-DATA FORM — EVERY WEIGHT.**  The ambient twin: the
artery at weight 0, the purity engine at every positive weight, the G0-C
carrier `D` the only premise. -/
theorem projective_liaison_ambientDatum (n : ℕ) (p : ℕ)
    (D : AmbientLinearSubspaceClassData) :
    GraphLetterHodgeLiaisonAt (projectiveWorld n) (ambientGenuineDatum n D) p := by
  rcases p with _ | q
  · exact liaisonAt_weight_zero _ _
  · exact projective_liaison_ambientDatum_pos n q D

/-- **EVERY GRAPH LETTER AT ℙⁿ IS HODGE-COMPATIBLE — CONSTRUCTED-BIGRADING
FORM, POSITIVE WEIGHTS.**  The letter's operator IS the spine pushforward
(`rfl`), and the liaison above manufactures its compatibility certificate. -/
theorem projective_graphLetter_hodgeCompatible_pureDatum_pos (n : ℕ) (q : ℕ)
    (G : GeometricCycleClassSpine (projectiveWorld n) (projectivePureDatum n))
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := q + 1) G f).HodgeCompatible :=
  graphRealized_hodgeCompatible_of_liaisonAt
    (projective_liaison_pureDatum_pos n q) G f

/-- **EVERY GRAPH LETTER AT ℙⁿ IS HODGE-COMPATIBLE — AMBIENT-DATA FORM,
POSITIVE WEIGHTS.** -/
theorem projective_graphLetter_hodgeCompatible_ambientDatum_pos (n : ℕ) (q : ℕ)
    (D : AmbientLinearSubspaceClassData)
    (G : GeometricCycleClassSpine (projectiveWorld n) (ambientGenuineDatum n D))
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := q + 1) G f).HodgeCompatible :=
  graphRealized_hodgeCompatible_of_liaisonAt
    (projective_liaison_ambientDatum_pos n q D) G f

/-- **EVERY LETTER AT ℙⁿ IS HODGE-COMPATIBLE — GRAPH OR NOT.**  At the
constructed datum the fiber is `⊤`, so the compatibility gate evaporates for
EVERY realized closed correspondence; what survives at ℙⁿ is purely the
operator-realization content (GL-2). -/
theorem projective_letter_hodgeCompatible_pureDatum (n : ℕ) (p : ℕ)
    (R : RealizedFiniteClosedCorrespondence (projectiveWorld n) (projectivePureDatum n) p) :
    R.HodgeCompatible :=
  hodgeCompatible_of_fiber_top R (projectivePureDatum_fiber_eq_top n p)

/-- The ambient-data twin: every realized letter at `ambientGenuineDatum n D`
is Hodge-compatible at every weight. -/
theorem projective_letter_hodgeCompatible_ambientDatum (n : ℕ)
    (D : AmbientLinearSubspaceClassData) (p : ℕ)
    (R : RealizedFiniteClosedCorrespondence (projectiveWorld n) (ambientGenuineDatum n D) p) :
    R.HodgeCompatible :=
  hodgeCompatible_of_fiber_top R (ambientGenuineDatum_fiber_eq_top n D p)

/-! ## §2 The vanishing-gate route — the dead positive weights under the G0-B computation gate -/

/-- **GL-1 AT ℙⁿ'S DEAD POSITIVE WEIGHTS FROM THE G0-B GATE ALONE — NO
PURITY.**  Above the cutoff (`n < p`), the computation gate's vanishing row
kills the degree-`2p` cohomology of the wave-8/9 analytification, and the
vanishing engine closes the liaison at the CONSTRUCTED datum — an
alternative mechanism that needs NO bigrading input at all.  This is the
world-map row for carriers whose bigrading is not constructed: the
vanishing alone carries GL-1 there.  Grade of the gate:
classical-unimplemented (`AmbientProjectiveCohomologyData`, GSTG0DebtPn §1). -/
theorem projective_liaison_pureDatum_of_vanishing
    (B : AmbientProjectiveCohomologyData) (n p : Nat) (hp : n < p) :
    GraphLetterHodgeLiaisonAt (projectiveWorld n) (projectivePureDatum n) p := by
  have hsub : Subsingleton
      (RationalSingularCohomology (projectivePureDatum n).analytification (2 * p)) :=
    B.vanishing n p hp
  exact liaisonAt_of_cohomology_subsingleton hsub

/-- The ambient-data twin: the vanishing-gate route at `ambientGenuineDatum
n D` — the dead positive weights closed by the G0-B computation gate alone. -/
theorem projective_liaison_ambientDatum_of_vanishing
    (B : AmbientProjectiveCohomologyData) (n p : Nat) (hp : n < p)
    (D : AmbientLinearSubspaceClassData) :
    GraphLetterHodgeLiaisonAt (projectiveWorld n) (ambientGenuineDatum n D) p := by
  have hsub : Subsingleton
      (RationalSingularCohomology (ambientGenuineDatum n D).analytification (2 * p)) :=
    B.vanishing n p hp
  exact liaisonAt_of_cohomology_subsingleton hsub

/-! ## §3 The constructed ambient spine — the letters a consumer installs at ℙⁿ -/

/-- **THE AMBIENT SPINE'S PUSHPORWARD IS THE GYSIN GATE'S OPERATOR.**  At the
assembled spine `theAmbientSpine n D G L` (the G0-D gates' spine,
GSTG0DebtPn.lean:474-485), the supplied pushforward operator of the spine
interface IS the G0-D law-2 gate's cohomological operator — definitional
(the `ambient_pushforward_naturality` literal, :408-413).  The graph letters
a consumer builds from THIS spine carry exactly the gate's operators. -/
theorem ambientSpine_pushforward (n : Nat) (D : AmbientLinearSubspaceClassData)
    (G : AmbientGysinData D) (L : AmbientLefschetzData D) (p : Nat)
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    ((theAmbientSpine n D G L).pushforward_naturality p f.hom).cohomologyPushforward =
      G.cohomologyPushforward n p f.hom :=
  rfl

/-- **EVERY GRAPH LETTER OF THE CONSTRUCTED AMBIENT SPINE IS HODGE-COMPATIBLE
AT EVERY POSITIVE WEIGHT.**  The spine a consumer actually installs at ℙⁿ
(the Gysin/Lefschetz gates assembled): its graph letters' compatibility is
manufactured by the ambient-data liaison — no gate, no identification, the
purity engine alone. -/
theorem ambientSpine_graphLetter_hodgeCompatible_pos (n : Nat) (q : Nat)
    (D : AmbientLinearSubspaceClassData)
    (G : AmbientGysinData D) (L : AmbientLefschetzData D)
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := q + 1)
      (theAmbientSpine n D G L) f).HodgeCompatible :=
  graphRealized_hodgeCompatible_of_liaisonAt
    (projective_liaison_ambientDatum_pos n q D) (theAmbientSpine n D G L) f

/-- The every-weight form: the constructed ambient spine's graph letters are
compatible at weight 0 too (the artery). -/
theorem ambientSpine_graphLetter_hodgeCompatible (n : Nat) (p : Nat)
    (D : AmbientLinearSubspaceClassData)
    (G : AmbientGysinData D) (L : AmbientLefschetzData D)
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p)
      (theAmbientSpine n D G L) f).HodgeCompatible :=
  graphRealized_hodgeCompatible_of_liaisonAt
    (projective_liaison_ambientDatum n p D) (theAmbientSpine n D G L) f

/-! ## §4 The supply forms at ℙⁿ — the compatibility gate evaporates -/

/-- **GL-2 AT A DATUM.**  Every shift letter `E_{j+1,j}` of the chart basis of
the datum's fiber is the Hodge operator of a Hodge-compatible realized closed
correspondence of the datum — the datum-level spelling of W2-D's
`CanonicalShiftLetterSupply`.  (Lane receipt: the letter CONSTRUCTION is the
GL-2/S1-B2 lane's business; this section consumes operator identities and
discharges only the compatibility face.) -/
def DatumShiftLetterSupply (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (p n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)) : Prop :=
  ∀ j : Fin n, ∃ R : RealizedFiniteClosedCorrespondence V D p, ∃ hR : R.HodgeCompatible,
    R.hodgeOperator hR = GSTFiniteLineShiftSupply.shiftLetter b j

/-- **THE SPAN TRIANGLE AT A DATUM.**  From the datum-level shift-letter supply
(GL-2) the successor fold of the chart basis lies in the datum's supply span —
the W2-D `canonical_fold_supply_of_shiftLetterSupply` mechanism at a datum:
the fold is the sum of the shift letters (`fold_eq_sum_shiftLetter`), each
shift letter is a supplied letter operator (`SupplySpan_of_letter`), and the
span closes under sums (`fold_mem_of_shift_letters`). -/
theorem fold_mem_supplySpan_of_shiftLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hletters : DatumShiftLetterSupply V D p n b) :
    successorFold n b b.coord ∈ SupplySpan V D p := by
  have hmem : ∀ j : Fin n, GSTFiniteLineShiftSupply.shiftLetter b j ∈ SupplySpan V D p :=
    fun j => SupplySpan_of_letter V D p (hletters j)
  exact GSTFiniteLineShiftSupply.fold_mem_of_shift_letters b (SupplySpan V D p)
    (fun j => GSTFiniteLineShiftSupply.shiftLetter b j) hmem (fun j => rfl)

/-- **THE `⊤`-FIBER SUPPLY — THE COMPATIBILITY GATE EVAPORATES.**  At a `⊤`
fiber every realized letter is Hodge-compatible (`hodgeCompatible_of_fiber_top`),
so the supply needs ONLY the operator identities: any realized letters whose
operators ARE the shift letters form a datum-level shift-letter supply.  This
is the ℙⁿ form of the compatibility face. -/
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
  fold_mem_supplySpan_of_shiftLetterSupply V D p n b
    (shiftLetterSupply_of_fiber_top htop R hop)

/-- **THE FOLD SUPPLY AT ℙⁿ, CONSTRUCTED-BIGRADING FORM — ANY LETTERS.**  At
the constructed datum every realized letter is compatible at every weight, so
ANY realized letters with the shift-letter operators land the fold in the
supply span.  The weapon's exact span spelling is definitionally the same
submodule (`SupplySpan` IS `Submodule.span ℚ (Set.range …)`,
GSTQuadricSupplyDischarge.lean:44-48). -/
theorem projective_fold_supply_pureDatum_of_letters (n : ℕ) (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (projectivePureDatum n) p))
    (R : Fin k → RealizedFiniteClosedCorrespondence (projectiveWorld n) (projectivePureDatum n) p)
    (hop : ∀ j : Fin k, (R j).hodgeOperator
      (projective_letter_hodgeCompatible_pureDatum n p (R j)) =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈ SupplySpan (projectiveWorld n) (projectivePureDatum n) p :=
  fold_mem_supplySpan_of_fiber_top (projectivePureDatum_fiber_eq_top n p) R hop

/-- **THE FOLD SUPPLY AT ℙⁿ, AMBIENT-DATA FORM — ANY LETTERS.**  The ambient
twin: at `ambientGenuineDatum n D` every realized letter is compatible at
every weight (the G0-C carrier `D` is never read by the compatibility face),
so any realized letters with the shift-letter operators land the fold. -/
theorem projective_fold_supply_ambientDatum_of_letters (n : ℕ) (p k : Nat)
    (D : AmbientLinearSubspaceClassData)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (ambientGenuineDatum n D) p))
    (R : Fin k → RealizedFiniteClosedCorrespondence (projectiveWorld n) (ambientGenuineDatum n D) p)
    (hop : ∀ j : Fin k, (R j).hodgeOperator
      (projective_letter_hodgeCompatible_ambientDatum n D p (R j)) =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈ SupplySpan (projectiveWorld n) (ambientGenuineDatum n D) p :=
  fold_mem_supplySpan_of_fiber_top (ambientGenuineDatum_fiber_eq_top n D p) R hop

/-! ## §5 The canonical record at ℙⁿ — the seam carried openly (`hA`/`hbig`) -/

/-- **W2-D's GATE, SLICED TO ONE WORLD AND WEIGHT.**  `CanonicalGraphLetterHodgeLiaison
inp` is EXACTLY this predicate at every world and weight, so a per-world
derivation is a per-world instance of the gate — nothing weaker. -/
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
    GSTCanonicalGraphLetterSupply.CanonicalGraphLetterHodgeLiaison inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        CanonicalGraphLetterHodgeLiaisonAt inp V p :=
  Iff.rfl

/-- **THE RECORD INSTANTIATES ITS OWN DATUM'S LIAISON.**  The canonical
family's datum at `V` is assembled from the record's three fields by `rfl`
(`canonicalGenuineFamilyOf`/`canonicalGenuineHodgeDataOf`), and the record's
spine field is a spine of that datum — so the datum-level liaison at the
family's datum is the record-level law at `inp`, definitionally. -/
theorem canonical_liaisonAt_of_datum (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (h : GraphLetterHodgeLiaisonAt V (canonicalGenuineFamilyOf inp V) p) :
    CanonicalGraphLetterHodgeLiaisonAt inp V p := by
  intro f alpha halpha
  exact h (inp.spine V) f alpha halpha

/-- **THE DATUM-EQUALITY TRANSPORT.**  If the canonical family's datum at `V`
IS the datum `D` (an equality of datums), the datum-level liaison at `D` is
W2-D's gate at `(inp, V, p)`: the record's spine field is a spine of the
identified datum and the fibers coincide.  This is the seam the canonical
rows ride — a datum equality, named as such. -/
theorem canonicalGraphLetterHodgeLiaisonAt_of_datum_eq (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p : Nat)
    (hD : canonicalGenuineFamilyOf inp V = D) (h : GraphLetterHodgeLiaisonAt V D p) :
    CanonicalGraphLetterHodgeLiaisonAt inp V p := by
  subst hD
  exact canonical_liaisonAt_of_datum inp V p h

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
  have h2 : GSTCanonicalOrbitLaws.hodgeBigradingAlong
      (⟨A, bigD, clD⟩ : HodgeBigradedBettiData V) (Eq.refl A) p = bigD p :=
    GSTCanonicalOrbitLaws.hodgeBigradingAlong_rfl _ p
  rw [← h2]
  rfl

/-- **THE CANONICAL LIAISON FROM A PURE IDENTIFICATION — NO CLASS-MAP
PREMISE.**  If the datum `D` has `⊤` fibers at every weight and the record's
analytification and bigrading at `V` are `D`'s (the Along-transported field
equations), the record's own fiber at `V` is `⊤` at every weight and the
purity engine fires.  GL-1 does not read the class map, so `hcl` is never
consumed — the ℙⁿ canonical row rides `hA` and `hbig` ALONE. -/
theorem canonical_liaisonAt_of_pureIdentification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V) (p : Nat)
    (hpure : ∀ q : Nat, rationalHodgeSubspace (D.hodgeBigrading q) = ⊤)
    (hA : inp.analytification V = D.analytification)
    (hbig : ∀ q : Nat, inp.hodgeBigrading V q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA q) :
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

/-- **GL-1 AT ℙⁿ, CANONICAL FORM — `hA` AND `hbig` ALONE, EVERY WEIGHT.**
Under the analytification identification (the G0-A row at the world) and the
Along-transported bigrading identification with the constructed pure datum,
GL-1 holds at the canonical datum at every weight; the class map is never
read.  The `hbig` premise is the G0-B row at ℙⁿ — the true bigrading of
projective space IS the pure-`(p,p)` one (classical purity, the wave-9
constructed row) — an M1 instance, carried openly: a TRANSPORT of §1's
datum row, not a Hodge-content win at the record. -/
theorem canonical_projective_liaison (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p : ℕ) : CanonicalGraphLetterHodgeLiaisonAt inp (projectiveWorld n) p :=
  canonical_liaisonAt_of_pureIdentification inp (projectiveWorld n) (projectivePureDatum n) p
    (fun q => projectivePureDatum_fiber_eq_top n q) hA hbig

/-- **GL-1 AT ℙⁿ, CANONICAL FORM AT THE AMBIENT DATA.**  The same row with
the ambient data `ambientGenuineDatum n D` as the identified datum (its fiber
is `⊤` at every weight; the class map is still never read — `D`'s
fundamental classes never enter). -/
theorem canonical_projective_liaison_ambientDatum (n : ℕ) (inp : ClassicalG0Inputs)
    (D : AmbientLinearSubspaceClassData)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (ambientGenuineDatum n D) hA q)
    (p : ℕ) : CanonicalGraphLetterHodgeLiaisonAt inp (projectiveWorld n) p :=
  canonical_liaisonAt_of_pureIdentification inp (projectiveWorld n) (ambientGenuineDatum n D) p
    (fun q => ambientGenuineDatum_fiber_eq_top n D q) hA hbig

/-- **GL-1 AT ℙⁿ'S POSITIVE WEIGHTS, CANONICAL FORM.**  The named front's
record-level spelling: the positive-weight rows of the two transports, on
their own. -/
theorem canonical_projective_liaison_pos (n : ℕ) (q : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ w : ℕ, inp.hodgeBigrading (projectiveWorld n) w =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA w) :
    CanonicalGraphLetterHodgeLiaisonAt inp (projectiveWorld n) (q + 1) :=
  canonical_projective_liaison n inp hA hbig (q + 1)

/-- The positive-weight ambient-data twin. -/
theorem canonical_projective_liaison_ambientDatum_pos (n : ℕ) (q : ℕ)
    (inp : ClassicalG0Inputs) (D : AmbientLinearSubspaceClassData)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ w : ℕ, inp.hodgeBigrading (projectiveWorld n) w =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (ambientGenuineDatum n D) hA w) :
    CanonicalGraphLetterHodgeLiaisonAt inp (projectiveWorld n) (q + 1) :=
  canonical_projective_liaison_ambientDatum n inp D hA hbig (q + 1)

/-- **EVERY CANONICAL GRAPH LETTER AT ℙⁿ IS HODGE-COMPATIBLE —
`hA`/`hbig`.**  W2-D's compatibility reduction consumes the transported
liaison: the record's own letters at the ambient projective world. -/
theorem canonical_projective_graphLetter_hodgeCompatible (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p : ℕ) (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (canonicalGraphLetter inp (projectiveWorld n) f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp (projectiveWorld n) p f
    (canonical_projective_liaison n inp hA hbig p f)

/-- **THE AMBIENT-DATA TWIN.**  The same compatibility row with
`ambientGenuineDatum n D` as the identified datum — the G0-C carrier is
again never read by the compatibility face. -/
theorem canonical_projective_graphLetter_hodgeCompatible_ambientDatum (n : ℕ)
    (inp : ClassicalG0Inputs) (D : AmbientLinearSubspaceClassData)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (ambientGenuineDatum n D) hA q)
    (p : ℕ) (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (canonicalGraphLetter inp (projectiveWorld n) f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp (projectiveWorld n) p f
    (canonical_projective_liaison_ambientDatum n inp D hA hbig p f)

/-- **GL-2 (GRAPH FORM) MANUFACTURED AT ℙⁿ — GL-1 DISCHARGED.**  Under the
`hA`/`hbig` seam, W2-D's `CanonicalGraphShiftLetterSupply` holds at every
chart of every ambient projective world: the liaison manufactures every
letter's compatibility certificate, the operator identities pin the
operators.  The GL-1 hypothesis of W2-D's
`canonical_fold_supply_of_liaison_and_graphShifts` is GONE at ℙⁿ — only
GL-2's operator content survives. -/
theorem canonical_projective_graphShiftLetterSupply (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) p))
    (f : Fin k → ComplexSchemeEndomorphism (projectiveWorld n))
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp (projectiveWorld n) (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp (projectiveWorld n) (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    CanonicalGraphShiftLetterSupply inp (projectiveWorld n) p k b :=
  fun j => ⟨f j,
    canonical_projective_graphLetter_hodgeCompatible n inp hA hbig p (f j),
    hop j _⟩

/-- **THE C-2(iii) CONJUNCT AT THE RECORD AT ℙⁿ.**  W2-D's
`canonical_fold_supply_of_shiftLetterSupply` fires on the manufactured
supply: the successor fold of the chart basis of the canonical fiber lies in
the weapon's exact supply span at every ambient projective world.  The
surviving hypotheses are the seam (`hA`/`hbig`) and the operator identities
(GL-2). -/
theorem canonical_projective_fold_supply (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) p))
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
      (canonical_projective_graphShiftLetterSupply n inp hA hbig p k b f hop))

/-- **THE CHART ASSEMBLY AT THE RECORD AT ℙⁿ.**  W2-D's
`canonical_liveCapacityChart_of_shiftLetterSupply` fires at the ambient
projective worlds: rows (i) the return law and (ii) the capacity count are
consumed as premises, row (iii) the supply is manufactured from the
transported liaison and the operator identities.  The full `LiveCapacityChart`
at every ambient projective world under the seam. -/
theorem canonical_projective_liveCapacityChart (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q)
    (p k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) p))
    (f : Fin k → ComplexSchemeEndomorphism (projectiveWorld n))
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp (projectiveWorld n) (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp (projectiveWorld n) (f j) p).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) p))
    (hdesc : ∀ x : ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) p,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) p)
    (hcap : 3 ^ k <
      Nat.card (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U)) :
    LiveCapacityChart (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  canonical_liveCapacityChart_of_shiftLetterSupply inp (projectiveWorld n) p k b
    S J U hdesc hcap
    (canonicalGraphShiftLetterSupply_imp inp (projectiveWorld n) p k b
      (canonical_projective_graphShiftLetterSupply n inp hA hbig p k b f hop))

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check GraphLetterHodgeLiaisonAt
#check liaisonAt_of_fiber_top
#check liaisonAt_of_fiber_bot
#check liaisonAt_weight_zero
#check fiber_subsingleton_of_cohomology_subsingleton
#check fiber_eq_bot_of_fiber_subsingleton
#check liaisonAt_of_fiber_subsingleton
#check liaisonAt_of_cohomology_subsingleton
#check hodgeCompatible_of_fiber_top
#check graphRealized_hodgeCompatible_of_liaisonAt
#check projectivePureDatum
#check projectivePureDatum_analytification
#check projectivePureDatum_hodgeBigrading
#check projectivePureDatum_fiber_eq_top
#check projective_liaison_pureDatum_pos
#check projective_liaison_ambientDatum_pos
#check projective_liaison_pureDatum
#check projective_liaison_ambientDatum
#check projective_graphLetter_hodgeCompatible_pureDatum_pos
#check projective_graphLetter_hodgeCompatible_ambientDatum_pos
#check projective_letter_hodgeCompatible_pureDatum
#check projective_letter_hodgeCompatible_ambientDatum
#check projective_liaison_pureDatum_of_vanishing
#check projective_liaison_ambientDatum_of_vanishing
#check ambientSpine_pushforward
#check ambientSpine_graphLetter_hodgeCompatible_pos
#check ambientSpine_graphLetter_hodgeCompatible
#check DatumShiftLetterSupply
#check fold_mem_supplySpan_of_shiftLetterSupply
#check shiftLetterSupply_of_fiber_top
#check fold_mem_supplySpan_of_fiber_top
#check projective_fold_supply_pureDatum_of_letters
#check projective_fold_supply_ambientDatum_of_letters
#check CanonicalGraphLetterHodgeLiaisonAt
#check canonicalGraphLetterHodgeLiaison_iff
#check canonical_liaisonAt_of_datum
#check canonicalGraphLetterHodgeLiaisonAt_of_datum_eq
#check canonical_liaisonAt_of_pureIdentification
#check canonical_projective_liaison
#check canonical_projective_liaison_ambientDatum
#check canonical_projective_liaison_pos
#check canonical_projective_liaison_ambientDatum_pos
#check canonical_projective_graphLetter_hodgeCompatible
#check canonical_projective_graphLetter_hodgeCompatible_ambientDatum
#check canonical_projective_graphShiftLetterSupply
#check canonical_projective_fold_supply
#check canonical_projective_liveCapacityChart

#print axioms liaisonAt_of_fiber_top
#print axioms liaisonAt_of_fiber_bot
#print axioms liaisonAt_weight_zero
#print axioms fiber_subsingleton_of_cohomology_subsingleton
#print axioms fiber_eq_bot_of_fiber_subsingleton
#print axioms liaisonAt_of_fiber_subsingleton
#print axioms liaisonAt_of_cohomology_subsingleton
#print axioms hodgeCompatible_of_fiber_top
#print axioms graphRealized_hodgeCompatible_of_liaisonAt
#print axioms projectivePureDatum_analytification
#print axioms projectivePureDatum_hodgeBigrading
#print axioms projectivePureDatum_fiber_eq_top
#print axioms projective_liaison_pureDatum_pos
#print axioms projective_liaison_ambientDatum_pos
#print axioms projective_liaison_pureDatum
#print axioms projective_liaison_ambientDatum
#print axioms projective_graphLetter_hodgeCompatible_pureDatum_pos
#print axioms projective_graphLetter_hodgeCompatible_ambientDatum_pos
#print axioms projective_letter_hodgeCompatible_pureDatum
#print axioms projective_letter_hodgeCompatible_ambientDatum
#print axioms projective_liaison_pureDatum_of_vanishing
#print axioms projective_liaison_ambientDatum_of_vanishing
#print axioms ambientSpine_pushforward
#print axioms ambientSpine_graphLetter_hodgeCompatible_pos
#print axioms ambientSpine_graphLetter_hodgeCompatible
#print axioms fold_mem_supplySpan_of_shiftLetterSupply
#print axioms shiftLetterSupply_of_fiber_top
#print axioms fold_mem_supplySpan_of_fiber_top
#print axioms projective_fold_supply_pureDatum_of_letters
#print axioms projective_fold_supply_ambientDatum_of_letters
#print axioms canonicalGraphLetterHodgeLiaison_iff
#print axioms canonical_liaisonAt_of_datum
#print axioms canonicalGraphLetterHodgeLiaisonAt_of_datum_eq
#print axioms canonical_liaisonAt_of_pureIdentification
#print axioms canonical_projective_liaison
#print axioms canonical_projective_liaison_ambientDatum
#print axioms canonical_projective_liaison_pos
#print axioms canonical_projective_liaison_ambientDatum_pos
#print axioms canonical_projective_graphLetter_hodgeCompatible
#print axioms canonical_projective_graphLetter_hodgeCompatible_ambientDatum
#print axioms canonical_projective_graphShiftLetterSupply
#print axioms canonical_projective_fold_supply
#print axioms canonical_projective_liveCapacityChart

end GSTGL1Projective

end -- noncomputable section

/-!
MODULE STATUS (G5-3 — GL-1 at the projective worlds, the positive weights, the
ambient data).

THE DATUM-LEVEL LIAISON is DERIVED at both ℙⁿ carriers of the constructed
data, with the carrier `D : AmbientLinearSubspaceClassData` the only premise
of the ambient rows and NO gate, NO identification anywhere in the datum
section:

| Row | Weights | Mechanism | Premises |
|---|---|---|---|
| `projective_liaison_pureDatum_pos` | `p ≥ 1` | purity: the wave-9 pure-`(p,p)` fiber is `⊤` at every weight | NONE |
| `projective_liaison_ambientDatum_pos` | `p ≥ 1` | purity at the ambient data | the carrier `D` only |
| `projective_liaison_pureDatum` / `_ambientDatum` | all | weight-0 artery + purity | as above |
| `projective_liaison_pureDatum_of_vanishing` / `_ambientDatum` | `n < p` | the G0-B computation gate's vanishing row + the vanishing engine (NO purity input) | the gate `B` |
| `ambientSpine_graphLetter_hodgeCompatible(_pos)` | all / `p ≥ 1` | the purity engine at the CONSTRUCTED ambient spine (`theAmbientSpine`) | the gates' carriers `D G L` |

The compatibility harvest: every graph letter of every spine at both datums
is `HodgeCompatible` (the liaison manufactures the certificate); at ℙⁿ EVERY
realized letter — graph or not — is compatible, so the supply question at ℙⁿ
is purely operator-theoretic (GL-2's residue).  The supply forms (§4) land
the fold from the operator identities alone.

THE CANONICAL RECORD (§5) rides the seam openly: `hA` (the G0-A row at the
world) and `hbig` (the G0-B row — the true bigrading of projective space IS
the pure-`(p,p)` one, classical purity, an M1 instance), the class map NEVER
read.  These rows are TRANSPORTS of §1's datum rows, not Hodge-content wins
at the record.  With the liaison transported, W2-D's
`CanonicalGraphShiftLetterSupply` is manufactured from the operator
identities alone, `canonical_fold_supply_of_shiftLetterSupply` FIRES (the
C-2(iii) conjunct at the record at ℙⁿ), and the `LiveCapacityChart` assembly
follows.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms, no
`native_decide`; the expected axiom set of every receipt above is
`[propext, Classical.choice, Quot.sound]` together with the consumed corpus
theorems' own sets.

REGISTRATION NOTE (the push protocol — the integrator's): register as a NEW
ROOT of `GSTHodgeProofSpineLib` (append `"GSTGL1Projective"` to the roots
list at lakefile.toml, after `"GSTGraphLetterLiaisonModelWorlds"`) and in
`GSTSourceConstructionLib` roots, add `'GSTGL1Projective.lean'` to the
`gst-source-construction.yml` trigger list, `git add` the module BEFORE the
inventory regen, regenerate
(`python3 scripts/gst-proof/import-map.py --format inventory > research/proof-assembly/module-inventory.md`),
run the no-arg gate (exit 0), ONE commit, ONE push.  The import cone adds
only registered spine roots (GSTCanonicalGraphLetterSupply's cone +
GSTCanonicalOrbitLaws + GSTProjectiveHodgeBigrading + GSTG0DebtPn +
GSTFinitePointHodgeData + GSTFiniteLineShiftSupply + GSTQuadricSupplyDischarge);
NO `GSTTwelvePoint*` taint, NO model-world monolith import — this module's
ℙⁿ rows stand on their own cone whatever the monolith's kernel verdict is.
No cycle, no banned lane wiring.
-/
