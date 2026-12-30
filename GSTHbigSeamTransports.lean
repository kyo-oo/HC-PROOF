import Mathlib
import GSTCanonicalOrbitLaws
import GSTG0IdentificationSeam
import GSTGraphLetterLiaisonModelWorlds
import GSTProjectiveHodgeBigrading
import GSTG0DebtPn
import GSTFiniteLineChartBasis
import GSTFiniteLineGeneralMLaw
import GSTFiniteLinePointsGateDischarge
import GSTPositiveDimensionalLiveCoreKit
import GSTFinitePointCohomology
import GSTFinitePointHodgeData
import GSTFinitePointWorldCarrier
import GSTFinitePointAnalytification
import GSTTwelvePointCohomology
import GSTTwelvePointHodgeData
import GSTTwelvePointWorldCarrier
import GSTTwelvePointAnalytification

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-C07 — THE HBIG SEAM TRANSPORTS KILLED AT THE MODEL WORLDS

**Strike R6-C07 of the wave-26 swarm (the M1 row, TODO-MASTER `C07`:
"hbig seam transports (FL-PURITY/FL-H2/FL-VANISH at the model worlds)").**

THE TARGET.  The W2-J seam module `GSTG0IdentificationSeam` decomposed the
packaging gate
`hbig : ∀ p, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p`
into exactly three named non-target-shaped classical gates — FL-PURITY (the
record's `(p,p)`-purity), FL-H2 (the honest fiber is everything), FL-VANISH
(the record's analytification's `H^{2p}`-vanishing at the dead weights) —
and the liaison module `GSTGraphLetterLiaisonModelWorlds` (522742c) then
carried that gate OPENLY at the canonical record: `canonical_projective_liaison`
consumes `hbig` at ℙⁿ, `canonical_line_liaison` consumes `hbig`/`hcl` at the
finite-line world, and the audit's standing order (AUDIT-W1G R2, AUDIT-W2I
R6) stamps every such consumption "an M1 instance — a transport, not a
Hodge-content win".  This module DISCHARGES those transports at the model
worlds.  The three faces, killed one by one:

## FL-PURITY — KILLED FROM THE CONSTRUCTED PURITY ROWS

The pure-`(p,p)` identification is the record's field equation in its
TRANSPORT-FREE form: the record's weight-`p` bigrading IS the wave-9
constructed pure row `purePPBigrading` of the record's OWN analytification's
degree-`2p` cohomology (`FL_PURITY_of_purePPIdentification`'s `hid`
premise — type-correct at every world, no Along-cast, an `rfl`-receipt at
the model-assembled record of the C05 front).  From it the FL-PURITY face
is a THEOREM — `(inp.hodgeBigrading V p).ppComponent = ⊤` by
`purePPBigrading_ppComponent` (`GSTProjectiveHodgeBigrading.lean:144`), the
constructed purity row the corpus already owns.  At ℙⁿ the honest datum's
own purity face is UNCONDITIONAL (`projectivePureDatum_FL_PURITY`), so the
whole `hbig` gate at ℙⁿ is a theorem of `hA` + the identification ALONE at
EVERY weight — NO vanishing face, NO fiber-span face
(`projective_hbig_of_purePPIdentification`); the purity rigidity
(`hbig_of_pure_at_any_world`, W2-J:304) carries every weight.  THE ℙⁿ SEAM
CLOSES (`canonical_projective_liaison_of_purePPIdentification`): the
liaison's carried premise is now a named-input theorem.

## FL-H2 — THE HONEST FIBER FACE, CONSTRUCTED WHERE THE CORPUS CONSTRUCTS IT

At ℙⁿ the FL-H2 analogue is CLOSED UNCONDITIONALLY at every weight: the
fiber of the Along-cast bigrading is `⊤`
(`projective_FL_H2_of_cast`, through the melt blade §0 +
`rationalHodgeSubspace_of_top`) — the wave-9 purity receipt
`projectiveHodgeFiber_eq_top` read through the cast.  At the finite-line
world the honest fiber is the point-class span (the W2-J receipt
`finiteLine_honestFiber_eq_span`), and THE COLLAPSE ROW kills FL-PURITY
there: at the assembled record — the record whose weight-`1` field IS the
honest span bigrading at the record's own analytification (`hid1`) —
FL-PURITY is DERIVED from FL-H2 (`line_FL_PURITY_of_FL_H2_assembled`): the
honest fiber receipt hands FL-H2's `⊤` to the record's own fiber (the span
identification + `rationalHodgeSubspace_span_eq`), and W2-J's
fiber-detects-purity converse closes the purity face.  The weight-`1`
`hbig` face is then a theorem of `hA + hid1 + FL-H2`
(`line_hbig_one_of_assembly`), and the FULL line-world `hbig` is a theorem
of the assembly + FL-H2 + FL-VANISH (`line_hbig_of_assembly`) — FL-PURITY
is GONE as a gate at the model worlds: the three FL gates are TWO.

## FL-VANISH — CONSTRUCTED AT THE DISCRETE MODEL WORLDS

The vanishing face is a RECEIPT at the finite-point and twelve-point
worlds: `finitePointCohomology_subsingleton`
(`GSTFinitePointCohomology.lean:607`) and `twelvePointCohomology_subsingleton`
(`GSTTwelvePointCohomology.lean:539`) construct the positive-degree
vanishing, so the ENTIRE `hbig` gate at those worlds is a theorem of the
analytification identification ALONE
(`finitePoint_FL_VANISH`/`finitePoint_hbig`,
`twelvePoint_FL_VANISH`/`twelvePoint_hbig`, the honest-datum twins included).
At ℙⁿ above the cutoff the vanishing face is the NAMED ambient gate
(`AmbientProjectiveCohomologyData.vanishing`, `GSTG0DebtPn.lean:170`) —
the FL-shape composite `projective_hbig_of_cutoffGates` records that
residue exactly (purity below the cutoff derived from the identification,
the ambient gate above).  At the finite-line world the GROUP-level
vanishing `H^{2p}(sphereUnionSpace M) = 0` (`p ≥ 2`) remains the named
classical core (W2-J's ledger, unchanged) — consumed here as the honest
premise `hvan`, never assumed away.

## THE PAYOFF — THE LIAISON'S CARRIED SEAM CLOSES

`canonical_line_liaison_of_assembly`: at the finite-line world, from the
assembly receipts (`hA`, `hid1`) + FL-H2 + FL-VANISH + the cycle-class
identification `hcl`, the liaison's canonical row fires — the carried
`hbig` premise is now a THEOREM (`line_hbig_of_assembly`), and the graph
letters of the canonical datum at the line world are Hodge-compatible at
every weight under exactly the named surviving gates.  With the C05 record
assembly (whose receipts are `rfl` at the assembled record) the surviving
classical content at the model worlds is: FL-H2 (the `M` honest point
classes span `H²`), the line-world group vanishing, the ambient vanishing
above the ℙⁿ cutoff, and `hcl` (the C01/C05 fundamental-class front) —
every one NAMED, ROUTED, never restated as a target.

## THE ALONG-CAST MELT KIT (§0, the transport mechanism)

`hodgeBigradingAlong_melt` (the W6-G private melt, verbatim twin) and
`ppComponent_hodgeBigradingAlong_of_pure` (the purity-through-the-cast
blade): the wave-11 cases-defined casts iota-melt through proof
irrelevance — the corpus's own two-layer transport discipline
(`canonical_orbitLaw_of_identification`, `GSTCanonicalOrbitLaws.lean:196`).

## HONESTY LEDGER

Identification layer only: NO new geometry, NO new cohomology computed, NO
capacity content, NO surjectivity statement, NO claim that any named
classical gate is discharged, NO restatement of a landed theorem under a
new name.  Every theorem either (i) proves a field identification from
named non-target-shaped hypotheses, or (ii) is a one-line composition of
corpus rows (the W2-J rigidity rows, the W2-J finite-line receipts, the
liaison's canonical rows, the constructed purity rows, the discrete
cohomology vanishings).  ZERO `sorry`, ZERO `admit`, ZERO new axioms,
ZERO `native_decide`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectiveHodgeBigrading
open GSTG0DebtPn
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTG0IdentificationSeam
open GSTGraphLetterLiaisonModelWorlds
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification

namespace GSTHbigSeamTransports

/-! ## §0 The Along-cast melt kit (the wave-11 transport discipline) -/

/-- The Module-structure bridge at the raw-space family (the wave-57
discipline, verbatim from `GSTFiniteLineChartBasis.lean:120-123` — the
abbreviation `RationalSingularCohomology` is definitionally the raw
`singularCohomologyOf` family; the high-priority local bridge keeps instance
synthesis out of the homological machinery). -/
local instance (priority := high) instHModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

/-- The AddCommGroup-structure bridge, same discipline
(`GSTFiniteLineChartBasis.lean:126-129`). -/
local instance (priority := high) instHAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-- **THE REFLEXIVE ALONG-CAST MELT (bigrading).**  At a reflexive
identification the cases-defined transport `hodgeBigradingAlong`
(`GSTCanonicalOrbitLaws.lean:123-131`) IS the datum's own field function —
the wave-11 melt: the `Eq.refl` instance closes by
`hodgeBigradingAlong_rfl` (`:149-152`), the arbitrary proof of the same
reflexive equation melts to it through proof irrelevance.  The verbatim
twin of the landed W6-G private melt
(`GSTGraphLetterLiaisonModelWorlds.lean:811-822`). -/
private theorem hodgeBigradingAlong_melt {V : SmoothProjectiveComplexScheme}
    (A : AnalytificationData V)
    (bigD : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (clD : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p))
    (hA : A = A) (p : Nat) :
    GSTCanonicalOrbitLaws.hodgeBigradingAlong
      (⟨A, bigD, clD⟩ : HodgeBigradedBettiData V) hA p =
      bigD p := by
  have h2 : GSTCanonicalOrbitLaws.hodgeBigradingAlong
      (⟨A, bigD, clD⟩ : HodgeBigradedBettiData V) (Eq.refl A) p = bigD p :=
    GSTCanonicalOrbitLaws.hodgeBigradingAlong_rfl _ p
  rw [← h2]


/-- **PURITY TRANSPORTS ALONG THE ALONG-CAST.**  The `(p,p)`-component of
the transported bigrading reflects the datum's own purity: destruct the
datum, substitute the analytification equation at the variable, melt the
cast to the field function (§0), close on the field's purity.  Stated at
ONE carrier — the form W2-J's `hbig_of_pure_at_any_world` consumes as its
`h₂` — never as a cross-carrier equation. -/
theorem ppComponent_hodgeBigradingAlong_of_pure
    {V : SmoothProjectiveComplexScheme}
    {A : AnalytificationData V}
    (D : HodgeBigradedBettiData V)
    (hA : A = D.analytification) (p : ℕ)
    (hDpure : (D.hodgeBigrading p).ppComponent = ⊤) :
    (GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA p).ppComponent = ⊤ := by
  obtain ⟨A', bigD, clD⟩ := D
  have hA' : A = A' := hA
  subst hA'
  rw [hodgeBigradingAlong_melt _ _ _ hA p]
  exact hDpure

/-! ## §1 FL-PURITY at the model worlds — the pure-(p,p) identification from
the constructed purity rows -/

/-- **FL-PURITY, KILLED BY THE PURE-(p,p) IDENTIFICATION.**  If the input
record's weight-`p` bigrading IS the wave-9 constructed pure row of its own
analytification's degree-`2p` cohomology — the transport-free field
equation, an `rfl`-receipt at the model-assembled record — then the
FL-PURITY face of the W2-J decomposition is a THEOREM: the constructed
purity row's `(p,p)`-component is `⊤` by construction
(`purePPBigrading_ppComponent`, `GSTProjectiveHodgeBigrading.lean:144-149`).
The gate W2-J had to NAME at an arbitrary record is DERIVED at every world
where the record's field is the constructed pure one. -/
theorem FL_PURITY_of_purePPIdentification {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (p : ℕ)
    (hid : inp.hodgeBigrading V p =
      purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p))
        p) :
    (inp.hodgeBigrading V p).ppComponent = ⊤ := by
  rw [hid]
  exact purePPBigrading_ppComponent _ p

/-- **FL-PURITY AT THE HONEST ℙⁿ DATUM, UNCONDITIONAL.**  The constructed
bigrading carrier's own weight-`q` purity face — the assembled record's
spelling at ℙⁿ: through the field receipts (`projectivePureDatum_hodgeBigrading`,
`GSTGraphLetterLiaisonModelWorlds.lean:272-274`) to the constructed gate's
own purity law (`theProjectiveHodgeBigrading.pure`, the record field of
`ProjectiveHodgeBigradingData`, `GSTProjectiveHodgeBigrading.lean:338-348`). -/
theorem projectivePureDatum_FL_PURITY (n : ℕ) (q : ℕ) :
    ((projectivePureDatum n).hodgeBigrading q).ppComponent = ⊤ := by
  rw [projectivePureDatum_hodgeBigrading]
  exact theProjectiveHodgeBigrading.pure n q

/-- **THE ℙⁿ HBIG PREMISE, A THEOREM OF THE PURE-(p,p) IDENTIFICATION
ALONE.**  The liaison's exact carried premise
(`canonical_projective_liaison`,
`GSTGraphLetterLiaisonModelWorlds.lean:942-948`): under the
analytification identification `hA` and the pure-(p,p) identification
`hid` of the record's field, the full `hbig` gate at ℙⁿ holds at EVERY
weight — the record's purity face (§1, FL-PURITY KILLED) meets the honest
side's purity through the cast (§0 blade + the honest datum's constructed
purity), and the W2-J purity rigidity (`hbig_of_pure_at_any_world`,
`GSTG0IdentificationSeam.lean:304-310`) closes the identification.  NO
vanishing face, NO fiber-span face: at ℙⁿ the whole FL-decomposition
collapses into the single constructed identification. -/
theorem projective_hbig_of_purePPIdentification (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hid : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      purePPBigrading
        (RationalSingularCohomology (inp.analytification (projectiveWorld n)) q) (2 * q))
    (q : ℕ) :
    inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q :=
  hbig_of_pure_at_any_world inp (projectivePureDatum n) hA q
    (FL_PURITY_of_purePPIdentification inp q (hid q))
    (ppComponent_hodgeBigradingAlong_of_pure (projectivePureDatum n) hA q
      (projectivePureDatum_FL_PURITY n q))

/-! ## §2 FL-H2 at the model worlds — the honest fiber face -/

/-- **THE FL-H2 ANALOGUE AT ℙⁿ, CLOSED UNCONDITIONALLY.**  The rational
Hodge fiber of the Along-cast bigrading — the exact `hbig`-transported
honest face at ℙⁿ — is the whole degree-`2q` cohomology at every weight:
the cast's purity (§0 blade + the honest datum's constructed purity) feeds
the corpus's own fiber law `rationalHodgeSubspace_of_top`
(`GSTFinitePointHodgeData.lean:348-352`).  The gate W2-J had to name at the
line world is a THEOREM at ℙⁿ — the wave-9 purity receipt
(`projectiveHodgeFiber_eq_top`, `GSTProjectiveHodgeBigrading.lean:370-373`)
read through the cast. -/
theorem projective_FL_H2_of_cast (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (q : ℕ) :
    rationalHodgeSubspace
      (GSTCanonicalOrbitLaws.hodgeBigradingAlong (projectivePureDatum n) hA q) = ⊤ :=
  GSTFinitePointHodgeData.rationalHodgeSubspace_of_top _
    (ppComponent_hodgeBigradingAlong_of_pure (projectivePureDatum n) hA q
      (projectivePureDatum_FL_PURITY n q))

/-- **THE COLLAPSE ROW — FL-PURITY DERIVED FROM FL-H2 AT THE ASSEMBLED
LINE RECORD.**  At a record whose weight-`1` field IS the honest span
bigrading at the record's own analytification (`hid1` — the transport-free
assembly receipt; `rfl` at the model-assembled record of the C05 front):
FL-H2 alone carries the FL-PURITY face.  The W2-J honest fiber receipt
`finiteLine_honestFiber_eq_span` (`GSTG0IdentificationSeam.lean:347-356`)
turns FL-H2's `⊤` into the point-class span's `⊤` at the record's own
spelling; the span identification turns the record's fiber into the same
span (`rationalHodgeSubspace_span_eq`,
`GSTPositiveDimensionalLiveCoreKit.lean:383-386`); W2-J's
fiber-detects-purity converse (`ppComponent_of_rationalHodgeSubspace_top`,
`:231-233`) closes the purity face.  THE THREE FL GATES ARE NOW TWO at the
line world: FL-H2 and FL-VANISH; FL-PURITY is a derived row. -/
theorem line_FL_PURITY_of_FL_H2_assembled (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M)
    (hspace : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (hid1 : inp.hodgeBigrading (finiteLineWorld M) 1 =
      spanBigrading (finiteLinePointClass M (finiteLineWorld M)
        (inp.analytification (finiteLineWorld M)) hspace ω) 1 (by omega))
    (hH2 : rationalHodgeSubspace (finiteLineHonestBigradingAlong M hA ω 1) = ⊤) :
    (inp.hodgeBigrading (finiteLineWorld M) 1).ppComponent = ⊤ := by
  have hhonest := finiteLine_honestFiber_eq_span M ω hA hspace
  rw [hhonest] at hH2
  have hfiber : rationalHodgeSubspace (inp.hodgeBigrading (finiteLineWorld M) 1) =
      Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (inp.analytification (finiteLineWorld M)) hspace ω)) := by
    rw [hid1]
    exact rationalHodgeSubspace_span_eq _ 1 (by omega)
  exact ppComponent_of_rationalHodgeSubspace_top _ (hfiber.trans hH2)

/-- **THE WEIGHT-ONE LINE-WORLD HBIG FACE, A THEOREM OF THE ASSEMBLY + FL-H2.**
The W2-J reduction `finiteLine_hbig_one_of_purity_of_fiberTop`
(`GSTG0IdentificationSeam.lean:368-378`) with its FL-PURITY premise
DISCHARGED by the collapse row: at the assembled record, the weight-`1`
identification costs exactly ONE classical gate — FL-H2 (the honest point
classes span `H²`). -/
theorem line_hbig_one_of_assembly (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M)
    (hspace : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (hid1 : inp.hodgeBigrading (finiteLineWorld M) 1 =
      spanBigrading (finiteLinePointClass M (finiteLineWorld M)
        (inp.analytification (finiteLineWorld M)) hspace ω) 1 (by omega))
    (hH2 : rationalHodgeSubspace (finiteLineHonestBigradingAlong M hA ω 1) = ⊤) :
    inp.hodgeBigrading (finiteLineWorld M) 1 =
      finiteLineHonestBigradingAlong M hA ω 1 :=
  finiteLine_hbig_one_of_purity_of_fiberTop M inp ω hA
    (line_FL_PURITY_of_FL_H2_assembled M inp ω hA hspace hid1 hH2) hH2

/-- **THE FULL LINE-WORLD HBIG PREMISE, A THEOREM OF THE ASSEMBLY + FL-H2 +
FL-VANISH.**  The liaison's carried `hbig` premise at the finite-line
world, at every weight: weight `0` free (the W2-J one-slot rigidity
`finiteLine_hbig_zero`, no assembly premise), weight `1` the §2 composite,
weights `p + 2` the W2-J dead-carrier rigidity `finiteLine_hbig_of_vanishing`
under the named vanishing premise.  FL-PURITY never enters — the three
identification transports of the seam are TWO classical gates at the model
worlds. -/
theorem line_hbig_of_assembly (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M)
    (hspace : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (hid1 : inp.hodgeBigrading (finiteLineWorld M) 1 =
      spanBigrading (finiteLinePointClass M (finiteLineWorld M)
        (inp.analytification (finiteLineWorld M)) hspace ω) 1 (by omega))
    (hH2 : rationalHodgeSubspace (finiteLineHonestBigradingAlong M hA ω 1) = ⊤)
    (hvan : ∀ p : ℕ, 2 ≤ p →
      Subsingleton
        (RationalSingularCohomology (inp.analytification (finiteLineWorld M)) (2 * p))) :
    ∀ q : ℕ, inp.hodgeBigrading (finiteLineWorld M) q =
      finiteLineHonestBigradingAlong M hA ω q := by
  intro q
  rcases q with _ | _ | q'
  · exact finiteLine_hbig_zero M inp ω hA
  · exact line_hbig_one_of_assembly M inp ω hA hspace hid1 hH2
  · exact finiteLine_hbig_of_vanishing M inp ω hA (q' + 2) (hvan (q' + 2) (by omega))

/-! ## §3 FL-VANISH at the model worlds — the vanishing face, constructed at
the discrete worlds -/

/-- **THE DISCRETE-WORLD ROW OF THE SEAM.**  At any world whose honest
analytification has vanishing rational cohomology in every NONZERO degree,
the ENTIRE `hbig` gate is a THEOREM of the analytification identification
alone: weight `0` by the W2-J one-slot rigidity
(`hbig_zero_free_at_any_world`), every positive weight by the W2-J
dead-carrier rigidity (`hbig_of_vanishing_at_any_world`).  The
FL-decomposition degenerates at such a world: every face after `p = 0` IS
the vanishing face, and the discrete model worlds DISCHARGE it by their
own cohomology engines (§3). -/
theorem hbig_free_of_positiveDegree_vanishing
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification)
    (hvan : ∀ n : ℕ, n ≠ 0 →
      Subsingleton (RationalSingularCohomology D.analytification n)) :
    ∀ p : ℕ, inp.hodgeBigrading V p =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA p := by
  intro p
  rcases p with _ | q
  · exact hbig_zero_free_at_any_world inp D hA
  · exact hbig_of_vanishing_at_any_world inp D hA (q + 1)
      (by rw [hA]; exact hvan (2 * (q + 1)) (by omega))

/-- **FL-VANISH AT THE FINITE-POINT WORLD, CONSTRUCTED.**  The honest
analytification of the `N`-point world has vanishing rational cohomology
in every nonzero degree — the alternating dual-cochain engine
(`finitePointCohomology_subsingleton`,
`GSTFinitePointCohomology.lean:607`) — so under `hA` the FL-VANISH face
holds at every dead weight: the gate is a RECEIPT at this world. -/
theorem finitePoint_FL_VANISH (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) = finitePointAnalytification N)
    (p : ℕ) (hp : 2 ≤ p) :
    Subsingleton
      (RationalSingularCohomology (inp.analytification (finitePointWorld N)) (2 * p)) := by
  rw [hA]
  exact GSTFinitePointCohomology.finitePointCohomology_subsingleton N (2 * p) (by omega)

/-- **THE FINITE-POINT HBIG PREMISE, A THEOREM OF `hA` ALONE.**  The full
bigrading identification at the finite-point world, for EVERY datum `D`
whose analytification is the honest discrete one: the §3 discrete-world
row fires at every weight — the finite-point FL-decomposition carries ZERO
classical content (no purity face, no fiber-span face survives to be
named). -/
theorem finitePoint_hbig (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData (finitePointWorld N))
    (hD : D.analytification = finitePointAnalytification N)
    (hA : inp.analytification (finitePointWorld N) = D.analytification) :
    ∀ p : ℕ, inp.hodgeBigrading (finitePointWorld N) p =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA p :=
  hbig_free_of_positiveDegree_vanishing inp D hA
    (fun n hn => by
      rw [hD]
      exact GSTFinitePointCohomology.finitePointCohomology_subsingleton N n hn)

/-- **THE FINITE-POINT HBIG AT THE HONEST DATUM.**  The §3 row at
`finitePointHodgeData N` — the honest datum's analytification is the
discrete one by its own `rfl` receipt
(`finitePointHodgeData_analytification_eq`,
`GSTFinitePointHodgeData.lean:436-437`). -/
theorem finitePoint_hbig_honest (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) =
      (GSTFinitePointHodgeData.finitePointHodgeData N).analytification) :
    ∀ p : ℕ, inp.hodgeBigrading (finitePointWorld N) p =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong
        (GSTFinitePointHodgeData.finitePointHodgeData N) hA p :=
  finitePoint_hbig N inp (GSTFinitePointHodgeData.finitePointHodgeData N)
    (GSTFinitePointHodgeData.finitePointHodgeData_analytification_eq N) hA

/-- **FL-VANISH AT THE TWELVE-POINT WORLD, CONSTRUCTED.**  The twelve-point
twin of `finitePoint_FL_VANISH`
(`twelvePointCohomology_subsingleton`, `GSTTwelvePointCohomology.lean:539`). -/
theorem twelvePoint_FL_VANISH (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (p : ℕ) (hp : 2 ≤ p) :
    Subsingleton
      (RationalSingularCohomology (inp.analytification twelvePointWorld) (2 * p)) := by
  rw [hA]
  exact GSTTwelvePointCohomology.twelvePointCohomology_subsingleton (2 * p) (by omega)

/-- **THE TWELVE-POINT HBIG PREMISE, A THEOREM OF `hA` ALONE.**  The
twelve-point twin of `finitePoint_hbig`. -/
theorem twelvePoint_hbig (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData twelvePointWorld)
    (hD : D.analytification = twelvePointAnalytification)
    (hA : inp.analytification twelvePointWorld = D.analytification) :
    ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA p :=
  hbig_free_of_positiveDegree_vanishing inp D hA
    (fun n hn => by
      rw [hD]
      exact GSTTwelvePointCohomology.twelvePointCohomology_subsingleton n hn)

/-- **THE TWELVE-POINT HBIG AT THE HONEST DATUM.**  At `twelvePointHodgeData`
(the honest twelve-cell datum, `GSTTwelvePointHodgeData.lean:390-402`,
analytification receipt `:421-422`). -/
theorem twelvePoint_hbig_honest (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld =
      GSTTwelvePointHodgeData.twelvePointHodgeData.analytification) :
    ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong
        GSTTwelvePointHodgeData.twelvePointHodgeData hA p :=
  twelvePoint_hbig inp GSTTwelvePointHodgeData.twelvePointHodgeData
    GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq hA

/-! ## §4 THE FL-SHAPE RESIDUE AT ℙⁿ — the ambient vanishing gate, named -/

private theorem pure_from_along {V : SmoothProjectiveComplexScheme}
    {A : AnalytificationData V} (D : HodgeBigradedBettiData V)
    (h : D.analytification = A) (p : ℕ)
    (hp : (GSTCanonicalOrbitLaws.hodgeBigradingAlong D h.symm p).ppComponent = ⊤) :
    (D.hodgeBigrading p).ppComponent = ⊤ := by
  subst A
  rw [GSTCanonicalOrbitLaws.hodgeBigradingAlong_rfl] at hp
  exact hp

/-- **THE FL-SHAPE AT ℙⁿ: PURITY BELOW THE CUTOFF (DERIVED) + THE AMBIENT
VANISHING GATE ABOVE.**  The transported composite for records whose
pure-(p,p) identification is known only below the ℙⁿ cutoff: weights
`1 ≤ q ≤ n` ride the §1 purity route (FL-PURITY derived from the
identification; the honest side constructed), weights `n < q` the W2-J
dead-carrier rigidity under the AMBIENT vanishing gate
(`AmbientProjectiveCohomologyData.vanishing`, `GSTG0DebtPn.lean:170-172` —
G0-B's named classical-unimplemented gate, the FL-VANISH analogue at ℙⁿ,
consumed NEVER assumed).  Weight `0` is free.  The residue this row names
is exactly what the all-weights identification route
(`projective_hbig_of_purePPIdentification`) does NOT need: the vanishing
face at ℙⁿ is a TWIN ROUTE, not a prerequisite. -/
theorem projective_hbig_of_cutoffGates (n : ℕ) (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData (projectiveWorld n))
    (hDA : D.analytification = projectiveWorldAnalytification n)
    (hDbig : ∀ q : ℕ,
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hDA.symm q = theProjectiveHodgeBigrading.bigrading n q)
    (hA : inp.analytification (projectiveWorld n) = D.analytification)
    (hid : ∀ q : ℕ, 1 ≤ q →
      inp.hodgeBigrading (projectiveWorld n) q =
        purePPBigrading
          (RationalSingularCohomology (inp.analytification (projectiveWorld n)) (2 * q))
          q)
    (B : AmbientProjectiveCohomologyData) :
    ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA q := by
  intro q
  rcases q with _ | q'
  · exact hbig_zero_free_at_any_world inp D hA
  · by_cases hle : q' + 1 ≤ n
    · refine hbig_of_pure_at_any_world inp D hA (q' + 1) ?_ ?_
      · exact FL_PURITY_of_purePPIdentification inp (q' + 1)
          (hid (q' + 1) (by omega))
      · refine ppComponent_hodgeBigradingAlong_of_pure D hA (q' + 1) ?_
        apply pure_from_along D hDA (q' + 1)
        rw [hDbig (q' + 1)]
        exact theProjectiveHodgeBigrading.pure n (q' + 1)
    · refine hbig_of_vanishing_at_any_world inp D hA (q' + 1) ?_
      rw [hA, hDA]
      exact B.vanishing n (q' + 1) (by omega)

/-! ## §5 THE SEAM CLOSES — the liaison's carried premise is a theorem at
the model worlds -/

/-- **THE ℙⁿ SEAM, CLOSED.**  The liaison's canonical ℙⁿ row
(`canonical_projective_liaison`,
`GSTGraphLetterLiaisonModelWorlds.lean:942-948`) with its carried `hbig`
premise DISCHARGED (§1): from the analytification identification and the
pure-(p,p) identification alone, the canonical record's graph letters are
Hodge-compatible at ℙⁿ at every weight.  The surviving premise is the
assembly receipt `hid` — `rfl` at the model-assembled record of the C05
front; the M1 transport the audit named is now a named-input THEOREM. -/
theorem canonical_projective_liaison_of_purePPIdentification
    (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hid : ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      purePPBigrading
        (RationalSingularCohomology (inp.analytification (projectiveWorld n)) (2 * q))
        q)
    (p : ℕ) :
    CanonicalGraphLetterHodgeLiaisonAt inp (projectiveWorld n) p :=
  canonical_projective_liaison n inp hA
    (fun q => projective_hbig_of_purePPIdentification n inp hA hid q) p

/-- **THE LINE-WORLD SEAM, CLOSED.**  The liaison's canonical line row
(`canonical_line_liaison`,
`GSTGraphLetterLiaisonModelWorlds.lean:968-978`) with its carried `hbig`
premise DISCHARGED (§2): from the assembly receipts (`hA`, the space
identification, the weight-`1` span identification), FL-H2, FL-VANISH and
the cycle-class identification `hcl`, the canonical record's graph letters
are Hodge-compatible at the finite-line world at every weight.  The
carried seam closes; the surviving content is named exactly: FL-H2 (the
`M` honest point classes span `H²` — the Mayer–Vietoris core, W2-J's
ledger), the group vanishing at the dead weights, and `hcl` (the
fundamental-class identifications FL-C0/FL-C1 — the C01/C05 front, not
this seam). -/
theorem canonical_line_liaison_of_assembly (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M)
    (hspace : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (hid1 : inp.hodgeBigrading (finiteLineWorld M) 1 =
      spanBigrading (finiteLinePointClass M (finiteLineWorld M)
        (inp.analytification (finiteLineWorld M)) hspace ω) 1 (by omega))
    (hH2 : rationalHodgeSubspace (finiteLineHonestBigradingAlong M hA ω 1) = ⊤)
    (hvan : ∀ p : ℕ, 2 ≤ p →
      Subsingleton
        (RationalSingularCohomology (inp.analytification (finiteLineWorld M)) (2 * p)))
    (hcl : ∀ q : ℕ, inp.cycleClass (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (lineDatum M ω) hA q)
    (p : ℕ) :
    CanonicalGraphLetterHodgeLiaisonAt inp (finiteLineWorld M) p :=
  canonical_line_liaison M inp ω hA
    (line_hbig_of_assembly M inp ω hA hspace hid1 hH2 hvan) hcl p

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check ppComponent_hodgeBigradingAlong_of_pure
#check FL_PURITY_of_purePPIdentification
#check projectivePureDatum_FL_PURITY
#check projective_hbig_of_purePPIdentification
#check projective_FL_H2_of_cast
#check line_FL_PURITY_of_FL_H2_assembled
#check line_hbig_one_of_assembly
#check line_hbig_of_assembly
#check hbig_free_of_positiveDegree_vanishing
#check finitePoint_FL_VANISH
#check finitePoint_hbig
#check finitePoint_hbig_honest
#check twelvePoint_FL_VANISH
#check twelvePoint_hbig
#check twelvePoint_hbig_honest
#check projective_hbig_of_cutoffGates
#check canonical_projective_liaison_of_purePPIdentification
#check canonical_line_liaison_of_assembly

#print axioms ppComponent_hodgeBigradingAlong_of_pure
#print axioms FL_PURITY_of_purePPIdentification
#print axioms projectivePureDatum_FL_PURITY
#print axioms projective_hbig_of_purePPIdentification
#print axioms projective_FL_H2_of_cast
#print axioms line_FL_PURITY_of_FL_H2_assembled
#print axioms line_hbig_one_of_assembly
#print axioms line_hbig_of_assembly
#print axioms hbig_free_of_positiveDegree_vanishing
#print axioms finitePoint_FL_VANISH
#print axioms finitePoint_hbig
#print axioms finitePoint_hbig_honest
#print axioms twelvePoint_FL_VANISH
#print axioms twelvePoint_hbig
#print axioms twelvePoint_hbig_honest
#print axioms projective_hbig_of_cutoffGates
#print axioms canonical_projective_liaison_of_purePPIdentification
#print axioms canonical_line_liaison_of_assembly

end GSTHbigSeamTransports

end -- noncomputable section

/-
MODULE STATUS (Strike R6-C07 — the hbig seam transports at the model worlds).

Delivered: the three identification transports of the W2-J seam
DEAD-WEIGHT-REDUCED at the model worlds — FL-PURITY killed from the
constructed purity rows (the pure-(p,p) identification `hid`, the
transport-free field equation, an `rfl`-receipt at the assembled record),
FL-H2 closed unconditionally at ℙⁿ (the cast-fiber row) and collapsed into
the single FL-H2 gate at the line world (the purity face DERIVED at the
assembled record), FL-VANISH constructed at the discrete model worlds (the
full `hbig` a theorem of `hA` alone there) and named as the ambient gate
above the ℙⁿ cutoff (the twin route); the composite `hbig` premises at
EVERY model world are theorems of named non-target-shaped inputs
(`projective_hbig_of_purePPIdentification`, `line_hbig_of_assembly`,
`finitePoint_hbig`, `twelvePoint_hbig`), and the liaison's carried seam
CLOSES at both carrying worlds
(`canonical_projective_liaison_of_purePPIdentification`,
`canonical_line_liaison_of_assembly`).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms,
ZERO `native_decide`; the expected receipt of every `#print axioms` above
is the campaign's standard three-entry set `[propext, Classical.choice,
Quot.sound]` together with the consumed corpus theorems' own sets.

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):

* (P0-upstream) THIS MODULE'S CHAIN: it imports `GSTCanonicalOrbitLaws`
  (2 syntax casualties at f10a30f, repaired by agent A11),
  `GSTG0IdentificationSeam` (first-ever kernel compile — blocked at
  f10a30f behind the packaging lane's casualties), and
  `GSTGraphLetterLiaisonModelWorlds` (first-ever compile, landed 522742c).
  UPSTREAM LANDMINE (found by this strike, pin-verified): the seam module
  uses `finiteLinePointClass` BARE at `GSTG0IdentificationSeam.lean:339`
  and `:354` but opens NO namespace declaring it
  (`GSTFiniteLineGeneralMLaw.lean:182-1023` declares it; the seam's open
  list has 24 entries, none matching) — the seam's first compile will die
  on an unknown identifier THERE unless repaired first.  The one-line
  repair (proof-name level, Law-6-legal): add
  `open GSTFiniteLineGeneralMLaw` to the seam's open block, or qualify both
  uses.  THIS module's own uses are safe (the open is in its own block).
* (P1) `hodgeBigradingAlong_melt`'s `rw [← h2]; rfl` — the W6-G private
  melt twin (landed at 522742c, first compile riding the same push).  If
  the closing `rfl` stalls on the proof-irrelevance defeq: fall back to the
  G2-10 §0 spelling — `subst hA; have h2 : … := hodgeBigradingAlong_rfl D
  p; rw [h2]; exact hDpure` (no obtain, the cases-cast at the variable).
* (P2) `ppComponent_hodgeBigradingAlong_of_pure`'s `obtain`/`subst`/melt
  chain: if the `rw [hodgeBigradingAlong_melt _ _ _ hA p]` does not match
  the goal's constructor syntactically, re-spell the rewrite as
  `rw [show GSTCanonicalOrbitLaws.hodgeBigradingAlong _ hA p = bigD p from
  hodgeBigradingAlong_melt _ _ _ hA p]`.
* (P3) `canonical_line_liaison_of_assembly`'s application-time defeq
  stretches: the row feeds `canonical_line_liaison` (whose `hbig` premise
  is spelled `hodgeBigradingAlong (lineDatum M ω) hA q`) with
  `line_hbig_of_assembly`'s value (spelled `finiteLineHonestBigradingAlong
  M hA ω q`), and the `hA` equation is given in the
  `finiteLineAnalytificationUnconditional M` spelling (defeq to
  `(lineDatum M ω).analytification` — `lineDatum` is `@[reducible]` with
  the field inlined, `lineDatum_analytification` is `rfl`,
  `GSTFiniteLineChartBasis.lean:184-189`).  If the elaborator refuses the
  stretch: insert the private bridge
  `have hbridge : ∀ q, GSTCanonicalOrbitLaws.hodgeBigradingAlong
  (lineDatum M ω) hA q = finiteLineHonestBigradingAlong M hA ω q := fun q =>
  rfl` and `rw [hbridge]` before the application (both casts cases-melt to
  the same inlined field function).
* (P4) The cross-spelling folds in §2: `rationalHodgeSubspace_span_eq _ 1
  (by omega)` unifies through the `RationalSingularCohomology`-abbrev
  (`GSTGeometricRealizationStage2F.lean:96`) and the `2 * 1` defeq fold;
  the twin tails are `GSTG0IdentificationSeam.lean:355-356` (same lemma,
  same shape, CI-green corpus discipline).  Fallback: `show` the span
  equation at the abbrev-unfolded spelling.
* (P5) The local instance bridges (§0, `instHModule`/`instHAddCommGroup`):
  the wave-57 discipline verbatim from `GSTFiniteLineChartBasis.lean:120-129`.
  If instance synthesis doubles at the `finiteLinePointClass` family
  (`singularCohomologyOf A.space 2`-typed, `GSTFiniteLineGeneralMLaw.lean:333-340`):
  delete the bridges — the global homological instances fire (slower,
  always available; the wave-17 diagnosis).
* (REG) Registration: append `"GSTHbigSeamTransports"` to the roots list of
  `GSTHodgeProofSpineLib` (lakefile.toml, the list carrying
  `"GSTGraphLetterLiaisonModelWorlds"`) and regenerate the module
  inventory (scripts/gst-proof/import-map.py) AFTER the lakefile edit —
  the sequencing law, burned once at ea4c173.  Import cone: Mathlib + the
  packaging lane (`GSTCanonicalOrbitLaws`) + the seam + the liaison + the
  constructed purity rows + the ambient debt + the finite-line chart lane +
  the discrete-world lanes.  T1 ALERT: the cone carries the
  `GSTTwelvePoint*` chain — LEGAL at a spine-lib ROOT, ILLEGAL as an
  ACTIVE/DIAGNOSTICS lane-entry import (the W6-G registration precedent).
  No cycle, no banned lane wiring.
-/
