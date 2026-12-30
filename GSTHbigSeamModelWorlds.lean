import Mathlib
import GSTG0IdentificationSeam
import GSTFinitePointCapacityAssembly
import GSTFinitePointCohomology
import GSTFinitePointHodgeData
import GSTTwelvePointCohomology
import GSTTwelvePointHodgeData
import GSTTwelvePointLawLanding
import GSTProjectiveHodgeBigrading
import GSTG0DebtPn
import GSTGraphLetterLiaisonModelWorlds

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# G2-10 — THE HBIG SEAM AT THE MODEL WORLDS: THE FL-DECOMPOSITION TRANSPORTED

**Strike G2-10** of the M1 round (SWARM-G2, task 10).  The W2-J seam module
`GSTG0IdentificationSeam` decomposed the packaging gate
`hbig : ∀ p, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p`
at ONE world — the finite-line world — into three named non-target-shaped
classical gates (FL-PURITY, FL-H2, FL-VANISH; audit R2's repair).  This
module TRANSPORTS that decomposition to the rest of the model worlds —
finite-point, twelve-point, projective — and CONSTRUCTS every
identification face that is constructible there.  Per world, the verdict:

## The transported map (this module's whole mathematics, in one ledger)

* **THE FINITE-POINT WORLD — `hbig` IS A THEOREM.**  The world is discrete:
its honest analytification has VANISHING rational cohomology in every
nonzero degree (`finitePointCohomology_subsingleton`,
`GSTFinitePointCohomology.lean:607` — the dual-cochain engine).  The
FL-decomposition therefore DEGENERATES: the `p = 0` face is free (the
one-slot rigidity, W2-J §0), and EVERY positive-weight face is the
vanishing face — and the vanishing face is CONSTRUCTED.  The identification
gate at this world carries ZERO classical content:
`finitePoint_hbig` proves the full `hbig` from the analytification
identification `hA` alone (FP-VANISH is not a gate here — it is a receipt).

* **THE TWELVE-POINT WORLD — `hbig` IS A THEOREM, AND THE PACKAGING ROW
PAYS.**  The twelve-point twin: `twelvePointCohomology_subsingleton`
(`GSTTwelvePointCohomology.lean:539`) constructs every positive-degree
vanishing face, so `twelvePoint_hbig` proves the full gate from `hA` plus
the datum's own analytification.  The PAYOFF: the packaging engine's
twelve-point row (`canonical_twelvePoint_orbitLaw`,
`GSTCanonicalOrbitLaws.lean:235-245`) consumes `hbig` as a premise — this
module discharges it, dropping the row to `hA + hcl + hlaw`
(`canonical_twelvePoint_orbitLaw_of_hcl`), and at the honest pair —
`twelvePointHodgeData` with the UNCONDITIONAL `twelvePoint_law`
(`GSTTwelvePointLawLanding.lean:396`) — to `hA + hcl` ALONE
(`canonical_twelvePoint_orbitLaw_of_hcl_at_honest`).  Both conjecture
forms at the twelve-point world follow from the same two identifications
(`canonical_twelvePoint_everyHodge_of_hcl` — the target-content receipt,
the W2-J §5 discipline at this world: the `hbig` face is free here, so the
content rides `hcl` alone).

* **THE FINITE-LINE WORLD — THE SEAM'S HOME, NOT RESTATED.**  W2-J's
decomposition IS the transport at this world: `p = 0` free
(`finiteLine_hbig_zero`), `p = 1` reduced to FL-PURITY + FL-H2
(`finiteLine_hbig_one_of_purity_of_fiberTop`), `p ≥ 2` reduced to
FL-VANISH (`finiteLine_hbig_of_vanishing`), the composite
`finiteLine_hbig_of_gates`.  Nothing here restates those rows.  The
constructibility verdict on the surviving faces is recorded once, in the
named-open ledger below — the sharpest entry: FL-VANISH is the VANISHING
OF THE GROUP `H^{2p}(sphereUnionSpace M)` for `p ≥ 2`, and the corpus's
landed vanishing at those weights (the fence apex's fifth conjunct,
`GSTSphereFenceFinalAssembly.lean:107-114`; `lineDeadFiber_subsingleton`,
`GSTFiniteLineChartBasis.lean:725`) is the vanishing of the honest FIBER —
the fiber receipt does not discharge the group gate, and no group-level
vanishing receipt exists at the pinned vintage.

* **THE PROJECTIVE WORLD — THE FL-H2 ANALOGUE IS CLOSED; THE RESIDUE IS
THE RECORD'S OWN PURITY.**  The honest ambient datum's bigrading is the
CONSTRUCTED pure-`(p,p)` one at every weight
(`theProjectiveHodgeBigrading.bigrading n p = purePPBigrading _ p`,
`GSTProjectiveHodgeBigrading.lean:326-330, :354-358`): its `(p,p)`-component
is `⊤` UNCONDITIONALLY (`purePPBigrading_ppComponent`, `:144-149`) and its
rational fiber is `⊤` UNCONDITIONALLY (`projectiveHodgeFiber_eq_top`,
`:370-373`).  The fiber face of the seam — FL-H2's twin, the gate W2-J had
to NAME at the line world — is therefore A THEOREM at ℙⁿ, at every weight.
What remains is exactly the two faces no construction can avoid:
* PJ-PURITY — `(inp.hodgeBigrading (projectiveWorld n) p).ppComponent = ⊤`
(the INPUT RECORD's own purity at ℙⁿ — the classical `H^{a,2p-a} = 0`
for `a ≠ p`; the honest side needs no gate);
* PJ-VANISH — `H^{2p}(ℙⁿ) = 0` above the cutoff (`n < p`) — the
`vanishing` field of `AmbientProjectiveCohomologyData`
(`GSTG0DebtPn.lean:170-172`), the named classical-unimplemented gate.
Two composites: `projective_hbig_of_purity` (purity at EVERY weight — NO
other gate at all) and `projective_hbig_of_gates` (purity below the
cutoff + the ambient vanishing gate above — the exact FL-shape at ℙⁿ).
The packaging payoff assembles from the gates: the canonical orbit law at
the ambient genuine datum from `hlaw + hA + PJ-PURITY + PJ-VANISH + hcl`
(`canonical_projective_orbitLaw_of_gates`).

## The named-open ledger (each surviving gate, its grade, its route)

| Gate | Consumed as | Grade | Construction route |
|---|---|---|---|
| FL-PURITY (line, `p = 1`) | `hpure` in `finiteLine_hbig_one_of_purity_of_fiberTop` | classical-unimplemented (W2-J ledger, unchanged) | per-component purity of ℙ¹ + node-gluing spectral sequence; the G0-B instantiation at the line world (`HodgeFiltrationGate`, GSTG0BArbitraryWorld §4). |
| FL-H2 (line, `p = 1`) | `hspan` in the same row | classical-unimplemented (W2-J ledger, unchanged) | Mayer–Vietoris along the nodes of `sphereUnionSpace M`: the `M` honest point classes span `H²` (the finite-line twin of `AmbientProjectiveCohomologyData.finrank_two_p`). |
| FL-VANISH (line, `p ≥ 2`) | `hvan` in `finiteLine_hbig_of_gates` | classical-unimplemented — GROUP-level | the real-dimension-`2` wedge model: a cellular/cochain vanishing `H^{2p}(sphereUnionSpace M) = 0` for `p ≥ 2`; the finite-line twin of `AmbientProjectiveCohomologyData.vanishing`.  NOT discharged by the honest-fiber receipts (apex conjunct 5 / `lineDeadFiber_subsingleton`). |
| PJ-PURITY (ℙⁿ, `1 ≤ p ≤ n` and all-purity form) | `hpure` in `projective_hbig_of_gates` / `projective_hbig_of_purity` | classical-unimplemented | the true Hodge decomposition of ℙⁿ is pure at every weight: G0-B's `E₁`-degeneration instance; equivalently the record's field instantiated by the wave-9 constructed row (`theProjectiveHodgeBigrading`) — the honest side is ALREADY constructed, the gate is the RECORD's own field. |
| PJ-VANISH (ℙⁿ, `n < p`) | `B : AmbientProjectiveCohomologyData` | classical-unimplemented (the ambient gate, unchanged) | the cell decomposition of ℙⁿ(ℂ): `H^{2p} = 0` above the cutoff — `AmbientProjectiveCohomologyData.vanishing`, GSTG0DebtPn §1. |
| The quadric row | not stated here | out of scope (G5's terrain) | the `hbig` transport at `quadricWorld` needs the TRUE bigrading at the quadric (ungated anywhere in the corpus — AUDIT-W4I's quadric stratum stamp) plus the quadric's own `H^{2p}` computation; the synthesized `quadricHodgeData` bigrading is a construction-true stratum, not the record's field. |
| The off-world arm | not stated here | out of scope (R-OFF(0)'s terrain) | the positive-weight off-world faces die at the stash bigrading only through the VANISHING face, which is the A-indexed frontier (G0-B at arbitrary `V`); the weight-`0` class-map seam there is REFUTED territory (AUDIT-W4I §1.1), not a bigrading row. |

## HONESTY LEDGER

Identification layer only: NO new geometry, NO new cohomology computed, NO
capacity content, NO surjectivity statement, NO claim that any named gate
is discharged, NO restatement of a landed theorem under a new name.  Every
theorem either (i) proves a field identification from named
non-target-shaped hypotheses, or (ii) is a one-line composition of
kernel-checked corpus rows (the packaging engine, the W2-J rigidity rows,
the honest cohomology vanishing receipts, the twelve-point law).  ZERO
`sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.

THE TWELVE-POINT IMPORT SITUATION (T1, the GSTModelWorldClosure precedent):
this module's import cone carries the `GSTTwelvePoint*` chain; it lands as
a spine-lib ROOT and is NEVER an import of any ACTIVE/DIAGNOSTICS lane
entry.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTG0IdentificationSeam
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeExactClayStatement
open GSTProjectiveHodgeBigrading
open GSTG0DebtPn
open GSTGraphLetterLiaisonModelWorlds
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTFinitePointCapacityAssembly

namespace GSTHbigSeamModelWorlds

/-! ## §0 The generic transport kit (zero geometry) -/

/-- **PURITY TRANSPORTS ALONG THE ALONG-CAST.**  The `(p,p)`-component of
the bigrading transport `hodgeBigradingAlong` (the wave-11 cases-defined
cast, `GSTCanonicalOrbitLaws.lean:123-131`) reflects the transported
field's purity: if the datum's own weight-`p` decomposition is pure
(`(p,p)`-component `⊤`), then so is the cast-carrier's.  Stated at ONE
carrier — the form W2-J's `hbig_of_pure_at_any_world` consumes as its
`h₂` — never as a cross-carrier equation.  Proof: the melt discipline of
the corpus's own `_rfl` receipts (`hodgeBigradingAlong_rfl`, `:149-152`;
the W6-G melt bridges, `GSTGraphLetterLiaisonModelWorlds.lean:811-836`):
substitute the analytification equation, bridge through the reflexive
melt (proof irrelevance), and close on the field's own purity.  Consumed
by every projective row of §3 — the honest side's purity is read through
the cast. -/
theorem ppComponent_hodgeBigradingAlong_of_pure
    {V : SmoothProjectiveComplexScheme}
    {A : AnalytificationData V}
    (D : HodgeBigradedBettiData V)
    (hA : A = D.analytification) (p : ℕ)
    (hDpure : (D.hodgeBigrading p).ppComponent = ⊤) :
    (hodgeBigradingAlong D hA p).ppComponent = ⊤ := by
  subst hA
  have h2 : hodgeBigradingAlong D rfl p = D.hodgeBigrading p :=
    hodgeBigradingAlong_rfl D p
  rw [h2]
  exact hDpure

/-- **THE DISCRETE-WORLD ROW OF THE SEAM.**  At any world whose honest
analytification has vanishing rational cohomology in every NONZERO degree,
the ENTIRE packaging gate `hbig` — the bigrading identification the
canonical rows of the packaging lane consume
(`canonical_orbitLaw_of_identification`,
`GSTCanonicalOrbitLaws.lean:196-218`) — is a THEOREM of the
analytification identification alone: weight `0` by the one-slot rigidity
(`hbig_zero_free_at_any_world`, W2-J §1), every positive weight by the
dead-carrier rigidity (`hbig_of_vanishing_at_any_world`, W2-J §1).  The
FL-decomposition degenerates at such a world: every face after `p = 0` IS
the vanishing face, and the vanishing is a premise the discrete worlds
DISCHARGE by their own cohomology engines (§1, §2). -/
theorem hbig_free_of_positiveDegree_vanishing
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification)
    (hvan : ∀ n : ℕ, n ≠ 0 →
      Subsingleton (RationalSingularCohomology D.analytification n)) :
    ∀ p : ℕ, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p := by
  intro p
  rcases p with _ | q
  · exact hbig_zero_free_at_any_world inp D hA
  · exact hbig_of_vanishing_at_any_world inp D hA (q + 1)
      (by rw [hA]; exact hvan (2 * (q + 1)) (by omega))

/-! ## §1 The finite-point world: the whole gate is a theorem -/

/-- **FP-VANISH, CONSTRUCTED — `hbig` AT THE FINITE-POINT WORLD.**  The
honest analytification of the `N`-point world has vanishing rational
cohomology in every nonzero degree
(`finitePointCohomology_subsingleton`, `GSTFinitePointCohomology.lean:607`
— the alternating dual-cochain engine), so the §0 discrete-world row
fires at EVERY weight: the packaging gate's bigrading face at this world is
a THEOREM of `hA` plus the datum's own analytification.  The
identification carries zero classical content at the finite-point world —
no purity face, no fiber-span face survives to be named. -/
theorem finitePoint_hbig (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData (finitePointWorld N))
    (hD : D.analytification = finitePointAnalytification N)
    (hA : inp.analytification (finitePointWorld N) = D.analytification) :
    ∀ p : ℕ, inp.hodgeBigrading (finitePointWorld N) p =
      hodgeBigradingAlong D hA p :=
  hbig_free_of_positiveDegree_vanishing inp D hA
    fun n hn => by
      rw [hD]
      exact GSTFinitePointCohomology.finitePointCohomology_subsingleton N n hn

/-- **`hbig` AT THE HONEST FINITE-POINT DATUM.**  The §1 row at
`finitePointHodgeData N` — the honest datum's analytification is the
discrete one by its own `rfl` receipt
(`finitePointHodgeData_analytification_eq`,
`GSTFinitePointHodgeData.lean:436-437`). -/
theorem finitePoint_hbig_honest (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) =
      (GSTFinitePointHodgeData.finitePointHodgeData N).analytification) :
    ∀ p : ℕ, inp.hodgeBigrading (finitePointWorld N) p =
      hodgeBigradingAlong (GSTFinitePointHodgeData.finitePointHodgeData N) hA p :=
  finitePoint_hbig N inp (GSTFinitePointHodgeData.finitePointHodgeData N)
    (GSTFinitePointHodgeData.finitePointHodgeData_analytification_eq N) hA

/-- **THE CONSUMER FORM: `hA` PINNED AT THE DISCRETE ANALYTIFICATION.**
The same row in the premise shape the corpus's finite-point canonical rows
use (`canonical_finitePoint_orbitLaw`,
`GSTFinitePointCapacityAssembly.lean:855-863`): `hA` at
`finitePointAnalytification N`, the cast built by the explicit transport
composition — zero defeq-in-statement. -/
theorem finitePoint_hbig_honest' (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) = finitePointAnalytification N) :
    ∀ p : ℕ, inp.hodgeBigrading (finitePointWorld N) p =
      hodgeBigradingAlong (GSTFinitePointHodgeData.finitePointHodgeData N)
        (hA.trans (GSTFinitePointHodgeData.finitePointHodgeData_analytification_eq N).symm) p :=
  finitePoint_hbig_honest N inp
    (hA.trans (GSTFinitePointHodgeData.finitePointHodgeData_analytification_eq N).symm)

/-! ## §2 The twelve-point world: the theorem and the packaging payoff -/

/-- **TP-VANISH, CONSTRUCTED — `hbig` AT THE TWELVE-POINT WORLD.**  The
twelve-point twin of §1: the honest analytification has vanishing rational
cohomology in every nonzero degree (`twelvePointCohomology_subsingleton`,
`GSTTwelvePointCohomology.lean:539-540`), so the full bigrading face of the
packaging seam is a THEOREM at this world too — for EVERY datum `D` whose
analytification is the honest one. -/
theorem twelvePoint_hbig (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData twelvePointWorld)
    (hD : D.analytification = twelvePointAnalytification)
    (hA : inp.analytification twelvePointWorld = D.analytification) :
    ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong D hA p :=
  hbig_free_of_positiveDegree_vanishing inp D hA
    fun n hn => by
      rw [hD]
      exact GSTTwelvePointCohomology.twelvePointCohomology_subsingleton n hn

/-- **`hbig` AT THE HONEST TWELVE-POINT DATUM.**  At `twelvePointHodgeData`
(the honest twelve-cell datum, `GSTTwelvePointHodgeData.lean:390-402`,
analytification receipt `:421-422`). -/
theorem twelvePoint_hbig_honest (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld =
      GSTTwelvePointHodgeData.twelvePointHodgeData.analytification) :
    ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong GSTTwelvePointHodgeData.twelvePointHodgeData hA p :=
  twelvePoint_hbig inp GSTTwelvePointHodgeData.twelvePointHodgeData
    GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq hA

/-- **THE CONSUMER FORM: `hA` PINNED AT THE HONEST ANALYTIFICATION.**  The
premise shape the packaging engine's twelve-point rows use
(`canonical_twelvePoint_orbitLaw_at_honestAnalytification`,
`GSTCanonicalOrbitLaws.lean:254-266`). -/
theorem twelvePoint_hbig_honest' (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification) :
    ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong GSTTwelvePointHodgeData.twelvePointHodgeData
        (hA.trans GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq.symm) p :=
  twelvePoint_hbig_honest inp
    (hA.trans GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq.symm)

/-- **THE PACKAGING ROW'S `hbig` PREMISE, DISCHARGED.**  The packaging
engine's twelve-point row (`canonical_twelvePoint_orbitLaw`,
`GSTCanonicalOrbitLaws.lean:235-245`) consumes the full field
identification as a premise; at this world that premise is a THEOREM
(§2), so the row reduces to `hlaw + hA + hcl`.  This is the
transport-of-the-seam payoff at the twelve-point world: the residue of the
identification layer there is the CYCLE-CLASS face alone. -/
theorem canonical_twelvePoint_orbitLaw_of_hcl (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData twelvePointWorld)
    (hD : D.analytification = twelvePointAnalytification)
    (hlaw : NativeGSTSingleFoldOrbitLaw twelvePointWorld D)
    (hA : inp.analytification twelvePointWorld = D.analytification)
    (hcl : ∀ p : ℕ, inp.cycleClass twelvePointWorld p = cycleClassAlong D hA p) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  canonical_twelvePoint_orbitLaw inp D hlaw hA
    (twelvePoint_hbig inp D hD hA) hcl

/-- **THE HONEST-PAIR ROW: `hA + hcl` ALONE.**  The packaging row at the
honest pair — `twelvePointHodgeData` with its UNCONDITIONAL law
(`twelvePoint_law`, `GSTTwelvePointLawLanding.lean:396-405`) — with BOTH
dischargeable premises gone: `hbig` is a theorem here (§2) and `hlaw` is
landed.  What survives is exactly the two identifications that carry the
target content at this world (W2-J §5's discipline: the transport, never a
Hodge-content win). -/
theorem canonical_twelvePoint_orbitLaw_of_hcl_at_honest (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hcl : ∀ p : ℕ, inp.cycleClass twelvePointWorld p =
      cycleClassAlong GSTTwelvePointHodgeData.twelvePointHodgeData
        (hA.trans GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq.symm) p) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  canonical_twelvePoint_orbitLaw_of_hcl inp
    GSTTwelvePointHodgeData.twelvePointHodgeData
    GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq
    GSTTwelvePointLawLanding.twelvePoint_law
    (hA.trans GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq.symm) hcl

/-! ## §3 The projective world: the FL-H2 analogue is closed -/

/-- **THE HONEST AMBIENT BIGRADING IS PURE AT EVERY WEIGHT.**  The
`(p,p)`-component of the constructed wave-9 ambient row is `⊤` — the purity
receipt at the record spelling, through the corpus's own receipts
(`theProjectiveHodgeBigrading_bigrading`, `:361-363`; `g0B_projective_row`,
`:382-386`).  This is the CLOSED face of the projective transport: no
gate is consumed. -/
theorem projectiveHodgeBigrading_pp (n p : ℕ) :
    (theProjectiveHodgeBigrading.bigrading n p).ppComponent = ⊤ := by
  rw [theProjectiveHodgeBigrading_bigrading]
  exact (g0B_projective_row n p).1

private theorem pure_from_along {V : SmoothProjectiveComplexScheme}
    {A : AnalytificationData V} (D : HodgeBigradedBettiData V)
    (h : D.analytification = A) (p : ℕ)
    (hp : (GSTCanonicalOrbitLaws.hodgeBigradingAlong D h.symm p).ppComponent = ⊤) :
    (D.hodgeBigrading p).ppComponent = ⊤ := by
  subst A
  rw [GSTCanonicalOrbitLaws.hodgeBigradingAlong_rfl] at hp
  exact hp

/-- **THE PJ-PURITY ROW: THE IDENTIFICATION FROM THE RECORD'S PURITY
ALONE.**  At the projective world, against any datum whose bigrading field
is the constructed wave-9 pure one (both honest ambient datums qualify —
the two instantiations below): if the INPUT RECORD's decomposition is pure
at a weight, the `hbig` face at that weight is a THEOREM — the purity
rigidity (W2-J §0), with the honest side's purity read through the
Along-cast (§0).  NO fiber-span gate: the FL-H2 analogue is already a
theorem at ℙⁿ. -/
theorem projective_hbig_of_purity (n : ℕ) (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData (projectiveWorld n))
    (hDA : D.analytification = projectiveWorldAnalytification n)
    (hDbig : ∀ q : ℕ,
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hDA.symm q = theProjectiveHodgeBigrading.bigrading n q)
    (hA : inp.analytification (projectiveWorld n) = D.analytification)
    (hpure : ∀ q : ℕ,
      (inp.hodgeBigrading (projectiveWorld n) q).ppComponent = ⊤) :
    ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      hodgeBigradingAlong D hA q := by
  intro q
  refine hbig_of_pure_at_any_world inp D hA q (hpure q) ?_
  refine ppComponent_hodgeBigradingAlong_of_pure D hA q ?_
  apply pure_from_along D hDA q
  rw [hDbig q]
  exact projectiveHodgeBigrading_pp n q

/-- **PJ-PURITY AT THE CONSTRUCTED-BIGRADING CARRIER.**  The §3 row at
`projectivePureDatum n` (the gate-free carrier of the constructed
bigrading, `GSTGraphLetterLiaisonModelWorlds.lean:261-264`): the
identification at EVERY weight from the record's purity alone.  This is
exactly the `hbig` premise `canonical_projective_liaison`
(`GSTGraphLetterLiaisonModelWorlds.lean:942-948`) consumes — that row's
premise is now a named two-input theorem, not a free variable. -/
theorem projective_hbig_pureDatum_of_purity (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n)
    (hpure : ∀ q : ℕ,
      (inp.hodgeBigrading (projectiveWorld n) q).ppComponent = ⊤) :
    ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      hodgeBigradingAlong (projectivePureDatum n) hA q :=
  projective_hbig_of_purity n inp (projectivePureDatum n)
    (projectivePureDatum_analytification n) (fun q => by rw [hodgeBigradingAlong_rfl]; exact projectivePureDatum_hodgeBigrading n q) hA hpure

/-- **PJ-PURITY AT THE AMBIENT GENUINE DATUM.**  The G0-C-carrying twin:
the same row at `ambientGenuineDatum n D'`
(`GSTG0DebtPn.lean:224-251`, the class map rides the
`AmbientLinearSubspaceClassData` gate) — the bigrading field is the same
constructed pure one (`ambientGenuineDatum_hodgeBigrading`, `:240-244`). -/
theorem projective_hbig_ambientDatum_of_purity (n : ℕ) (inp : ClassicalG0Inputs)
    (D' : AmbientLinearSubspaceClassData)
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n)
    (hpure : ∀ q : ℕ,
      (inp.hodgeBigrading (projectiveWorld n) q).ppComponent = ⊤) :
    ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      hodgeBigradingAlong (ambientGenuineDatum n D') hA q :=
  projective_hbig_of_purity n inp (ambientGenuineDatum n D')
    (ambientGenuineDatum_analytification n D') (fun q => by rw [hodgeBigradingAlong_rfl]; exact ambientGenuineDatum_hodgeBigrading n D' q) hA hpure

/-- **THE FL-SHAPE AT ℙⁿ: PJ-PURITY BELOW THE CUTOFF + PJ-VANISH ABOVE.**
The transported composite: weight `0` free (the one-slot rigidity); `1 ≤ p ≤ n`
the record's purity face (PJ-PURITY — the honest side is constructed, §3);
`n < p` the vanishing face through the ambient gate (PJ-VANISH =
`AmbientProjectiveCohomologyData.vanishing`, `GSTG0DebtPn.lean:170-172`).
This is the exact finite-line composite shape
(`finiteLine_hbig_of_gates`, W2-J §3) with the fiber face CLOSED and the
vanishing face gated on the AMBIENT computation — the two classical inputs
ℙⁿ actually owes. -/
theorem projective_hbig_of_gates (n : ℕ) (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData (projectiveWorld n))
    (hDA : D.analytification = projectiveWorldAnalytification n)
    (hDbig : ∀ q : ℕ,
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hDA.symm q = theProjectiveHodgeBigrading.bigrading n q)
    (hA : inp.analytification (projectiveWorld n) = D.analytification)
    (hpure : ∀ q : ℕ, 1 ≤ q → q ≤ n →
      (inp.hodgeBigrading (projectiveWorld n) q).ppComponent = ⊤)
    (B : AmbientProjectiveCohomologyData) :
    ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      hodgeBigradingAlong D hA q := by
  intro q
  rcases q with _ | q'
  · exact hbig_zero_free_at_any_world inp D hA
  · by_cases hle : q' + 1 ≤ n
    · refine hbig_of_pure_at_any_world inp D hA (q' + 1)
        (hpure (q' + 1) (by omega) hle) ?_
      refine ppComponent_hodgeBigradingAlong_of_pure D hA (q' + 1) ?_
      apply pure_from_along D hDA (q' + 1)
      rw [hDbig (q' + 1)]
      exact projectiveHodgeBigrading_pp n (q' + 1)
    · exact hbig_of_vanishing_at_any_world inp D hA (q' + 1)
        (by rw [hA, hDA]; exact B.vanishing n (q' + 1) (by omega))

/-- **THE GATE COMPOSITE AT THE CONSTRUCTED-BIGRADING CARRIER.** -/
theorem projective_hbig_pureDatum_of_gates (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n)
    (hpure : ∀ q : ℕ, 1 ≤ q → q ≤ n →
      (inp.hodgeBigrading (projectiveWorld n) q).ppComponent = ⊤)
    (B : AmbientProjectiveCohomologyData) :
    ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      hodgeBigradingAlong (projectivePureDatum n) hA q :=
  projective_hbig_of_gates n inp (projectivePureDatum n)
    (projectivePureDatum_analytification n)
    (fun q => by rw [hodgeBigradingAlong_rfl]; exact projectivePureDatum_hodgeBigrading n q) hA hpure B

/-- **THE GATE COMPOSITE AT THE AMBIENT GENUINE DATUM.** -/
theorem projective_hbig_ambientDatum_of_gates (n : ℕ) (inp : ClassicalG0Inputs)
    (D' : AmbientLinearSubspaceClassData)
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n)
    (hpure : ∀ q : ℕ, 1 ≤ q → q ≤ n →
      (inp.hodgeBigrading (projectiveWorld n) q).ppComponent = ⊤)
    (B : AmbientProjectiveCohomologyData) :
    ∀ q : ℕ, inp.hodgeBigrading (projectiveWorld n) q =
      hodgeBigradingAlong (ambientGenuineDatum n D') hA q :=
  projective_hbig_of_gates n inp (ambientGenuineDatum n D')
    (ambientGenuineDatum_analytification n D')
    (fun q => by rw [hodgeBigradingAlong_rfl]; exact ambientGenuineDatum_hodgeBigrading n D' q) hA hpure B

/-! ## §4 The packaging payoffs (the seam consumed where it was a premise) -/

/-- **BOTH CONJECTURE FORMS AT THE TWELVE-POINT WORLD, FROM `hA + hcl`
ALONE.**  The W2-J §5 target-content discipline at the twelve-point
world: with the `hbig` face a THEOREM (§2) and the honest law UNCONDITIONAL
(`twelvePoint_law`), the orbit law — and therefore both Hodge-conclusion
forms — rides exactly the two identifications that carry content at this
world.  The identification layer's residue here is the cycle-class face;
any packaging claim at this world cites this theorem, never a silently
assumed `hbig`. -/
theorem canonical_twelvePoint_everyHodge_of_hcl (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hcl : ∀ p : ℕ, inp.cycleClass twelvePointWorld p =
      cycleClassAlong GSTTwelvePointHodgeData.twelvePointHodgeData
        (hA.trans GSTTwelvePointHodgeData.twelvePointHodgeData_analytification_eq.symm) p) :
    EveryHodgeClassIsRationalAlgebraic
        (canonicalGenuineFamilyOf inp twelvePointWorld) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  ⟨exactHodge_of_one_GST_fold_orbit
      (canonical_twelvePoint_orbitLaw_of_hcl_at_honest inp hA hcl),
    finiteRationalCombination_of_one_GST_fold_orbit
      (canonical_twelvePoint_orbitLaw_of_hcl_at_honest inp hA hcl)⟩

/-- **BOTH CONJECTURE FORMS AT THE FINITE-POINT WORLD, FROM `hA + hgenuine`
ALONE.**  The finite-point entry of the map: the packaging row there
(`canonical_finitePoint_orbitLaw`,
`GSTFinitePointCapacityAssembly.lean:855-863`) never consumed a `hbig`
premise — and §1 proves WHY: the bigrading face is free at this world.  The
content rides the weight-`0` class-map identification alone.  Stated for
the map's completeness; every input is a landed row plus §1's verdict. -/
theorem canonical_finitePoint_everyHodge_of_hgenuine (M : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M + 1)) =
      finitePointAnalytification (M + 1))
    (hgenuine : inp.cycleClass (finitePointWorld (M + 1)) 0 =
      zeroCycleClassAlong M hA) :
    EveryHodgeClassIsRationalAlgebraic
        (canonicalGenuineFamilyOf inp (finitePointWorld (M + 1))) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (canonicalGenuineFamilyOf inp (finitePointWorld (M + 1))) :=
  ⟨exactHodge_of_one_GST_fold_orbit
      (canonical_finitePoint_orbitLaw M inp hA hgenuine),
    finiteRationalCombination_of_one_GST_fold_orbit
      (canonical_finitePoint_orbitLaw M inp hA hgenuine)⟩

/-- **THE CANONICAL ORBIT LAW AT ℙⁿ, FROM THE AMBIENT GATES + THE TWO
IDENTIFICATIONS.**  The packaging seam's projective row: the honest law at
the ambient genuine datum (the `hlaw` premise — named, not assumed: the
landed ambient law `ambientProjectiveChart_orbitLaw` lives at
`ambientProjectiveChartDatum n κ`, a DIFFERENT datum, so the law at the
G0-C-carrying `ambientGenuineDatum n D'` rides as the explicit premise),
the §3 gate composite for the bigrading face (PJ-PURITY below the cutoff
+ PJ-VANISH above, through `AmbientProjectiveCohomologyData`), and the
cycle-class identification — the three wave-11 field equations, with the
first one CONSTRUCTED from the gates.  The residue of the identification
layer at ℙⁿ is exactly: the record's purity, the ambient computation,
and `hcl`. -/
theorem canonical_projective_orbitLaw_of_gates (n : ℕ) (inp : ClassicalG0Inputs)
    (D' : AmbientLinearSubspaceClassData)
    (hlaw : NativeGSTSingleFoldOrbitLaw (projectiveWorld n)
      (ambientGenuineDatum n D'))
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n)
    (hpure : ∀ q : ℕ, 1 ≤ q → q ≤ n →
      (inp.hodgeBigrading (projectiveWorld n) q).ppComponent = ⊤)
    (B : AmbientProjectiveCohomologyData)
    (hcl : ∀ q : ℕ, inp.cycleClass (projectiveWorld n) q =
      cycleClassAlong (ambientGenuineDatum n D') hA q) :
    NativeGSTSingleFoldOrbitLaw (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) :=
  canonical_orbitLaw_of_identification inp (ambientGenuineDatum n D') hlaw hA
    (projective_hbig_ambientDatum_of_gates n inp D' hA hpure B) hcl

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check ppComponent_hodgeBigradingAlong_of_pure
#check hbig_free_of_positiveDegree_vanishing
#check finitePoint_hbig
#check finitePoint_hbig_honest
#check finitePoint_hbig_honest'
#check twelvePoint_hbig
#check twelvePoint_hbig_honest
#check twelvePoint_hbig_honest'
#check canonical_twelvePoint_orbitLaw_of_hcl
#check canonical_twelvePoint_orbitLaw_of_hcl_at_honest
#check projectiveHodgeBigrading_pp
#check projective_hbig_of_purity
#check projective_hbig_pureDatum_of_purity
#check projective_hbig_ambientDatum_of_purity
#check projective_hbig_of_gates
#check projective_hbig_pureDatum_of_gates
#check projective_hbig_ambientDatum_of_gates
#check canonical_twelvePoint_everyHodge_of_hcl
#check canonical_finitePoint_everyHodge_of_hgenuine
#check canonical_projective_orbitLaw_of_gates

#print axioms ppComponent_hodgeBigradingAlong_of_pure
#print axioms hbig_free_of_positiveDegree_vanishing
#print axioms finitePoint_hbig
#print axioms finitePoint_hbig_honest
#print axioms finitePoint_hbig_honest'
#print axioms twelvePoint_hbig
#print axioms twelvePoint_hbig_honest
#print axioms twelvePoint_hbig_honest'
#print axioms canonical_twelvePoint_orbitLaw_of_hcl
#print axioms canonical_twelvePoint_orbitLaw_of_hcl_at_honest
#print axioms projectiveHodgeBigrading_pp
#print axioms projective_hbig_of_purity
#print axioms projective_hbig_pureDatum_of_purity
#print axioms projective_hbig_ambientDatum_of_purity
#print axioms projective_hbig_of_gates
#print axioms projective_hbig_pureDatum_of_gates
#print axioms projective_hbig_ambientDatum_of_gates
#print axioms canonical_twelvePoint_everyHodge_of_hcl
#print axioms canonical_finitePoint_everyHodge_of_hgenuine
#print axioms canonical_projective_orbitLaw_of_gates

end GSTHbigSeamModelWorlds

end -- noncomputable section

/-
MODULE STATUS (Strike G2-10 — the hbig seam transported at the model
worlds).

Delivered: the FL-decomposition of the packaging gate `hbig`, transported
world by world — at the finite-point and twelve-point worlds the ENTIRE
gate is a THEOREM (the discrete-world row; every positive-weight face is
the constructed vanishing face); at the projective world the FL-H2
analogue is CLOSED UNCONDITIONALLY (the honest side is the constructed
pure bigrading, `(p,p)`-component `⊤` at every weight) and the composite
reduces to PJ-PURITY (below the cutoff / all weights) + PJ-VANISH (the
ambient gate, above the cutoff); at the finite-line world the landed W2-J
decomposition stands, cited, with FL-VANISH's group-vs-fiber verdict
recorded.  The packaging payoffs: the twelve-point canonical row with its
`hbig` premise DISCHARGED (honest pair: `hA + hcl` alone), the twelve-point
and finite-point both-forms target-content receipts, and the projective
canonical row assembled from the ambient gates.  ZERO placeholder tokens,
ZERO kernel-bridging tactics, ZERO new axioms; the expected receipt of
every `#print axioms` above is the campaign's standard three-entry set
`[propext, Classical.choice, Quot.sound]` (the transports ride the consumed
laws' own axiom sets).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):

* (P1) `ppComponent_hodgeBigradingAlong_of_pure`'s body: `subst hA` then the
  melt-bridge `have h2 : hodgeBigradingAlong D hA p = D.hodgeBigrading p :=
  hodgeBigradingAlong_rfl D p; rw [h2]; exact hDpure` — the W6-G melt
  discipline (`GSTGraphLetterLiaisonModelWorlds.lean:811-836`): after the
  subst the `have` type-checks the `_rfl` receipt's value by proof
  irrelevance at default transparency, and the `rw` then matches
  SYNTACTICALLY.  If the `have`-ascription stalls: `cases hA` instead of
  `subst hA`, or replace the `have` by
  `rw [show hodgeBigradingAlong D hA p = D.hodgeBigrading p from
    hodgeBigradingAlong_rfl D p]`.  NEVER restate the lemma as a
  cross-carrier equation (the cast lives over the `A`-carrier, the field
  over the `D.analytification`-carrier — the `Eq` does not elaborate; the
  `⊤`-valued form above is the only legal spelling, exactly as W2-J's
  `hbig_of_pure_at_any_world` consumes its `h₂`).
* (P2) The three `by omega` side goals (`2 * (q + 1) ≠ 0`, `1 ≤ q' + 1`,
  `n < q' + 1`): the primary route is the corpus's own idiom at the IDENTICAL
  side-goal shapes, CI-green (`GSTGraphLetterLiaisonModelWorlds.lean:921,933`).
  Fallbacks, all corpus-attested at the pin: `2 * (q + 1) ≠ 0` by
  `Nat.mul_ne_zero (n := 2) (by decide) (by positivity)`-style or
  `Nat.eq_zero_of_mul_eq_zero`-free `by positivity`; `1 ≤ q' + 1` by
  `Nat.one_le_iff_ne_zero.mpr (by positivity)`
  (`GSTOwnerPrimeJetCollision.lean:320`); `n < q' + 1` by
  `rcases Nat.lt_or_ge n (q' + 1) with h | h` (`GSTTowerAxis.lean:77`,
  `GSTClimbInfiniteFamily.lean:484`).
* (P3) The honest'-form transport compositions
  (`hA.trans receipt.symm`): all types are SYNTACTIC — the receipts are
  `rfl`-proved equalities between the datum's analytification and the
  honest analytification.  If the explicit-`N` application of
  `finitePointHodgeData_analytification_eq` stalls, drop the explicit
  argument and let the unifier infer it from the expected type.
* (P4) The projective instantiation statements (`hA` pinned at
  `projectiveWorldAnalytification n` against the Along-cast's
  `A = (reducible datum).analytification` binder): the W6-G CI-green
  precedent (`GSTGraphLetterLiaisonModelWorlds.lean:942-960` — the same
  reducible-datum unification).  Fallback: pass
  `hA.trans (projectivePureDatum_analytification n).symm` (resp.
  `(ambientGenuineDatum_analytification n D').symm`) explicitly, as the
  honest'-forms of §1/§2 do.
* (P5) `projectiveHodgeBigrading_pp`'s `rw` chain
  (`theProjectiveHodgeBigrading_bigrading` then `(g0B_projective_row n p).1`):
  both receipts are `rfl`-proved, so the direct route
  `exact purePPBigrading_ppComponent _ p` (default-transparency delta of
  the record projection) is the recorded drop-in if the `rw` key fails.
* (REG) Registration: append `"GSTHbigSeamModelWorlds"` to the roots list
  of `GSTHodgeProofSpineLib` (lakefile.toml, the list carrying
  `"GSTG0IdentificationSeam"` at :2175), double-register in
  `GSTSourceConstructionLib` + its workflow trigger list per
  REGISTRATION-RECIPE §4, `git add` the module BEFORE the inventory regen
  (`python3 scripts/gst-proof/import-map.py --format inventory >
  research/proof-assembly/module-inventory.md`), ONE commit, ONE push —
  the sequencing law (burned at ea4c173).  T1 alert: the import cone
  carries the `GSTTwelvePoint*` chain (via `GSTTwelvePointHodgeData`,
  `GSTTwelvePointCohomology`, `GSTTwelvePointLawLanding` — and already via
  the seam's own `GSTCanonicalOrbitLaws` closure, taint 393); legal ONLY
  as a spine-lib ROOT; NEVER add `import GSTHbigSeamModelWorlds` to an
  ACTIVE/DIAGNOSTICS lane entry.  Verdict read: `Built
  GSTHbigSeamModelWorlds` must appear in `gst-proof-spine.log`.
-/
