import Mathlib
import GSTHbigSeamTransports
import GSTG0IdentificationSeam
import GSTCanonicalOrbitLaws
import GSTCanonicalGenuineFamily
import GSTProjectiveHodgeBigrading
import GSTFinitePointHodgeData
import GSTHodgeSingleHypothesisOrbitCore
import GSTClassicalHodgeExactClayStatement

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R9-V18 — THE FL-VANISH ROW: THE HBIG SEAM TRANSPORTS AT ARBITRARY V

**Strike R9-V18 of the wave-29 swarm** (Front V, row 18: "the FL-VANISH row
(hbig seam transports at arbitrary V; FL-PURITY/FL-H2/FL-VANISH)").  The
wave-27 C07 strike (`GSTHbigSeamTransports`, the M1 row) killed the W2-J
seam's FL-decomposition of the packaging gate

`hbig : ∀ p, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p`

AT THE MODEL WORLDS — finite-point, twelve-point, projective, finite-line.
THIS module generalizes the kill to **ARBITRARY `V`**: any smooth projective
complex scheme of the canonical family, any honest datum `D`, any input
record `inp`.  No world is named anywhere below.  The three faces, killed
one by one at the arbitrary world:

## FL-PURITY — DEAD AT ARBITRARY V (a derived row, never a gate)

The record's purity face `(inp.hodgeBigrading V p).ppComponent = ⊤` is a
THEOREM of two strictly-weaker named inputs, both already landing gear:

* the **purePP identification** (`hid`: the record's weight-`p` field IS the
  constructed pure-`(p,p)` row of the record's OWN analytification's degree-`2p`
  cohomology — the transport-free field equation, `rfl` at the assembled record
  of the C05 front) — C07's `FL_PURITY_of_purePPIdentification`
  (`GSTHbigSeamTransports.lean:239-246`) ALREADY kills the purity face at
  arbitrary `V`; §0 of this module kills the FIBER face from the same
  identification (`FL_H2_of_purePPIdentification`, through the generic
  purePP fiber law `rationalHodgeSubspace_purePP_eq_top`,
  `GSTProjectiveHodgeBigrading.lean:162-166`);
* or the **fiber-detects-purity converse** of W2-J §0
  (`ppComponent_of_rationalHodgeSubspace_top`, `GSTG0IdentificationSeam.lean:234-272`)
  fed by FL-H2 — the collapse route the line world rode
  (`line_FL_PURITY_of_FL_H2_assembled`'s engine, now at every world).

THE THREE FL GATES ARE TWO AT ARBITRARY V: FL-H2 and FL-VANISH.

## FL-H2 — THE LIVE-WEIGHT GATE, BOTH SPELLINGS KILLED FROM WEAKER INPUT

FL-H2 is the honest-fiber face `rationalHodgeSubspace (…) = ⊤`.  At the
arbitrary world it enters in exactly two spellings, and both are derived
where the corpus constructs:

* at the HONEST CAST (`hodgeBigradingAlong D hA p`): from the datum's own
  purity — §0's `FL_H2_of_pureDatum` (the arbitrary-V twin of C07's
  `projective_FL_H2_of_cast`, `:295-302`; the wave-9 purity receipt read
  through the cast blade `ppComponent_hodgeBigradingAlong_of_pure`,
  `:214-225`);
* at the RECORD's own field: from the purePP identification — §0's
  `FL_H2_of_purePPIdentification` (the fiber face of the C07 purity kill).

The §1 live-weight transports then fire in three twin routes: purePP-ID +
datum purity (the ℙⁿ route at arbitrary V), purePP-ID + FL-H2 (the
line-world route at arbitrary V), and the fiber transport + FL-H2 alone
(the collapse master — FL-PURITY never appears).

## FL-VANISH — THE DEAD-WEIGHT GATE, THE ROW'S TITLE FACE

At the model worlds the vanishing face was CONSTRUCTED at the discrete
worlds (`finitePointCohomology_subsingleton`,
`twelvePointCohomology_subsingleton`) and named as the ambient gate above
the ℙⁿ cutoff (`AmbientProjectiveCohomologyData.vanishing`).  At ARBITRARY
`V` the vanishing is the NAMED classical gate

`hvan : Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))`

(the M-ledger's row-7 shape — the honest GROUP vanishing of the record's own
analytification at the dead weights; the M3 line dead column's gate, now at
every world) — and W2-J's dead-carrier rigidity
(`hbig_of_vanishing_at_any_world`, `GSTG0IdentificationSeam.lean:295-301`)
eats it verbatim.  §2 assembles the composite: the FULL `hbig` at ANY world,
weight by weight, from the live/dead partition of the weights — the
live weights ride the FL-H2-shape inputs, the dead weights ride FL-VANISH,
weight `0` is free (the one-slot rigidity).  Four composites: the two
partition masters (`live : ℕ → Prop` — the arbitrary-V world's own weight
structure as DATA) and their two cutoff twins (`n : ℕ` — the exact
`projective_hbig_of_cutoffGates` shape with the cutoff as a parameter).

## THE PAYOFF — THE PACKAGING SEAM CLOSES AT EVERY WORLD

§3 fires the generic packaging engine
(`canonical_orbitLaw_of_identification`, `GSTCanonicalOrbitLaws.lean:196-218`)
at the constructed `hbig`: the canonical orbit law at ARBITRARY `V` from
the FL gates + the cycle-class identification (`hcl` — the C01/C05 front,
NOT this seam), and the W2-J §5 target-content receipt at every world: BOTH
conjecture forms of the canonical genuine family at `V` from the named
gates.  The model-world payoffs
(`canonical_finiteLine_orbitLaw_of_gates`,
`canonical_twelvePoint_orbitLaw_of_hcl`,
`canonical_projective_orbitLaw_of_gates`) are the world-pinned instances of
this row.

## THE NAMED-OPEN LEDGER (each surviving gate, its grade, its route)

| Gate (arbitrary V) | Consumed as | Grade | Construction route |
|---|---|---|---|
| FL-H2 at the honest cast | `hH2` in §1/§2 | classical-unimplemented | the honest point classes span the live cohomology (the Mayer–Vietoris core at the line world; the ambient fiber at ℙⁿ); DERIVED from the datum's purity where the corpus constructs (§0 `FL_H2_of_pureDatum`) |
| FL-VANISH at the dead weights | `hvan` in §2 | classical-unimplemented — GROUP-level | the honest `H^{2p}(V^an) = 0` at the dead weights (the M-ledger row 7; at the model worlds constructed by the discrete engines; at arbitrary V the named per-world classical vanishing — the finite-line twin is one Mayer–Vietoris computation) |
| the datum's own purity | `hpureD` in §1/§2 | classical-unimplemented (honest side) | the true Hodge decomposition of `V` is pure at the live weights (G0-B's `E₁`-degeneration; CONSTRUCTED at ℙⁿ by the wave-9 row, named here at arbitrary V) |
| the purePP identification | `hid` in §1/§2 | transport receipt | the assembled record's field equation — `rfl` at the model-assembled record of the C05 front |
| the fiber transport | `hfib` in §2 | transport receipt | the record's fiber = the honest cast's fiber; CONSTRUCTED at the model worlds from the span receipts (`finiteLine_honestFiber_eq_span` + `rationalHodgeSubspace_span_eq`) |
| `hcl` (the cycle-class face) | `hcl` in §3 | classical-unimplemented (the C01/C05 front) | the fundamental-class identifications FL-C0/FL-C1 — ANOTHER front's row, carried openly, never assumed away |

## HONESTY LEDGER

Identification layer only: NO new geometry, NO new cohomology computed, NO
capacity content, NO surjectivity statement, NO claim that any named gate
is discharged, NO restatement of a landed theorem under a new name (every
landed arbitrary-V row — `hbig_zero_free_at_any_world`,
`hbig_of_vanishing_at_any_world`, `hbig_of_pure_at_any_world`,
`ppComponent_of_rationalHodgeSubspace_top`,
`ppComponent_hodgeBigradingAlong_of_pure`,
`FL_PURITY_of_purePPIdentification`,
`hbig_free_of_positiveDegree_vanishing`,
`rationalHodgeSubspace_of_top`,
`rationalHodgeSubspace_purePP_eq_top` — is CONSUMED, never restated).  Every
theorem either (i) proves a field identification from named non-target-shaped
hypotheses, or (ii) is a one-line composition of kernel-checked corpus rows.
ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new assumptions,
ZERO decision-procedure escapes.

THE TWELVE-POINT IMPORT SITUATION (T1, the GSTModelWorldClosure precedent):
this module's import cone carries the `GSTTwelvePoint*` chain (inherited
from `GSTHbigSeamTransports`); it lands as a spine-lib ROOT and is NEVER an
import of any ACTIVE/DIAGNOSTICS lane entry.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTProjectiveHodgeBigrading
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTG0IdentificationSeam
open GSTHbigSeamTransports
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeExactClayStatement

namespace GSTFLVanishArbitrary

/-! ## §0 The two record-side blades (the FL-H2 faces, killed from weaker input) -/

/-- **THE RECORD'S FIBER FACE, KILLED BY THE PUREPP IDENTIFICATION.**  If the
input record's weight-`p` field IS the constructed pure-`(p,p)` row of the
record's own analytification's degree-`2p` cohomology (the transport-free
field equation `hid`, `rfl` at the model-assembled record of the C05 front),
then the record's rational Hodge fiber is EVERYTHING — the generic purePP
fiber law (`rationalHodgeSubspace_purePP_eq_top`,
`GSTProjectiveHodgeBigrading.lean:162-166`) read at the record's spelling.
This is the FIBER twin of C07's purity kill
(`FL_PURITY_of_purePPIdentification`,
`GSTHbigSeamTransports.lean:239-246`): the same identification kills BOTH
record-side faces of the seam at ARBITRARY `V`, and FL-PURITY then follows
from FL-H2 by W2-J's fiber-detects-purity converse without ever being named
as a gate. -/
theorem FL_H2_of_purePPIdentification
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (p : ℕ)
    (hid : inp.hodgeBigrading V p =
      purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p))
        (2 * p)) :
    rationalHodgeSubspace (inp.hodgeBigrading V p) = ⊤ := by
  rw [hid]
  exact rationalHodgeSubspace_purePP_eq_top _ p

/-- **THE HONEST CAST'S FIBER FACE, KILLED BY THE DATUM'S OWN PURITY.**  The
FL-H2 analogue at ARBITRARY `V`: if the honest datum `D`'s own weight-`p`
decomposition is pure (`(p,p)`-component `⊤` — the honest-side classical
input, CONSTRUCTED at ℙⁿ by the wave-9 row, named here at the arbitrary
world), then the rational Hodge fiber of the transported bigrading
`hodgeBigradingAlong D hA p` is everything — the datum's purity read through
the cast blade (`ppComponent_hodgeBigradingAlong_of_pure`,
`GSTHbigSeamTransports.lean:214-225`) feeding the corpus's own fiber law
(`rationalHodgeSubspace_of_top`, `GSTFinitePointHodgeData.lean:348-352`).
The arbitrary-`V` twin of C07's `projective_FL_H2_of_cast` (`:295-302`) —
at ℙⁿ the premise is a theorem, at the arbitrary world it is the named
honest-side gate. -/
theorem FL_H2_of_pureDatum
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification) (p : ℕ)
    (hpureD : (D.hodgeBigrading p).ppComponent = ⊤) :
    rationalHodgeSubspace (hodgeBigradingAlong D hA p) = ⊤ :=
  GSTFinitePointHodgeData.rationalHodgeSubspace_of_top _
    (ppComponent_hodgeBigradingAlong_of_pure D hA p hpureD)

/-! ## §1 The live-weight transports (three twin routes, FL-PURITY nowhere) -/

/-- **THE LIVE WEIGHT, ROUTE ONE — PUREPP IDENTIFICATION + THE DATUM'S
PURITY.**  The `hbig` face at any live weight of ANY world, from two named
non-target-shaped inputs: the purePP identification `hid` (the record-side
assembly receipt) and the datum's own purity `hpureD` (the honest-side
classical gate).  FL-PURITY is DERIVED (C07's kill), the honest side's purity
is transported through the cast (C07's blade), the W2-J purity rigidity
(`hbig_of_pure_at_any_world`, `GSTG0IdentificationSeam.lean:307-313`) closes
the identification.  The arbitrary-`V` composite of C07's
`projective_hbig_of_purePPIdentification` (`:271-282`) — there the honest
purity was CONSTRUCTED at ℙⁿ, here it is the named gate the model worlds
discharge. -/
theorem hbig_of_purePPIdentification_of_pureDatum
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification) (p : ℕ)
    (hid : inp.hodgeBigrading V p =
      purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p))
        (2 * p))
    (hpureD : (D.hodgeBigrading p).ppComponent = ⊤) :
    inp.hodgeBigrading V p = hodgeBigradingAlong D hA p :=
  hbig_of_pure_at_any_world inp D hA p
    (FL_PURITY_of_purePPIdentification inp p hid)
    (ppComponent_hodgeBigradingAlong_of_pure D hA p hpureD)

/-- **THE LIVE WEIGHT, ROUTE TWO — PUREPP IDENTIFICATION + FL-H2 AT THE
CAST.**  The same face, with the honest side riding FL-H2 instead of the
datum's purity: the fiber-detects-purity converse
(`ppComponent_of_rationalHodgeSubspace_top`, W2-J §0) closes the cast's
side from the fiber gate alone.  The arbitrary-`V` twin of the line-world
composite `line_hbig_one_of_assembly`
(`GSTHbigSeamTransports.lean:344-357`) — at the assembled record the
weight-`p` identification costs the assembly receipt `hid` plus EXACTLY ONE
classical gate, FL-H2. -/
theorem hbig_of_purePPIdentification_of_FL_H2
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification) (p : ℕ)
    (hid : inp.hodgeBigrading V p =
      purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p))
        (2 * p))
    (hH2 : rationalHodgeSubspace (hodgeBigradingAlong D hA p) = ⊤) :
    inp.hodgeBigrading V p = hodgeBigradingAlong D hA p :=
  hbig_of_pure_at_any_world inp D hA p
    (FL_PURITY_of_purePPIdentification inp p hid)
    (ppComponent_of_rationalHodgeSubspace_top _ hH2)

/-- **THE LIVE WEIGHT, ROUTE THREE — THE FIBER TRANSPORT + FL-H2 ALONE
(THE COLLAPSE MASTER).**  The weakest inputs that close a live weight at
the arbitrary world: the fiber transport `hfib` (the record's rational
Hodge fiber = the honest cast's fiber — a strictly-fiber-level transport,
CONSTRUCTED at the model worlds from the span receipts
`finiteLine_honestFiber_eq_span` + `rationalHodgeSubspace_span_eq`, never
classical) and FL-H2 at the cast.  BOTH sides' purity is DERIVED from
FL-H2 (`ppComponent_of_rationalHodgeSubspace_top`), and the W2-J purity
rigidity closes the identification.  FL-PURITY appears NOWHERE — the
`line_FL_PURITY_of_FL_H2_assembled` collapse (`:317-336`) is this row's
world-pinned instance, with the span receipts playing `hfib`. -/
theorem hbig_of_FL_H2_of_fiberIdentification
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification) (p : ℕ)
    (hfib : rationalHodgeSubspace (inp.hodgeBigrading V p) =
      rationalHodgeSubspace (hodgeBigradingAlong D hA p))
    (hH2 : rationalHodgeSubspace (hodgeBigradingAlong D hA p) = ⊤) :
    inp.hodgeBigrading V p = hodgeBigradingAlong D hA p :=
  hbig_of_pure_at_any_world inp D hA p
    (ppComponent_of_rationalHodgeSubspace_top _ (hfib.trans hH2))
    (ppComponent_of_rationalHodgeSubspace_top _ hH2)

/-! ## §2 THE FL-DECOMPOSITION COMPOSITE AT ARBITRARY V — FL-H2 at the live
weights, FL-VANISH at the dead weights, `p = 0` free -/

/-- **THE ARBITRARY-V FL-DECOMPOSITION, PUREPP ROUTE (THE PARTITION
MASTER).**  The full packaging gate `hbig` at ANY world, at EVERY weight at
once, from the arbitrary world's own live/dead weight partition (the
predicate `live` is DATA — at the model worlds it is the constructed cutoff
shape; the arbitrary world's weight structure is not assumed known) and
exactly the named gates:

* weight `0`: FREE — the one-slot rigidity (`hbig_zero_free_at_any_world`,
  W2-J §1), no gate, no partition consultation;
* live weights `p ≥ 1`: the purePP identification + the datum's purity —
  FL-PURITY DERIVED (§1 route one);
* dead weights `p ≥ 1`: FL-VANISH — the record's analytification's honest
  GROUP vanishing `Subsingleton (RationalSingularCohomology
  (inp.analytification V) (2 * p))` (the M-ledger row-7 gate at the
  arbitrary world), eaten by the W2-J dead-carrier rigidity
  (`hbig_of_vanishing_at_any_world`).

THE THREE FL GATES ARE TWO AT ARBITRARY V: FL-PURITY is a derived row; the
surviving classical content is FL-H2-shaped (the purePP identification and
the datum's purity at the live weights) and FL-VANISH (the dead weights). -/
theorem hbig_of_purePP_gates_of_vanishing
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification)
    (live : ℕ → Prop)
    (hid : ∀ p : ℕ, 1 ≤ p → live p →
      inp.hodgeBigrading V p =
        purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p))
          (2 * p))
    (hpureD : ∀ p : ℕ, 1 ≤ p → live p →
      (D.hodgeBigrading p).ppComponent = ⊤)
    (hvan : ∀ p : ℕ, 1 ≤ p → ¬ live p →
      Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    ∀ p : ℕ, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p := by
  intro p
  rcases p with _ | q
  · exact hbig_zero_free_at_any_world inp D hA
  · by_cases hl : live (q + 1)
    · exact hbig_of_purePPIdentification_of_pureDatum inp D hA (q + 1)
        (hid (q + 1) (by omega) hl) (hpureD (q + 1) (by omega) hl)
    · exact hbig_of_vanishing_at_any_world inp D hA (q + 1)
        (hvan (q + 1) (by omega) hl)

/-- **THE ARBITRARY-V FL-DECOMPOSITION, FL-H2 ROUTE (THE TWO-GATE MASTER).**
The same composite with the live weights riding the collapse master (§1
route three): at every live weight the identification costs the fiber
transport `hfib` plus FL-H2 ALONE; at every dead weight, FL-VANISH.  This is
the sharpest arbitrary-V statement of the row: **the packaging gate at ANY
world is a theorem of exactly TWO named classical gates** — FL-H2 (the
honest fiber is everything, at the live weights) and FL-VANISH (the honest
group vanishes, at the dead weights) — plus transport-level receipts
(`hA`, `hfib`) that the model worlds CONSTRUCT.  FL-PURITY is gone as a
gate at every world of the canonical family. -/
theorem hbig_of_FL_H2_FL_VANISH
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification)
    (live : ℕ → Prop)
    (hfib : ∀ p : ℕ, 1 ≤ p → live p →
      rationalHodgeSubspace (inp.hodgeBigrading V p) =
        rationalHodgeSubspace (hodgeBigradingAlong D hA p))
    (hH2 : ∀ p : ℕ, 1 ≤ p → live p →
      rationalHodgeSubspace (hodgeBigradingAlong D hA p) = ⊤)
    (hvan : ∀ p : ℕ, 1 ≤ p → ¬ live p →
      Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    ∀ p : ℕ, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p := by
  intro p
  rcases p with _ | q
  · exact hbig_zero_free_at_any_world inp D hA
  · by_cases hl : live (q + 1)
    · exact hbig_of_FL_H2_of_fiberIdentification inp D hA (q + 1)
        (hfib (q + 1) (by omega) hl) (hH2 (q + 1) (by omega) hl)
    · exact hbig_of_vanishing_at_any_world inp D hA (q + 1)
        (hvan (q + 1) (by omega) hl)

/-- **THE CUTOFF TWIN, PUREPP ROUTE.**  The partition master at the
initial-segment partition `live p := p ≤ n` — the exact
`projective_hbig_of_cutoffGates` shape (`GSTHbigSeamTransports.lean:509-535`)
at ARBITRARY `V`: the cutoff `n` is a PARAMETER (data of the world's own
gate ledger), the purePP identification and the datum's purity are the
below-cutoff gates, FL-VANISH is the above-cutoff gate.  The consumer form
for every world whose live/dead structure is a dimension cutoff (every
constructed world of the corpus). -/
theorem hbig_of_purePP_gates_below_of_vanishing_above
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification) (n : ℕ)
    (hid : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      inp.hodgeBigrading V p =
        purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p))
          (2 * p))
    (hpureD : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      (D.hodgeBigrading p).ppComponent = ⊤)
    (hvan : ∀ p : ℕ, n < p →
      Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    ∀ p : ℕ, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p :=
  hbig_of_purePP_gates_of_vanishing inp D hA (fun p => p ≤ n)
    (fun p _ hp => hid p (by omega) hp)
    (fun p _ hp => hpureD p (by omega) hp)
    (fun p _ hp => hvan p (by omega))

/-- **THE CUTOFF TWIN, FL-H2 ROUTE.**  The two-gate master at the
initial-segment partition: FL-H2 below the cutoff + FL-VANISH above it —
the exact finite-line composite shape (`finiteLine_hbig_of_gates`,
`GSTG0IdentificationSeam.lean:408-422`) at ARBITRARY `V`, with FL-PURITY's
slot DERIVED everywhere.  The row the M-ledger's line dead column consumes
at every world whose cutoff is known. -/
theorem hbig_of_FL_H2_below_of_vanishing_above
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hA : inp.analytification V = D.analytification) (n : ℕ)
    (hfib : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      rationalHodgeSubspace (inp.hodgeBigrading V p) =
        rationalHodgeSubspace (hodgeBigradingAlong D hA p))
    (hH2 : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      rationalHodgeSubspace (hodgeBigradingAlong D hA p) = ⊤)
    (hvan : ∀ p : ℕ, n < p →
      Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    ∀ p : ℕ, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p :=
  hbig_of_FL_H2_FL_VANISH inp D hA (fun p => p ≤ n)
    (fun p _ hp => hfib p (by omega) hp)
    (fun p _ hp => hH2 p (by omega) hp)
    (fun p _ hp => hvan p (by omega))

/-! ## §3 THE PACKAGING PAYOFF — the seam's carried premise closes at EVERY world -/

/-- **THE CANONICAL ORBIT LAW AT ARBITRARY V, PUREPP ROUTE.**  The generic
packaging engine (`canonical_orbitLaw_of_identification`,
`GSTCanonicalOrbitLaws.lean:196-218`) fired at the §2 purePP composite: at
ANY world, from the honest law at the datum `D` (`hlaw` — named, not
assumed: the corpus's own hypothesis shape), the analytification
identification, the purePP/below-cutoff gates, FL-VANISH above the cutoff,
and the cycle-class identification `hcl` (the C01/C05 front — carried
openly, never this seam's to discharge), the canonical genuine family's
datum at `V` carries the SAME single-fold orbit law.  The arbitrary-`V`
composite of the model-world payoffs
(`canonical_finiteLine_orbitLaw_of_gates`, W2-J §3;
`canonical_projective_orbitLaw_of_gates`, G2-10 §4). -/
theorem canonical_orbitLaw_of_purePP_gates_of_vanishing
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hlaw : NativeGSTSingleFoldOrbitLaw V D)
    (hA : inp.analytification V = D.analytification) (n : ℕ)
    (hid : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      inp.hodgeBigrading V p =
        purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p))
          (2 * p))
    (hpureD : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      (D.hodgeBigrading p).ppComponent = ⊤)
    (hvan : ∀ p : ℕ, n < p →
      Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (hcl : ∀ p : ℕ, inp.cycleClass V p = cycleClassAlong D hA p) :
    NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamilyOf inp V) :=
  canonical_orbitLaw_of_identification inp D hlaw hA
    (hbig_of_purePP_gates_below_of_vanishing_above inp D hA n hid hpureD hvan) hcl

/-- **THE CANONICAL ORBIT LAW AT ARBITRARY V, FL-H2 ROUTE (THE TWO-GATE
PAYOFF).**  The same row through the two-gate master: the canonical orbit
law at ANY world from FL-H2 (below the cutoff) + FL-VANISH (above) + the
transport receipts + `hcl`.  The surviving classical content of the whole
identification layer at the arbitrary world is exactly: FL-H2, FL-VANISH,
the datum's own law, and `hcl`. -/
theorem canonical_orbitLaw_of_FL_H2_FL_VANISH
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hlaw : NativeGSTSingleFoldOrbitLaw V D)
    (hA : inp.analytification V = D.analytification) (n : ℕ)
    (hfib : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      rationalHodgeSubspace (inp.hodgeBigrading V p) =
        rationalHodgeSubspace (hodgeBigradingAlong D hA p))
    (hH2 : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      rationalHodgeSubspace (hodgeBigradingAlong D hA p) = ⊤)
    (hvan : ∀ p : ℕ, n < p →
      Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (hcl : ∀ p : ℕ, inp.cycleClass V p = cycleClassAlong D hA p) :
    NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamilyOf inp V) :=
  canonical_orbitLaw_of_identification inp D hlaw hA
    (hbig_of_FL_H2_below_of_vanishing_above inp D hA n hfib hH2 hvan) hcl

/-- **BOTH CONJECTURE FORMS AT ARBITRARY V — THE TARGET-CONTENT RECEIPT.**
The W2-J §5 discipline at EVERY world: with the orbit law assembled from
the two FL gates (§3, the FL-H2 route), the corpus's own conditional rows
(`exactHodge_of_one_GST_fold_orbit`,
`finiteRationalCombination_of_one_GST_fold_orbit`,
`GSTHodgeSingleHypothesisOrbitCore.lean:40-53`) deliver both literal Hodge
conclusion forms of the canonical genuine family at `V`.  The Hodge
statement is DERIVED — never assumed: the content rides the named gates
(`hlaw`, FL-H2, FL-VANISH, `hcl`), exactly as at the model worlds
(`canonical_twelvePoint_everyHodge_of_hcl`,
`canonical_finitePoint_everyHodge_of_hgenuine`, G2-10 §4). -/
theorem canonical_everyHodge_of_FL_H2_FL_VANISH
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs) (D : HodgeBigradedBettiData V)
    (hlaw : NativeGSTSingleFoldOrbitLaw V D)
    (hA : inp.analytification V = D.analytification) (n : ℕ)
    (hfib : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      rationalHodgeSubspace (inp.hodgeBigrading V p) =
        rationalHodgeSubspace (hodgeBigradingAlong D hA p))
    (hH2 : ∀ p : ℕ, 1 ≤ p → p ≤ n →
      rationalHodgeSubspace (hodgeBigradingAlong D hA p) = ⊤)
    (hvan : ∀ p : ℕ, n < p →
      Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (hcl : ∀ p : ℕ, inp.cycleClass V p = cycleClassAlong D hA p) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp V) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (canonicalGenuineFamilyOf inp V) :=
  ⟨exactHodge_of_one_GST_fold_orbit
      (canonical_orbitLaw_of_FL_H2_FL_VANISH inp D hlaw hA n hfib hH2 hvan hcl),
    finiteRationalCombination_of_one_GST_fold_orbit
      (canonical_orbitLaw_of_FL_H2_FL_VANISH inp D hlaw hA n hfib hH2 hvan hcl)⟩

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check FL_H2_of_purePPIdentification
#check FL_H2_of_pureDatum
#check hbig_of_purePPIdentification_of_pureDatum
#check hbig_of_purePPIdentification_of_FL_H2
#check hbig_of_FL_H2_of_fiberIdentification
#check hbig_of_purePP_gates_of_vanishing
#check hbig_of_FL_H2_FL_VANISH
#check hbig_of_purePP_gates_below_of_vanishing_above
#check hbig_of_FL_H2_below_of_vanishing_above
#check canonical_orbitLaw_of_purePP_gates_of_vanishing
#check canonical_orbitLaw_of_FL_H2_FL_VANISH
#check canonical_everyHodge_of_FL_H2_FL_VANISH

#print axioms FL_H2_of_purePPIdentification
#print axioms FL_H2_of_pureDatum
#print axioms hbig_of_purePPIdentification_of_pureDatum
#print axioms hbig_of_purePPIdentification_of_FL_H2
#print axioms hbig_of_FL_H2_of_fiberIdentification
#print axioms hbig_of_purePP_gates_of_vanishing
#print axioms hbig_of_FL_H2_FL_VANISH
#print axioms hbig_of_purePP_gates_below_of_vanishing_above
#print axioms hbig_of_FL_H2_below_of_vanishing_above
#print axioms canonical_orbitLaw_of_purePP_gates_of_vanishing
#print axioms canonical_orbitLaw_of_FL_H2_FL_VANISH
#print axioms canonical_everyHodge_of_FL_H2_FL_VANISH

end GSTFLVanishArbitrary

end -- noncomputable section

/-
MODULE STATUS (Strike R9-V18 — the FL-VANISH row: the hbig seam transports
at ARBITRARY V).

Delivered: the wave-27 C07 kill GENERALIZED — the W2-J FL-decomposition of
the packaging gate `hbig` transported to ARBITRARY `V`, no world named:

* FL-PURITY DEAD as a gate at arbitrary V: both its derivations are
  composed (the purePP-ID route, C07's own arbitrary-V kill; the FL-H2
  collapse route, W2-J's fiber-detects-purity converse) — the three FL
  gates are TWO everywhere in the canonical family;
* FL-H2 in both spellings derived from weaker input: the record's fiber
  from the purePP identification (§0, the fiber twin of the C07 purity
  kill, through the generic purePP fiber law), the honest cast's fiber
  from the datum's purity (§0, the arbitrary-V twin of the ℙⁿ cast row);
* FL-VANISH carried as the NAMED dead-weight classical gate (the honest
  GROUP vanishing at the record's own analytification — the M-ledger
  row-7 shape) and eaten by the W2-J dead-carrier rigidity;
* the live/dead partition composites: two partition masters (the
  world's weight structure as DATA) + two cutoff twins (the consumer
  form every constructed world feeds);
* the packaging payoffs at arbitrary V: the canonical orbit law and BOTH
  conjecture forms of the canonical genuine family at ANY world, from
  the named gates — the model-world payoffs are the pinned instances.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new
assumptions, ZERO decision-procedure escapes; the expected receipt of
every `#print axioms` above is the campaign's standard three-entry set
`[propext, Classical.choice, Quot.sound]` together with the consumed
corpus theorems' own sets (every consumed row is a landed
kernel-module export; no new assumption of any grade enters through any
of them).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):

* (P1) The `by omega` side goals (`1 ≤ q + 1` in the masters' gate
  applications; `n < p` from `¬ (p ≤ n)` in the cutoff twins' anonymous
  binder): the primary route is the corpus's own idiom at the IDENTICAL
  side-goal shapes, CI-green (`GSTGraphLetterLiaisonModelWorlds.lean:921`,
  `:933`; the G2-10 P2 fallback ledger).  Fallbacks: `1 ≤ q + 1` by
  `Nat.one_le_iff_ne_zero.mpr (by positivity)` (corpus-attested at the
  pin, `GSTOwnerPrimeJetCollision.lean:320`); `n < p` by
  `rcases Nat.lt_or_ge n p with h | h` (`GSTTowerAxis.lean:77`), or name
  the cutoff-master binder and pass `Nat.not_le.mp hp` directly.
* (P2) `by_cases hl : live (q + 1)` on the bare `ℕ → Prop` parameter:
  Mathlib's `by_cases` falls back to classical case analysis when no
  `Decidable` instance fires (the standard behaviour at the pin).  If the
  elaborator demands an instance: preface with
  `open Classical in` at the theorem head, or re-spell the split as
  `rcases Classical.em (live (q + 1)) with hl | hl` — the same two
  branches, no instance search.
* (P3) The cutoff twins' anonymous order-witness binders
  (`fun p _ hp => …`): the `1 ≤ p` witness is UNUSED by both routes
  (`omega` reads `hp : ¬ (p ≤ n)` alone for `n < p`); if a linter or
  binder-name capture stalls, re-spell as `fun p _hp1 hp => …` — the
  named form elaborates identically.
* (P4) The §0/§1 application-time unifications: `ppComponent_hodgeBigradingAlong_of_pure`'s implicit `A` and the seam rows' `hA` binder both unify `A := inp.analytification V` from the supplied `hA`'s type — the C07/G2-10 landing idiom (CI-green twins at the identical shape).  If a unification stretch stalls, qualify the cast as `GSTCanonicalOrbitLaws.hodgeBigradingAlong` in the stalled application (the C07 statement spelling) — never restate the row.
* (P5) `FL_H2_of_pureDatum`'s qualified fiber-law application
  (`GSTFinitePointHodgeData.rationalHodgeSubspace_of_top _ (…)`): the `_`
  unifies the bigrading from the expected type (the C07
  `projective_FL_H2_of_cast` proof body, `:300-302`, the identical
  shape).  Fallback: `exact (GSTFinitePointHodgeData.rationalHodgeSubspace_of_top
  (hodgeBigradingAlong D hA p) …)` with the bigrading explicit.
* (REG) Registration: append `"GSTFLVanishArbitrary"` to the roots list
  of `GSTHodgeProofSpineLib` (lakefile.toml, the list carrying
  `"GSTHbigSeamTransports"`), double-register in `GSTSourceConstructionLib`
  + its workflow trigger list per REGISTRATION-RECIPE §4, `git add` the
  module BEFORE the inventory regen (`python3 scripts/gst-proof/import-map.py
  --format inventory > research/proof-assembly/module-inventory.md`), ONE
  commit, ONE push — the sequencing law (burned at ea4c173).  T1 alert:
  the import cone carries the `GSTTwelvePoint*` chain (inherited from
  `GSTHbigSeamTransports`, taint 393 via the seam's own
  `GSTCanonicalOrbitLaws` closure); legal ONLY as a spine-lib ROOT; NEVER
  add `import GSTFLVanishArbitrary` to an ACTIVE/DIAGNOSTICS lane entry.
  Verdict read: `Built GSTFLVanishArbitrary` must appear in
  `gst-proof-spine.log`.
-/
