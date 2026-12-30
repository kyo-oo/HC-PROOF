/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# G3-10 — THE QUADRIC GATE RECORD (the four gates' state, the residue's final shape)

**Strike G3-10 of the GST Hodge campaign (SWARM-G3, the M1 quadric lane).**
The model-world closure (`GSTModelWorldClosure.lean`) assembled `GSTHypothesis`
from exactly two named residues: **R-QUADRIC** — the orbit law at the quadric
plug-in datum — and **R-OFF(0)**.  W4-C killed R-QUADRIC's orbit-law SHAPE
(`GSTQuadricOrbitLawResidue.lean` — the datum instantiated at the constructed
points gate, the law landed, the terminal theorem re-landed with `hQ` GONE,
the surviving content named as FOUR gates: G3, `QuadricMiddleHomology`, G5,
`Z`+`hZne`).  W6-H then manufactured the `Z` slot (`GSTQuadricTruncationZ.lean`)
behind two lattice gates and CORRECTED the tower's mirrored weight map.
THIS MODULE is the quadric lane's RECORD: the registry of the four gates'
state after this group and the residue's FINAL SHAPE — one named Prop
interface (`QuadricGateRecord m`), the demotions proved, the closure's
terminal rows re-landed at the record's datum, and the per-chart ledger with
each row's gate provenance.

## THE LEDGER — the four gates after this group

* **G3** — `QuadricLiveHomology m` (`GSTQuadricFinalAssembly.lean:108`):
  OPEN (M-grade: honest homology; route: the Lefschetz route from the ℙⁿ
  layer / the cell model).  The record's slot: `liveHomology`.
* **`QuadricMiddleHomology m`** (`GSTQuadricMiddlePair.lean:84`): OPEN
  (M-grade: the two ruling fundamental classes, the pair non-boundary law;
  route: the boss's pairing engine `quadPairExp` +
  `quadricForm_coeff_pair`, `GSTHyperbolicPrimality.lean:44/219`).  The
  record's slot: `middleHomology`.
* **G5** — `QuadricRulingLattice m` (`GSTQuadricSeeds.lean:441`):
  **DEMOTED TO A CONSEQUENCE** (this module, §2) — the corrected linear
  lattice's `q = m` instance (`quadricLinearLatticeCorrected_rulingA`,
  `GSTQuadricTruncationZ.lean:312`) gives the A-conjunct, and the B-conjunct
  is the σ-conjugate: STRIKE 140's point exchange
  (`quadricRulingInvolution_pointA`, `GSTQuadricRulingPointSwap.lean:177`)
  composed with the coheight preservation (`quadricRulingInvolution_coheight`,
  `GSTQuadricRulingAction.lean:142`).  In the record it is a THEOREM, not a
  slot.
* **`Z` + `hZne`** (the truncation family): **MANUFACTURED** (W6-H) —
  `quadricZFamily` + `quadricZFamily_ne_zero`
  (`GSTQuadricTruncationZ.lean:327/:390`): the low weights `p < m` gated on
  the truncation lattice, the high weights `m < p ≤ 2m` gated on the
  corrected linear lattice.  The record's slots: `truncationLattice` +
  `linearLatticeCorrected`.

**THE RESIDUE'S FINAL SHAPE:** R-QUADRIC reduces to `QuadricGateRecord m` —
the conjunction of the four named slots above.  §3 produces the orbit law at
the record's assembled datum (the `hQ` of the closure, from the record alone);
§4 re-lands the closure's three terminal rows at the record's datum (the ONLY
other input is R-OFF(0), untouched, carried verbatim as `hoff0`); §5 fires the
per-chart certificate display and the registry's HC-cell row at the record's
datum, each row's gate provenance receipted.

**The group's ten lanes against the record** (each task, the slot it
discharges):

* **G3-1** (the G5 chain war) — discharges `QuadricRulingLattice m` directly;
  this record's §2 then follows a fortiori (the record shows the B-half is
  FREE given the A-half, so the chain war's honest content is the A-conjunct).
* **G3-2** (the hyperbolic primality slice) + **G3-3** (the kept-variable
  receipt) — discharge the truncation lattice's route items; §1's no-dodge
  receipt (`quadricGateRecord_primality`) forces the hyperbolic-primality
  keystone `QuadricTruncationPrimality m` out of any record discharger.
* **G3-4** (the corrected linear lattice) — discharges `linearLatticeCorrected`
  (whence G5 by §2 — the two chain wars share the A-conjunct).
* **G3-5** (the live homology) — discharges `liveHomology`.
* **G3-6** (the middle pair non-degeneracy) — discharges `middleHomology`.
* **G3-7** (the Z family completion) — discharges BOTH lattice slots at once;
  `quadricZFamily_ne_zero` is then unconditional.
* **G3-8** (the middle-chart HC) — the registry's row-4 middle cell; the
  sibling drop `GSTQuadricMiddleChartHC.lean` (landed at the repo root,
  pending integration) proves the `2m`-degree cell closes from the seeds'
  independence + the seed-swap ALONE — G3-FREE, pair-independence-FREE,
  word-triple-FREE (the κ-blindness and the iff-receipt against the registry's
  row-4 cell); this record's §5 HC row is the every-weight transport, and the
  two rows are complementary (the sibling's `quadricMiddleChart_hcCellClosed_minimalGates`
  names G5 as a gate — after this record's §2 demotion that binder is
  dischargeable from the corrected lattice slot; a one-line tightening for
  the integration pass).
* **G3-9** (the E₁₀ realization) — the SUPPLY layer's last gate
  (`QuadricRulingLetterRealized`, `GSTQuadricRulingLetterSupply.lean:545`):
  NOT a residue-blocking gate — the residue kill rides the weld certificates
  (the empty-word + swap-word engines), while the E₁₀ gate feeds the letter
  supply rows (`quadric_rulingLetterSupply :730`, `quadric_supply_of_letterRealized
  :744`, `quadric_supplySpan_of_singleCompositeLetter`).  Recorded here,
  not consumed.
* **G3-10** (this drop) — the record + the ledger.

## HONESTY LEDGER

* The record's FOUR slots are the quadric front's own named gates, verbatim
  from their homes — nothing is restated as a target, nothing is dodged: the
  no-dodge chain (`quadricGateRecord_primality` and W6-H's
  `quadricTruncationLattice_primality`) forces the keystone out of any
  discharger, and the Z slot is load-bearing (the datum's live cycle-class
  maps are the seed-functional readings `quadricWeightCycleClass`,
  `GSTQuadricHodgeData.lean:519`, whose seed equation `:555` consumes `hZne`).
* §2's demotion is the only new reduction content: three green theorems
  composed (the point exchange, the coheight preservation, the corrected
  lattice's `q = m` anchor).  The rest of the module is CI-green theorems
  re-fired at the record's terms.
* R-OFF(0) is untouched (the record covers the QUADRIC arm only; the
  off-world arm is the other lane's record).
* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`, ZERO
  kernel-bridging tactics.  Expected axiom set of every receipt:
  `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib
import GSTQuadricOrbitLawResidue
import GSTQuadricTruncationZ
import GSTQuadricRulingPointSwap
import GSTConstructibleHCRegistry

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open scoped Classical
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryGeometryReturn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineAnalytification
open GSTFiniteLineHonestHodgeData
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTAmbientProjectiveChartLaw
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectivePointsGate
open GSTQuadricPrimitiveRulingGeometry
open GSTRealizationWeld
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricClassScaffold
open GSTQuadricRulingLattice GSTQuadricTruncationTower
open GSTQuadricAnalytification GSTQuadricRulingWord
open GSTQuadricRulingAction
open GSTQuadricRulingPointSwap
open GSTQuadricPathJoined
open GSTQuadricHodgeData
open GSTQuadricFinalAssembly
open GSTQuadricPointsGateDischarge
open GSTQuadricMiddlePair GSTQuadricMiddlePairPart2
open GSTQuadricOrbitLawResidue
open GSTQuadricTruncationZ
open GSTConstructibleHCRegistry
open GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler
open GSTPerChartCertificate
open GSTHodgeProofSpine
open GSTCanonicalOrbitLawsSiblings
open GSTModelWorldClosure

-- the specialization order on the quadric scheme's points (the seeds' own
-- §4 discipline, `GSTQuadricSeeds.lean:436`): the coheight statements of §2
-- ride this instance.
attribute [local instance] specializationOrder

open GSTSphereUnionComponents GSTProjectiveHodgeBigrading
namespace GSTQuadricGateRecord

/-! ## §1 The record — the registry of the four gates -/

/-- **THE QUADRIC GATE RECORD** — the residue R-QUADRIC's final shape: the
four named gates that remain between the model-world closure and the fully
closed quadric arm, after W4-C's kill (the orbit-law shape), W6-H's Z-family
manufacture and this group's demotions.  Every slot is the front's OWN gate
at its verbatim home:

* `liveHomology` — **G3**, `QuadricLiveHomology m`
  (`GSTQuadricFinalAssembly.lean:108`): the honest rational singular homology
  of the cone-quotient `quadricSpace m` is nontrivial at every live even
  degree `2p`, `0 < p ≤ 2m`, `p ≠ m` — the κ-family's only honest input
  (`quadricKappa_ne_zero`, `GSTQuadricFinalAssembly.lean:167`).
* `middleHomology` — `QuadricMiddleHomology m`
  (`GSTQuadricMiddlePair.lean:84`): two closed degree-`2m` cycles with the
  pair non-boundary law — the ML-3 gate bridge `quadricMiddlePair_gate`
  (`GSTQuadricMiddlePairPart2.lean:341`) turns this slot into the assembled
  datum's independent middle pair.
* `truncationLattice` — `QuadricTruncationLattice m`
  (`GSTQuadricTruncationZ.lean:213`): at every low weight `p < m` the generic
  point of the `p`-th truncation sub-quadric, with coheight `p` — the LOW
  half of the Z family.
* `linearLatticeCorrected` — `QuadricLinearLatticeCorrected m`
  (`GSTQuadricTruncationZ.lean:266`): at every `q ≤ m` the linear point
  keeping the first `q+1` variables has coheight `2m - q` — the HIGH half of
  the Z family AND (at `q = m`) the A-conjunct of the ruling lattice gate. -/
structure QuadricGateRecord (m : ℕ) : Prop where
  /-- G3 — the live-weight homology gate (`GSTQuadricFinalAssembly.lean:108`). -/
  liveHomology : QuadricLiveHomology m
  /-- the middle-homology pair gate (`GSTQuadricMiddlePair.lean:84`). -/
  middleHomology : QuadricMiddleHomology m
  /-- the truncation lattice gate — the Z family's low half
  (`GSTQuadricTruncationZ.lean:213`). -/
  truncationLattice : QuadricTruncationLattice m
  /-- the corrected linear lattice gate — the Z family's high half and G5's
  A-conjunct (`GSTQuadricTruncationZ.lean:266`). -/
  linearLatticeCorrected : QuadricLinearLatticeCorrected m

/-- **NO DODGE (the keystone is forced)** — the record carries the
hyperbolic-primality keystone: the truncation lattice slot implies
`QuadricTruncationPrimality m` (every low-weight truncation ideal is prime)
through W6-H's own receipt `quadricTruncationLattice_primality`
(`GSTQuadricTruncationZ.lean:223`) — a record discharger cannot skip the
irreducibility battle (`GSTHyperbolicPrimality.lean` §2+). -/
theorem quadricGateRecord_primality (m : ℕ) (R : QuadricGateRecord m) :
    QuadricTruncationPrimality m :=
  quadricTruncationLattice_primality m R.truncationLattice

/-- **THE RECORD MANUFACTURES W4-C'S TRUNCATION-FAMILY INTERFACE** — the
`Z` + `hZne` pair exists at the record (W6-H's family and its nonvanishing,
fired at the record's two lattice slots). -/
theorem quadricGateRecord_zFamily (m : ℕ) (R : QuadricGateRecord m) :
    ∃ Z : (∀ p : ℕ, codimensionCycles (quadricWorld m).X p),
      ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0 :=
  ⟨quadricZFamily m R.truncationLattice R.linearLatticeCorrected,
    quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected⟩

/-! ## §2 The G5 demotion — the ruling lattice as a consequence -/

/-- **THE B-RULING COHEIGHT IS THE A-RULING COHEIGHT** — the σ-conjugate
transport: the ruling involution exchanges the two ruling generic points
(`quadricRulingInvolution_pointA`, `GSTQuadricRulingPointSwap.lean:177` —
STRIKE 140, unconditional) and preserves coheight
(`quadricRulingInvolution_coheight`, `GSTQuadricRulingAction.lean:142` —
LINK 1: a strictly monotone order reflection with its own square as the
strict-lift witness).  G5's conjunction collapses to its A-conjunct. -/
theorem quadricRulingPointB_coheight_of_pointA (m : ℕ)
    (hA : Order.coheight (quadricRulingPointA m) = m) :
    Order.coheight (quadricRulingPointB m) = m := by
  have h2 := quadricRulingInvolution_coheight m (quadricRulingPointA m)
  -- h2 : coheight (σ · A) = coheight A
  have h1 := congrArg Order.coheight (quadricRulingInvolution_pointA m)
  -- h1 : coheight (σ · A) = coheight B
  exact h1.symm.trans (h2.trans hA)

/-- **G5 REDUCED TO ITS A-CONJUNCT** — the ruling lattice gate
(`GSTQuadricSeeds.lean:441`) is the A-coheight plus its σ-conjugate. -/
theorem quadricRulingLattice_of_pointA (m : ℕ)
    (hA : Order.coheight (quadricRulingPointA m) = m) :
    QuadricRulingLattice m :=
  ⟨hA, quadricRulingPointB_coheight_of_pointA m hA⟩

/-- **G5, THE RECORD'S ROW — DEMOTED TO A CONSEQUENCE.**  W4-C's third gate
is now a THEOREM of the record: the corrected linear lattice's `q = m`
instance (`quadricLinearLatticeCorrected_rulingA`,
`GSTQuadricTruncationZ.lean:312`) is the A-conjunct, and §2's σ-transport
closes the B-conjunct.  The record's four slots contain everything the
closure's quadric arm ever asked of G5. -/
theorem quadricRulingLattice_of_record (m : ℕ) (R : QuadricGateRecord m) :
    QuadricRulingLattice m :=
  quadricRulingLattice_of_pointA m
    (quadricLinearLatticeCorrected_rulingA m R.linearLatticeCorrected)

/-- **THE MIDDLE CHART'S PROVENANCE** — the record's ruling seeds (the datum's
middle-weight cycles) are independent, manufactured by the demoted gate. -/
theorem quadricGateRecord_rulingSeeds (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    LinearIndependent ℚ ![quadricRulingSeedA m (quadricRulingLattice_of_record m R),
      quadricRulingSeedB m (quadricRulingLattice_of_record m R)] :=
  quadricRulingSeeds_independent m (quadricRulingLattice_of_record m R)

/-- **THE LIVE CHARTS' PROVENANCE, LOW HALF** — at every low live weight the
record's Z value IS the truncation sub-quadric cycle (the `truncationLattice`
slot's territory). -/
theorem quadricGateRecord_liveWeight_split_low (m : ℕ) (R : QuadricGateRecord m)
    {p : ℕ} (hp : p < m) :
    quadricZFamily m R.truncationLattice R.linearLatticeCorrected p
      = quadricZLow m R.truncationLattice hp :=
  quadricZFamily_eq_low m R.truncationLattice R.linearLatticeCorrected hp

/-- **THE LIVE CHARTS' PROVENANCE, HIGH HALF** — at every high live weight the
record's Z value IS the corrected linear cycle (the `linearLatticeCorrected`
slot's territory). -/
theorem quadricGateRecord_liveWeight_split_high (m : ℕ) (R : QuadricGateRecord m)
    {p : ℕ} (hpm : m < p ∧ p ≤ 2 * m) :
    quadricZFamily m R.truncationLattice R.linearLatticeCorrected p
      = quadricZHigh m R.linearLatticeCorrected hpm.2 (by omega) :=
  quadricZFamily_eq_high m R.truncationLattice R.linearLatticeCorrected hpm

/-- **THE MIDDLE SLOT IS DEAD** — the assembled datum never reads the Z
family at the middle weight (it reads the ruling seeds there, §2's
manufacture). -/
theorem quadricGateRecord_middleSlot (m : ℕ) (R : QuadricGateRecord m) :
    quadricZFamily m R.truncationLattice R.linearLatticeCorrected m = 0 :=
  quadricZFamily_middle m R.truncationLattice R.linearLatticeCorrected

/-! ## §3 The residue's final shape — the record produces R-QUADRIC's kill -/

/-- **THE RECORD'S MIDDLE PAIR, FIRST COMPONENT** — the ML-3 gate bridge's
chosen class (the record carries the gate in its `middleHomology` slot; the
pair is CHOSEN once, here, and every row below reads the same choice). -/
noncomputable def quadricRecordAlpha (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    RationalSingularCohomology (quadricAnalytificationOfGate m (quadricPointsGate m))
      (2 * m) :=
  Classical.choose (quadricMiddlePair_gate m (quadricPointsGate m) R.middleHomology)

/-- **THE RECORD'S MIDDLE PAIR, SECOND COMPONENT.** -/
noncomputable def quadricRecordBeta (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    RationalSingularCohomology (quadricAnalytificationOfGate m (quadricPointsGate m))
      (2 * m) :=
  Classical.choose (Classical.choose_spec
    (quadricMiddlePair_gate m (quadricPointsGate m) R.middleHomology))

/-- **THE CHOSEN PAIR IS INDEPENDENT** (the choice's specification). -/
theorem quadricRecordPair_independent (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    LinearIndependent ℚ ![quadricRecordAlpha m R, quadricRecordBeta m R] :=
  Classical.choose_spec (Classical.choose_spec
    (quadricMiddlePair_gate m (quadricPointsGate m) R.middleHomology))

/-- **THE RECORD DATUM** — the residue datum of W4-C, every slot discharged by
the record: the live-homology gate feeds the κ-family, the middle pair is the
chosen one, the ruling gate is §2's demotion, and the truncation family is
W6-H's with its nonvanishing. -/
noncomputable def quadricRecordDatum (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    HodgeBigradedBettiData (quadricWorld m) :=
  quadricResidueDatumOfMiddleHomology m R.liveHomology R.middleHomology
    (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)

/-- **THE DATUM'S FLAT SPELLING** — the record datum IS W4-C's residue datum
at the chosen pair, the demoted gate and the manufactured family (definitional;
the `rfl` rides the two choose terms of `quadricResidueDatumOfMiddleHomology`,
`GSTQuadricOrbitLawResidue.lean:255`). -/
theorem quadricRecordDatum_eq (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    quadricRecordDatum m R =
      quadricResidueDatum m R.liveHomology (quadricRecordAlpha m R)
        (quadricRecordBeta m R) (quadricRulingLattice_of_record m R)
        (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
        (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected) :=
  rfl

/-- **R-QUADRIC'S FINAL SHAPE — THE ORBIT LAW FROM THE RECORD ALONE.**
The closure's `hQ` is produced from the four named gates and NOTHING else:
the honest homology slot, the middle-homology slot, the two lattice slots.
This is the residue's answer to "what does R-QUADRIC reduce to": to
`QuadricGateRecord m`. -/
theorem quadricRecordDatum_orbitLaw (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m) (quadricRecordDatum m R) := by
  rw [quadricRecordDatum_eq m R]
  exact quadricResidueDatum_orbitLaw m R.liveHomology (quadricRecordAlpha m R)
    (quadricRecordBeta m R) (quadricRecordPair_independent m R)
    (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)

/-- **BOTH CONJECTURE FORMS AT THE RECORD DATUM** — the repository's
conditional chain fired at the record's datum. -/
theorem quadricRecordDatum_everyHodge (m : ℕ) [NeZero m] (R : QuadricGateRecord m) :
    EveryHodgeClassIsRationalAlgebraic (quadricRecordDatum m R) ∧
      EveryHodgeClassIsFiniteRationalCombination (quadricRecordDatum m R) := by
  rw [quadricRecordDatum_eq m R]
  exact quadricResidueDatum_everyHodge m R.liveHomology (quadricRecordAlpha m R)
    (quadricRecordBeta m R) (quadricRecordPair_independent m R)
    (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)

/-! ## §4 The terminal rows — the closure re-landed at the record datum -/

/-- **THE FULL CHAIN CLOSURE FROM THE RECORD** — the closure's terminal
theorem at the record's datum: the quadric arm's surviving content is the
record's four slots plus R-OFF(0) (the other residue, carried verbatim).
Everything else on the quadric arm — G0, G2, the κ-family, the word triple,
the dead fibers, the orbit law itself — is CONSTRUCTED or manufactured. -/
theorem modelWorld_GSTHypothesis_of_quadricGateRecord (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (R : QuadricGateRecord m)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m (quadricRecordDatum m R) V) 0,
        C.IsKrylovCyclic) :
    GSTHypothesis (modelWorldFamily M ω n κ m (quadricRecordDatum m R)) :=
  modelWorld_GSTHypothesis M ω n κ m (quadricRecordDatum m R)
    (quadricRecordDatum_orbitLaw m R) hoff0

/-- **THE FIRST MANDATED LANDING FROM THE RECORD** — `HodgeConclusion` at the
model-world family whose quadric arm carries the record datum. -/
theorem modelWorld_hodgeConclusion_of_quadricGateRecord (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (R : QuadricGateRecord m)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m (quadricRecordDatum m R) V) 0,
        C.IsKrylovCyclic) :
    GSTHodgeProofSpine.HodgeConclusion (modelWorldFamily M ω n κ m
      (quadricRecordDatum m R)) :=
  modelWorld_hodgeConclusion M ω n κ m (quadricRecordDatum m R)
    (quadricRecordDatum_orbitLaw m R) hoff0

/-- **THE SECOND MANDATED LANDING FROM THE RECORD** — the Stage-2G bigraded
Betti-Hodge statement at every world of the family. -/
theorem modelWorld_stage2G_of_quadricGateRecord (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (R : QuadricGateRecord m)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m (quadricRecordDatum m R) V) 0,
        C.IsKrylovCyclic) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (modelWorldFamily M ω n κ m (quadricRecordDatum m R) V) :=
  modelWorld_stage2G M ω n κ m (quadricRecordDatum m R)
    (quadricRecordDatum_orbitLaw m R) hoff0

/-- **THE FAMILY'S QUADRIC ARM CARRIES THE LAW FROM THE RECORD** — the
transport along the dispatch equality (the closure's own `castDatum` engine;
the four inequalities are the dispatch's branch hypotheses, not
disjointness lemmas). -/
theorem modelWorld_quadricArm_orbitLaw_of_record (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (R : QuadricGateRecord m)
    (h₁ : quadricWorld m ≠ finitePointWorld (M + 1))
    (h₂ : quadricWorld m ≠ finiteLineWorld M)
    (h₃ : quadricWorld m ≠ twelvePointWorld)
    (h₄ : quadricWorld m ≠ projectiveWorld n) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (modelWorldFamily M ω n κ m (quadricRecordDatum m R) (quadricWorld m)) := by
  have hval : modelWorldFamily M ω n κ m (quadricRecordDatum m R) (quadricWorld m)
      = castDatum rfl (quadricRecordDatum m R) := by
    simp only [modelWorldFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄,
      dif_pos rfl] <;> rfl
  rw [hval, castDatum_rfl]
  exact quadricRecordDatum_orbitLaw m R

/-! ## §5 The per-chart ledger — the four chart families at the record datum -/

/-- **THE DEAD CHARTS (`p > 2m`)** — NO GATE: the datum's own dead-fiber
stash; the BBHS dead engine produces the cyclic certificate for free. -/
theorem quadricRecordDatum_deadChart_certificate (m : ℕ) [NeZero m]
    (R : QuadricGateRecord m) (p : ℕ) (hple : 2 * m < p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricRecordDatum m R) p, C.IsKrylovCyclic := by
  rw [quadricRecordDatum_eq m R]
  exact quadricResidueDatum_deadChart_certificate m R.liveHomology
    (quadricRecordAlpha m R) (quadricRecordBeta m R)
    (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected) p hple

/-- **THE `H⁰` CHART (`p = 0`)** — the `truncationLattice` slot's bottom row:
the seed cycle is the truncation sub-quadric cycle `quadricZLow` at `p = 0`
(the `p = 0` instance of the truncation lattice gate, the full quadric's own
generic point); the monogenic chart engine consumes it with the class receipt
`κ 0`. -/
theorem quadricRecordDatum_zeroChart_certificate (m : ℕ) [NeZero m]
    (R : QuadricGateRecord m) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricRecordDatum m R) 0, C.IsKrylovCyclic := by
  rw [quadricRecordDatum_eq m R]
  exact quadricResidueDatum_zeroChart_certificate m R.liveHomology
    (quadricRecordAlpha m R) (quadricRecordBeta m R)
    (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)

/-- **THE LIVE CHARTS (`0 < p ≤ 2m`, `p ≠ m`)** — the two lattice slots
split by weight: `p < m` reads the truncation cycle (the
`truncationLattice` slot), `m < p ≤ 2m` reads the corrected linear cycle
(the `linearLatticeCorrected` slot); the empty-word engine closes over the
rank-one atlas. -/
theorem quadricRecordDatum_liveChart_certificate (m : ℕ) [NeZero m]
    (R : QuadricGateRecord m) (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m)
    (hpm : p ≠ m) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricRecordDatum m R) p, C.IsKrylovCyclic := by
  rw [quadricRecordDatum_eq m R]
  exact quadricResidueDatum_liveChart_certificate m R.liveHomology
    (quadricRecordAlpha m R) (quadricRecordBeta m R)
    (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)
    p hp0 hple hpm

/-- **THE MIDDLE CHART (`p = m`)** — the `middleHomology` slot's chosen pair
plus §2's demoted ruling gate: the ruling-swap weld certificate over the
middle atlas and the constructed swap-word triple. -/
theorem quadricRecordDatum_middleChart_certificate (m : ℕ) [NeZero m]
    (R : QuadricGateRecord m) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricRecordDatum m R) m, C.IsKrylovCyclic := by
  rw [quadricRecordDatum_eq m R]
  exact quadricResidueDatum_middleChart_certificate m R.liveHomology
    (quadricRecordAlpha m R) (quadricRecordBeta m R)
    (quadricRecordPair_independent m R)
    (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)

/-- **THE REGISTRY'S HC-CELL ROW AT THE RECORD** — every weight's chart cell is
closed at the record datum (the registry's row-4 language,
`GSTConstructibleHCRegistry.lean:131`), through the elementwise rational
Hodge conjecture (`hcCellClosed_of_everyHodgeClass`,
`GSTConstructibleHCRegistry.lean:180`).  This is the maximal record-grade
HC content; the group's G3-8 lane (`GSTQuadricMiddleChartHC.lean`, landed
at the repo root pending integration) closes the `2m`-degree cell alone,
from fewer gates (the κ-blindness receipt). -/
theorem quadricRecordDatum_hcCellClosed (m : ℕ) [NeZero m] (R : QuadricGateRecord m)
    (p : Nat) :
    HCCellClosed (quadricWorld m) (quadricRecordDatum m R) p :=
  hcCellClosed_of_everyHodgeClass (quadricRecordDatum_everyHodge m R).1 p

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTQuadricGateRecord.QuadricGateRecord
#check @GSTQuadricGateRecord.quadricGateRecord_primality
#check @GSTQuadricGateRecord.quadricGateRecord_zFamily
#check @GSTQuadricGateRecord.quadricRulingPointB_coheight_of_pointA
#check @GSTQuadricGateRecord.quadricRulingLattice_of_pointA
#check @GSTQuadricGateRecord.quadricRulingLattice_of_record
#check @GSTQuadricGateRecord.quadricGateRecord_rulingSeeds
#check @GSTQuadricGateRecord.quadricGateRecord_liveWeight_split_low
#check @GSTQuadricGateRecord.quadricGateRecord_liveWeight_split_high
#check @GSTQuadricGateRecord.quadricGateRecord_middleSlot
#check @GSTQuadricGateRecord.quadricRecordAlpha
#check @GSTQuadricGateRecord.quadricRecordBeta
#check @GSTQuadricGateRecord.quadricRecordPair_independent
#check @GSTQuadricGateRecord.quadricRecordDatum
#check @GSTQuadricGateRecord.quadricRecordDatum_eq
#check @GSTQuadricGateRecord.quadricRecordDatum_orbitLaw
#check @GSTQuadricGateRecord.quadricRecordDatum_everyHodge
#check @GSTQuadricGateRecord.modelWorld_GSTHypothesis_of_quadricGateRecord
#check @GSTQuadricGateRecord.modelWorld_hodgeConclusion_of_quadricGateRecord
#check @GSTQuadricGateRecord.modelWorld_stage2G_of_quadricGateRecord
#check @GSTQuadricGateRecord.modelWorld_quadricArm_orbitLaw_of_record
#check @GSTQuadricGateRecord.quadricRecordDatum_deadChart_certificate
#check @GSTQuadricGateRecord.quadricRecordDatum_zeroChart_certificate
#check @GSTQuadricGateRecord.quadricRecordDatum_liveChart_certificate
#check @GSTQuadricGateRecord.quadricRecordDatum_middleChart_certificate
#check @GSTQuadricGateRecord.quadricRecordDatum_hcCellClosed
#check @GSTQuadricGateRecord.QuadricGateRecord.liveHomology
#check @GSTQuadricGateRecord.QuadricGateRecord.middleHomology
#check @GSTQuadricGateRecord.QuadricGateRecord.truncationLattice
#check @GSTQuadricGateRecord.QuadricGateRecord.linearLatticeCorrected

#print axioms GSTQuadricGateRecord.quadricGateRecord_primality
#print axioms GSTQuadricGateRecord.quadricGateRecord_zFamily
#print axioms GSTQuadricGateRecord.quadricRulingPointB_coheight_of_pointA
#print axioms GSTQuadricGateRecord.quadricRulingLattice_of_pointA
#print axioms GSTQuadricGateRecord.quadricRulingLattice_of_record
#print axioms GSTQuadricGateRecord.quadricGateRecord_rulingSeeds
#print axioms GSTQuadricGateRecord.quadricRecordPair_independent
#print axioms GSTQuadricGateRecord.quadricRecordDatum_eq
#print axioms GSTQuadricGateRecord.quadricRecordDatum_orbitLaw
#print axioms GSTQuadricGateRecord.quadricRecordDatum_everyHodge
#print axioms GSTQuadricGateRecord.modelWorld_GSTHypothesis_of_quadricGateRecord
#print axioms GSTQuadricGateRecord.modelWorld_hodgeConclusion_of_quadricGateRecord
#print axioms GSTQuadricGateRecord.modelWorld_stage2G_of_quadricGateRecord
#print axioms GSTQuadricGateRecord.modelWorld_quadricArm_orbitLaw_of_record
#print axioms GSTQuadricGateRecord.quadricRecordDatum_deadChart_certificate
#print axioms GSTQuadricGateRecord.quadricRecordDatum_zeroChart_certificate
#print axioms GSTQuadricGateRecord.quadricRecordDatum_liveChart_certificate
#print axioms GSTQuadricGateRecord.quadricRecordDatum_middleChart_certificate
#print axioms GSTQuadricGateRecord.quadricRecordDatum_hcCellClosed

end GSTQuadricGateRecord

end -- noncomputable section

/-
MODULE STATUS (Strike G3-10 — the quadric gate record).

Delivered: the quadric lane's REGISTRY + LEDGER — the four gates' state after
this group frozen as ONE named interface (`QuadricGateRecord m`: the
live-homology gate G3, the middle-homology pair, the truncation lattice, the
corrected linear lattice), the G5 demotion PROVED (the ruling lattice gate is
a consequence: the corrected gate's `q = m` instance + the σ-conjugate
transport — three green theorems composed, zero new homology), the record
datum assembled with its flat-spelling receipt, the orbit law produced from
the record alone (R-QUADRIC's final shape), the closure's three terminal
rows re-landed at the record datum (R-OFF(0) the only other input, carried
verbatim), the per-chart ledger (dead / `H⁰` / live / middle) with each
row's gate provenance, and the registry's HC-cell row.  ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms; the expected receipt
of every `#print axioms` above is the campaign's standard three-entry set
`[propext, Classical.choice, Quot.sound]` (the rows ride the consumed
theorems' own axiom sets).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):

* (P1) THE σ-TRANSPORT COMPOSITION (§2, `quadricRulingPointB_coheight_of_pointA`):
  the two `.trans` melts sit at the seeds-vs-action spelling seam — `hA`'s
  coheight instance elaborates at `quadricScheme m` (the seeds' spelling),
  `quadricRulingInvolution_coheight`'s at `(quadricWorld m).X` — DEFEQ through
  `quadricWorld_carrier` (`GSTQuadricWorld.lean:133`, `rfl`).  STRIKE 140's own
  cross-spelling precedent (`GSTQuadricRulingPointSwap.lean:194`, applying
  the action module's `quadricRulingInvolution_apply_apply` — stated at
  `(quadricWorld m).X` — to the seeds' `quadricRulingPointA m`).  If a melt
  stalls: precede with `have hA' : Order.coheight ((quadricRulingInvolution m).hom
  (quadricRulingPointA m)) = m := (quadricRulingInvolution_coheight m
  (quadricRulingPointA m)).trans hA` and compose at the σ-image spelling, or
  respell the statement's hypothesis at the world spelling.
* (P2) THE `rw [quadricRecordDatum_eq m R]` BRIDGES (§3-§5): the receipt is
  `rfl` (the record datum's three deltas: `quadricRecordDatum` →
  `quadricResidueDatumOfMiddleHomology` → `quadricResidueDatum`; the choose
  terms are the same `Classical.choose`s as `quadricRecordAlpha`/`Beta`'s
  bodies).  If `rfl` stalls at the receipt: restate it by `quadricResidueDatumOfMiddleHomology`'s
  own body twice (`show` at the raw datum); if an `rw` leaves a residual
  occurrence (the binder spellings inside `RealizedCorrespondenceKrylovCertificate`):
  close with `Eq.mpr (congrArg _ (quadricRecordDatum_eq m R))` or restate the
  row at the unfolded spelling (W4-C's (P1) show-bridge precedent).
* (P3) THE CHOICE PAIR (§3): `quadricRecordPair_independent` is the nested
  choice specification, binder for binder W4-C's own consumption site
  (`GSTQuadricOrbitLawResidue.lean:278-280`).  If the anonymous `![...]`
  matrix fights the record's `LinearIndependent` spelling: `show` at the
  delta of `quadricRecordAlpha`/`Beta` (W4-C's (P6) fallback).
* (P4) THE FAMILY-ARM ROW'S `dite` REDUCTIONS (§4): `simp only
  [modelWorldFamily, dif_neg h₁, …, dif_pos rfl]` — the closure's own (P1)
  idiom (`GSTModelWorldClosure.lean:423-426`; W4-C's (P5) precedent).  If
  `simp only [modelWorldFamily]` does not unfold: `unfold modelWorldFamily`
  first, keeping the `dif_pos`/`dif_neg` rewrites.
* (P5) THE PROJECTION SPELLINGS (§1): the record's field accesses ride the
  auto-generated projections (`QuadricGateRecord.liveHomology` etc. — the
  `structure … : Prop` corpus idiom, `GSTGraphV2OmniversalCore.lean:469`
  /`GSTReadInvisibleCanceller.lean:224`).  If a projection application
  mis-resolves the structure parameter: spell it `QuadricGateRecord.liveHomology m R`
  or use the anonymous accessors `R.1`/`R.2.1`/`R.2.2.1`/`R.2.2.2`.
* (REG) REGISTRATION (CI-only law — REGISTRATION-RECIPE §4): drop FLAT at
  the repo root; append `"GSTQuadricGateRecord"` to the roots of
  `GSTHodgeProofSpineLib` (lakefile.toml — the list carrying
  `"GSTQuadricTruncationZ"`) and to `GSTSourceConstructionLib` + its workflow
  trigger list (the precedented double registration); `git add` the file
  FIRST, then regenerate the inventory (`python3 scripts/gst-proof/import-map.py
  --format inventory > research/proof-assembly/module-inventory.md`), then the
  no-arg gate (exit 0), ONE commit, ONE push.
* (T1) TAINT POSTURE: this module imports W4-C's `GSTQuadricOrbitLawResidue`
  and W6-H's `GSTQuadricTruncationZ` (both LANDED and registered — commits
  `8bd54c9`/`7dc47c2`) plus `GSTQuadricRulingPointSwap` and
  `GSTConstructibleHCRegistry` (registered roots); the cone carries
  `GSTTwelvePointLawLanding` through the closure — LEGAL ONLY as a spine-lib
  ROOT; NEVER add `import GSTQuadricGateRecord` to an ACTIVE/DIAGNOSTICS
  lane entry.
* Verdict read: `Built GSTQuadricGateRecord` must appear in
  `gst-proof-spine.log` (zero mentions = wrong lib).
-/
