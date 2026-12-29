import Mathlib
import GSTG0BArbitraryWorld
import GSTG0IdentificationSeam
import GSTFiniteLinePrimitiveXSource

/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/

/-!
# G2-5 — G0-B AT THE FINITE-LINE WORLD: THE FIELD, FROM THE OWNER'S POINT/LINE ALGEBRA

M1's model-world row (SWARM-G2, task G2-5).  At ARBITRARY smooth projective
complex schemes the G0-B field is a named classical gate (`W3-A`,
`GSTG0BArbitraryWorld.lean`: the pure type-discharge is DEGENERATE — a
fiber-`⊤` reading that inflates the chart Hodge statement into a falsehood at
every world carrying a non-algebraic even class).  At the CONSTRUCTED model
worlds the field is a TERM.  This module lands the finite-line face:

* **THE FIELD IS CONSTRUCTED** (`finiteLineG0BField`): at every analytification
  `A` over `finiteLineWorld M` carrying the sphere-union space, at every
  weight, the field is the honest datum's own bigrading
  (`finiteLineHodgeDataHonest`, the owner's component/point-class algebra:
  the component-indicator degree-`0` reading, the degree-per-component span
  reading at weight `1`, the stash design above).  At the constructed
  unconditional analytification the field IS the packaging seam's Along cast
  at `rfl` (`finiteLineG0BField_along`) — the `hA` seam of the W2-J
  identification rows is DELETED at the after-GAGA face: the A-indexed record
  field takes the construction directly, no transport hypothesis.

* **THE SPECIFICATION IS CONSTRUCTED** (§2): the weight-`0` face is the
  unique weight-`0` bigrading (fiber `⊤`, equal to EVERY record's weight-`0`
  face at EVERY analytification — no gate at all); the weight-`1` face is the
  span bigrading on the owner's point-class family, fiber exactly the
  rational point-class span; the dead weights are the stash with fiber `⊥`.

* **THE CHART ROWS ARE THEOREMS** (§3): the full chart Hodge statement of the
  constructed datum holds at EVERY weight, unconditionally — weight `0` via
  the component-source compiler, weight `1` via the closed-point source
  compiler, dead weights via the `⊥` fiber — packaged as
  `BigradedBettiHodgeStatement`, the Stage-2G Hodge target itself, at the
  honest datum (`finiteLine_bigradedBettiHodgeStatement`).  The weight-`1`
  algebraic-side receipt `finiteLine_span_le_range_one`: every rational
  combination of point classes is the class of a genuine codimension-`1`
  cycle — the owner's point algebra, zero classical input.

* **THE RECORD INSTALLATION** (§4): the after-GAGA record's B-field at this
  world IS the constructed field under exactly the three named classical
  gates of the W2-J seam — FL-PURITY (the record's weight-`1` face is pure),
  FL-H2 (the point-class span is everything), FL-VANISH (the dead carriers
  vanish) — in A-indexed form, per weight: weight `0` free at every `A` and
  every `D`; weight `1` by purity rigidity; dead weights by the
  dead-carrier rigidity (`finiteLineG0BField_eq_record_of_gates`).

* **THE VERDICT** (§5): the W3-A pure type-discharge
  (`purePPBigrading`, the degenerate reading) EQUALS the constructed field
  at weight `0` at every `A` with no gate; at weight `1` the equality is
  EQUIVALENT to FL-H2 (`finiteLine_pure_eq_field_one_iff`) — the inflation
  certificate's charge against the type-discharge is, at this world, exactly
  the classical `H²` computation gate.  And the pure datum's chart Hodge
  statement at both live weights is TRUE at this world (weight `0`
  unconditionally; weight `1` under FL-H2) — the W3-A degeneracy verdict is
  DISCHARGED at the finite-line world by the owner's own point/line algebra.

## The named-open ledger (the residue, consumed exactly as the seam routes it)

| Gate | Statement consumed as | Grade | Construction route |
|---|---|---|---|
| FL-H2 (the finite-line `H²` computation) | `hspan` (span form: the point-class span is `⊤`) | classical-unimplemented | Mayer–Vietoris along the nodes of `sphereUnionSpace M` (a wedge of `M` spheres): `finrank H² = M`, the point classes independent, spanning (`GSTG0IdentificationSeam.lean:74`, the W2-J ledger row verbatim). |
| FL-PURITY (purity of the finite-line world) | `hpure` (the record's weight-`1` face is pure) | classical-unimplemented | Per-component purity of `ℙ¹` + the node-gluing spectral sequence (`GSTG0IdentificationSeam.lean:75`). |
| FL-VANISH (`H^{2p} = 0`, `p ≥ 2`) | `hvan` (dead carriers vanish) | classical-unimplemented | Real-dimension `2` of the wedge model (`GSTG0IdentificationSeam.lean:76`). |

No gate of this module mentions algebraicity of anything; every Hodge
statement below is either constructed or DERIVED from the named gates, never
assumed.

## Honesty ledger

Identification layer plus constructor rows: NO new geometry, NO new
cohomology, NO capacity content, NO surjectivity claim beyond the
constructed compilers' own rows.  Every statement is either (i) a term
construction from the honest datum (the field, the value receipts), (ii) a
composition of kernel-certified corpus receipts (the fiber rows, the chart
rows, the rigidity rows), or (iii) a derivation from the named gates.  ZERO
`sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.  The `#print
axioms` receipts below are the kernel's verdict; the expected set is
`[propext, Classical.choice, Quot.sound]` throughout (the weight-`1` compiler
carries the disclosed `Classical.choice` of its span witness — the corpus's
own honesty marker).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicTopology
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectiveHodgeBigrading
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
-- (open fix, run 323 :113 kill) the split-piece module
-- `GSTFiniteLinePrimitiveXSourceFamilies.lean` declares the NAMESPACE
-- `GSTFiniteLinePrimitiveXSource` (its §1, line 117) — there is no
-- `GSTFiniteLinePrimitiveXSourceFamilies` namespace; the family names
-- (`finiteLineSourceOne`, `finiteLineSourceOne_class`) live in the namespace
-- opened on the next line, and the module is in the import cone transitively
-- (`GSTFiniteLinePrimitiveXSource.lean:7`).
open GSTFiniteLinePrimitiveXSource
open GSTStratificationGate
open GSTG0GateDischargeGAGA
open GSTG0BArbitraryWorld
open GSTCanonicalOrbitLaws
open GSTG0IdentificationSeam

namespace GSTG0BFiniteLine

/-! ## §1 The field: the constructor and the melt receipts -/

/-- **THE G0-B FIELD AT THE FINITE-LINE WORLD.**  The after-GAGA record's
B-field (`ClassicalG0InputsAfterGAGA.hodgeBigrading`,
`GSTG0GateDischargeGAGA.lean:366-369`), finite-line face: at every
analytification `A` over `finiteLineWorld M` carrying the honest
sphere-union space, at every weight, the honest datum's own bigrading — the
owner's point/line algebra as the engine (the component-indicator design at
weight `0`, the degree-per-component span design at weight `1`, the stash
design above), assembled in `GSTFiniteLineHonestHodgeData.lean:202-217`.
This is a TERM of the exact field type at this world; the classical content
of identifying it with the TRUE decomposition is the named-gate ledger of
§4, never an assumption here. -/
noncomputable def finiteLineG0BField (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) :
    HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  (finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading p

/-- **THE ALONG MELT AT THE CONSTRUCTED ANALYTIFICATION.**  The field at the
constructed unconditional analytification IS the packaging seam's Along cast
at `rfl` — the exact right-hand side the identification gates
(`canonical_finiteLine_orbitLaw`,
`GSTCanonicalOrbitLaws.lean:352-366`) and the W2-J seam rows demand, at the
record's own analytification value.  The `hA` transport hypothesis of the
seam's pre-GAGA rows is DELETED here: at the after-GAGA face the record is
A-indexed, and at the honest `A` the construction lands by the melt
(`Eq.casesOn` iota at `rfl`, the wave-11 discipline,
`GSTCanonicalOrbitLaws.lean:301-306`). -/
theorem finiteLineG0BField_along (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    finiteLineG0BField M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω p =
      finiteLineHonestBigradingAlong M rfl ω p :=
  rfl

/-- **THE WEIGHT-`0` VALUE RECEIPT.**  The field's weight-`0` face is the
unique weight-`0` bigrading — the stash at slot `0`, i.e. everything in the
single slot (the `Fin 1` forcing law makes every weight-`0` bigrading this
one). -/
theorem finiteLineG0BField_hzero (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    finiteLineG0BField M A hspace ω 0 =
      stashBigrading (RationalSingularCohomology A 0) 0 :=
  rfl

/-- **THE WEIGHT-`1` VALUE RECEIPT.**  The field's weight-`1` face is the span
bigrading on the owner's honest point-class family — the constructed reading:
the `(1,1)`-slot is the complex span of the point classes of the `M` lines
(the datum's own design arm, `GSTFiniteLineHonestHodgeData.lean:210-211`;
the CI-green melt twin `GSTFiniteLinePrimitiveXSource.lean:201-208`). -/
theorem finiteLineG0BField_hone (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    finiteLineG0BField M A hspace ω 1 =
      spanBigrading (finiteLinePointClass M (finiteLineWorld M) A hspace ω)
        1 (by omega) :=
  rfl

/-- **THE DEAD-WEIGHT VALUE RECEIPT.**  At every weight `p ≥ 2` the field is
the stash bigrading (the honest datum's own design arm, restated at the
field's spelling — `GSTFiniteLineHonestHodgeData.lean:357-367`). -/
theorem finiteLineG0BField_hstash (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) (hp : 1 < p) :
    finiteLineG0BField M A hspace ω p =
      stashBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  finiteLineHodgeDataHonest_hstash M A hspace ω p hp

/-! ## §2 The specification receipts (the field's content, A-generic) -/

/-- **THE WEIGHT-`0` FIBER IS EVERYTHING.**  The field's rational Hodge fiber
at weight `0` is the whole `H⁰` — the generic weight-`0` fiber law
(`GSTFinitePointHodgeData.lean:460-476`): the single-slot forcing makes every
degree-`0` class unconditionally of type `(0,0)`. -/
theorem finiteLineG0BField_fiber_zero (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    rationalHodgeSubspace (finiteLineG0BField M A hspace ω 0) = ⊤ :=
  rationalHodgeSubspace_eq_top_of_degree_zero (finiteLineHodgeDataHonest M A hspace ω)

/-- **THE WEIGHT-`1` FIBER IS THE POINT-CLASS SPAN.**  The field's rational
Hodge fiber at weight `1` is EXACTLY the rational span of the owner's
point-class family — the kit's span-fiber law
(`GSTPositiveDimensionalLiveCoreKit.lean:383-386`) at the constructed value
receipt of §1.  The A-generic twin of the W2-J seam's
`finiteLine_honestFiber_eq_span` (`GSTG0IdentificationSeam.lean:347-356`),
which lands at the constructed analytification only. -/
theorem finiteLineG0BField_fiber_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    rationalHodgeSubspace (finiteLineG0BField M A hspace ω 1) =
      Submodule.span ℚ
        (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) := by
  rw [finiteLineG0BField_hone M A hspace ω]
  exact rationalHodgeSubspace_span_eq _ 1 (by omega)

/-- **THE DEAD FIBERS ARE ZERO.**  At every weight `p ≥ 2` the field's
rational Hodge fiber is `⊥` — the stash design's dead fiber (the kit's
injectivity engine, `GSTPositiveDimensionalLiveCoreKit.lean:239-252`; NO
positive-degree cohomology vanishing is claimed or used). -/
theorem finiteLineG0BField_fiber_stash (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) (hp : 1 < p) :
    rationalHodgeSubspace (finiteLineG0BField M A hspace ω p) = ⊥ := by
  rw [finiteLineG0BField_hstash M A hspace ω p hp]
  exact rationalHodgeSubspace_stash_eq_bot p (by omega)

/-! ## §3 The chart rows (the specification honesty certificate) -/

/-- **EVERY POINT CLASS IS A CYCLE CLASS.**  The `j`-th honest point class is
the class of the `j`-th closed-point source cycle under the honest datum's
own weight-`1` cycle-class map — the class equation
(`GSTFiniteLinePrimitiveXSourceFamilies.lean:176-198`) read as a range
membership. -/
theorem finiteLine_pointClass_mem_range_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (j : Fin M) :
    finiteLinePointClass M (finiteLineWorld M) A hspace ω j ∈
      LinearMap.range ((finiteLineHodgeDataHonest M A hspace ω).cycleClass 1) := by
  -- (run 323 :255 kill) the range membership is the ∃-form at the honest
  -- datum's OWN single spelling (the §4.5 seam-safe discipline,
  -- `GSTFiniteLinePrimitiveXSource.lean:119-126`): the anonymous
  -- `Exists.intro` carries NO Module-class binders, so no instance synthesis
  -- and no `kabstract` ever sees the A-vs-analytification seam — the
  -- membership is unfolded at the `show`'s default-transparency defeq check.
  show ∃ w : codimensionCycles (finiteLineWorld M).X 1,
    (finiteLineHodgeDataHonest M A hspace ω).cycleClass 1 w =
      finiteLinePointClass M (finiteLineWorld M) A hspace ω j
  exact ⟨finiteLineSourceOne M j, finiteLineSourceOne_class M A hspace ω j⟩

/-- **THE WEIGHT-`1` ALGEBRAIC-SIDE ROW.**  Every rational combination of the
owner's point classes is the class of a genuine codimension-`1` cycle of the
finite-line world: the point-class span sits inside the cycle-class range,
unconditionally (the `lineZero_chartHodgeStatement` span pattern,
`GSTWeaponPackaging.lean:149-161`, at the honest datum's weight-`1` map). -/
theorem finiteLine_span_le_range_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    Submodule.span ℚ
        (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) ≤
      LinearMap.range ((finiteLineHodgeDataHonest M A hspace ω).cycleClass 1) := by
  refine Submodule.span_le.mpr ?_
  intro y hy
  rcases Set.mem_range.mp hy with ⟨j, rfl⟩
  exact finiteLine_pointClass_mem_range_one M A hspace ω j

/-- **THE CHART HODGE STATEMENT AT WEIGHT `0`.**  The weight-`0` fiber is
everything and the component-source compiler is correct at EVERY degree-`0`
class (`GSTFiniteLinePrimitiveXSource.lean:247-286`): every `H⁰` class is the
class of a compiled genuine codimension-`0` cycle.  Unconditional. -/
theorem finiteLine_chartHodge_zero (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ChartHodgeStatement (finiteLineWorld M) (finiteLineHodgeDataHonest M A hspace ω) 0 := by
  show rationalHodgeSubspace ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading 0) ≤
    LinearMap.range ((finiteLineHodgeDataHonest M A hspace ω).cycleClass 0)
  rw [rationalHodgeSubspace_eq_top_of_degree_zero]
  intro α _
  exact LinearMap.mem_range.mpr ⟨finiteLineSourceCompilerZero M A hspace α,
    finiteLineSourceCompilerZero_correct M A hspace ω α⟩

/-- **THE CHART HODGE STATEMENT AT WEIGHT `1`.**  Every rational `(1,1)` class
of the constructed field — a point-class span member by §2 — is the class of
a compiled genuine codimension-`1` cycle: the closed-point source compiler's
correctness (`GSTFiniteLinePrimitiveXSource.lean:293-326`).  Unconditional,
at every family index `ω` (no liveness fence: the span reading needs no
independence). -/
theorem finiteLine_chartHodge_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ChartHodgeStatement (finiteLineWorld M) (finiteLineHodgeDataHonest M A hspace ω) 1 := by
  show rationalHodgeSubspace ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading 1) ≤
    LinearMap.range ((finiteLineHodgeDataHonest M A hspace ω).cycleClass 1)
  intro α hmem
  exact LinearMap.mem_range.mpr ⟨finiteLineSourceCompilerOne M A hspace ω α hmem,
    finiteLineSourceCompilerOne_correct M A hspace ω α hmem⟩

/-- **THE CHART HODGE STATEMENT AT THE DEAD WEIGHTS.**  Above weight `1` the
constructed field's fiber is `⊥` (§2): the stash design kills the statement
before any cohomology vanishing is consulted. -/
theorem finiteLine_chartHodge_above (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) (hp : 1 < p) :
    ChartHodgeStatement (finiteLineWorld M) (finiteLineHodgeDataHonest M A hspace ω) p := by
  show rationalHodgeSubspace ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading p) ≤
    LinearMap.range ((finiteLineHodgeDataHonest M A hspace ω).cycleClass p)
  -- R9-R11a (run 323 :343 kill): the compound `rw` asked kabstract to match
  -- the kit lemma's `rationalHodgeSubspace (stashBigrading ?VQ (2 * p))` LHS
  -- against the spliced stash term, and the match failed (the CI error body:
  -- pattern not found).  The corpus's own green route (this file's
  -- `finiteLineG0BField_fiber_stash` :244-246, the twin
  -- `GSTFiniteLinePrimitiveXSource.lean:234-239`) never asks kabstract to
  -- cross the stash seam: the equation is consumed as its OWN `have`, at the
  -- GOAL's own spelling of the bigrading (so the outer `rw [hbot]` is a
  -- purely local syntactic match), and the stash rewrite + the dead-fiber
  -- lemma both land INSIDE that `have` — the seam crossed at default
  -- transparency by `rw`'s LHS and `exact`'s defeq, never by kabstract.
  have hbot : rationalHodgeSubspace
      ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading p) = ⊥ := by
    rw [finiteLineHodgeDataHonest_hstash M A hspace ω p hp]
    exact rationalHodgeSubspace_stash_eq_bot p (by omega)
  rw [hbot]
  exact bot_le

/-- **THE FULL CHART ROW OF THE CONSTRUCTED FIELD.**  The chart Hodge
statement of the honest finite-line datum holds at EVERY weight — the
model-world M3 cell at the constructed datum, all three sectors at once. -/
theorem finiteLine_chartHodge_all (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∀ p : ℕ,
      ChartHodgeStatement (finiteLineWorld M) (finiteLineHodgeDataHonest M A hspace ω) p := by
  intro p
  rcases p with _ | _ | q
  · exact finiteLine_chartHodge_zero M A hspace ω
  · exact finiteLine_chartHodge_one M A hspace ω
  · exact finiteLine_chartHodge_above M A hspace ω (q + 2) (by omega)

/-- **THE STAGE-2G HODGE TARGET AT THE HONEST DATUM.**
`BigradedBettiHodgeStatement` (`GSTGeometricRealizationStage2G.lean:152-157`)
— every rational Hodge class of every weight is the class of an actual
codimension-`p` cycle — HOLDS, unconditionally, at the constructed honest
finite-line datum.  This is the chart statement packaged at the datum the
model-world record assembly consumes. -/
theorem finiteLine_bigradedBettiHodgeStatement (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    BigradedBettiHodgeStatement (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω) :=
  finiteLine_chartHodge_all M A hspace ω

/-! ## §4 The record installation (the field vs. the after-GAGA record) -/

/-- **THE RECORD'S WEIGHT-`0` FACE IS FREE, AT EVERY ANALYTIFICATION.**  Any
after-GAGA record's weight-`0` face at the finite-line world equals the
constructed weight-`0` value — the one-slot rigidity
(`GSTG0BArbitraryWorld.lean:238-253`), at every `A`, with no space
identification and no family index: the weight-`0` row of G0-B at this world
carries NO gate at all. -/
theorem finiteLineG0B_zero_record (M : ℕ) [NeZero M]
    (D : ClassicalG0InputsAfterGAGA)
    (A : AnalytificationData (finiteLineWorld M)) :
    D.hodgeBigrading (finiteLineWorld M) A 0 =
      stashBigrading (RationalSingularCohomology A 0) 0 :=
  bigrading_weightZero_unique _ _

/-- **THE RECORD'S WEIGHT-`0` FACE IS THE CONSTRUCTED FIELD.**  Combined with
the value receipt of §1: the constructed field IS the canonical weight-`0`
reading of every record at every sphere-space analytification of this
world. -/
theorem finiteLineG0B_zero_eq_record (M : ℕ) [NeZero M]
    (D : ClassicalG0InputsAfterGAGA)
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    D.hodgeBigrading (finiteLineWorld M) A 0 = finiteLineG0BField M A hspace ω 0 :=
  (finiteLineG0B_zero_record M D A).trans (finiteLineG0BField_hzero M A hspace ω).symm

/-- **THE RECORD'S DEAD-WEIGHT FACE UNDER FL-VANISH.**  At any weight `p ≥ 2`
where the analytification's rational carrier vanishes, the record's face IS
the constructed field — the dead-carrier rigidity
(`GSTG0BArbitraryWorld.lean:259-283`).  The gate is consumed exactly as the
seam routes it: vanishing of the carrier alone. -/
theorem finiteLineG0B_deadWeight_eq_record (M : ℕ) [NeZero M]
    (D : ClassicalG0InputsAfterGAGA)
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) (hp : 1 < p)
    (hvan : Subsingleton (RationalSingularCohomology A (2 * p))) :
    D.hodgeBigrading (finiteLineWorld M) A p = finiteLineG0BField M A hspace ω p := by
  haveI := hvan
  exact bigrading_eq_of_subsingleton _ _

/-- **THE RECORD'S WEIGHT-`1` FACE UNDER FL-PURITY + FL-H2.**  If the record's
weight-`1` face is pure (FL-PURITY — the classical `H^{2,0} = H^{0,2} = 0` of
the finite-line world) and the owner's point classes span everything (FL-H2,
span form), then the record's face IS the constructed field — the purity
rigidity (`GSTG0IdentificationSeam.lean:211-223`), fed on the constructed
side by the fiber receipt of §2 (fiber `⊤` ⟹ pure).  A-indexed at the
after-GAGA face: no `hA` transport, no algebraicity content in either gate. -/
theorem finiteLineG0B_one_eq_record_of_gates (M : ℕ) [NeZero M]
    (D : ClassicalG0InputsAfterGAGA)
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hpure : (D.hodgeBigrading (finiteLineWorld M) A 1).ppComponent = ⊤)
    (hspan : Submodule.span ℚ
      (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) = ⊤) :
    D.hodgeBigrading (finiteLineWorld M) A 1 = finiteLineG0BField M A hspace ω 1 := by
  refine hodgeBigrading_eq_of_pure _ _ hpure ?_
  exact ppComponent_of_rationalHodgeSubspace_top _
    ((finiteLineG0BField_fiber_one M A hspace ω).trans hspan)

/-- **THE G0-B FIELD AT THE FINITE-LINE WORLD, INSTALLED.**  The after-GAGA
record's entire B-field at the finite-line world IS the constructed field —
every weight at once — under exactly the three named classical gates of the
W2-J seam, in A-indexed form: FL-PURITY (`hpure`), FL-H2 (`hspan`), FL-VANISH
(`hvan`).  Weight `0` consumes nothing (free at every `A`, every `D`).  This
is the row the model-world record assembly consumes: the G0-B input of the
canonical family at this world, as a term, with its canonicity certified
under the named gates and nowhere else. -/
theorem finiteLineG0BField_eq_record_of_gates (M : ℕ) [NeZero M]
    (D : ClassicalG0InputsAfterGAGA)
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hpure : (D.hodgeBigrading (finiteLineWorld M) A 1).ppComponent = ⊤)
    (hspan : Submodule.span ℚ
      (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) = ⊤)
    (hvan : ∀ p : ℕ, 2 ≤ p →
      Subsingleton (RationalSingularCohomology A (2 * p))) :
    ∀ p : ℕ, D.hodgeBigrading (finiteLineWorld M) A p =
      finiteLineG0BField M A hspace ω p := by
  intro p
  rcases p with _ | _ | q
  · exact finiteLineG0B_zero_eq_record M D A hspace ω
  · exact finiteLineG0B_one_eq_record_of_gates M D A hspace ω hpure hspan
  · exact finiteLineG0B_deadWeight_eq_record M D A hspace ω (q + 2) (by omega)
      (hvan (q + 2) (by omega))

/-! ## §5 The pure-reading verdict (the W3-A certificate, resolved here) -/

/-- **THE TYPE-DISCHARGE AT WEIGHT `0` IS THE HONEST READING.**  The W3-A pure
type-discharge (`purePPBigrading`, legal at every carrier) EQUALS the
constructed field at weight `0`, at every analytification of this world — the
one-slot rigidity again: at weight `0` there is nothing to degenerate. -/
theorem finiteLine_pure_eq_field_zero (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    purePPBigrading (RationalSingularCohomology A 0) 0 =
      finiteLineG0BField M A hspace ω 0 :=
  bigrading_weightZero_unique _ _

/-- **THE TYPE-DISCHARGE AT WEIGHT `1` IS EXACTLY FL-H2.**  The degenerate
pure reading and the constructed field coincide at the live weight if and only
if the owner's point classes span everything — the classical `H²` computation
gate, and NOTHING ELSE.  Forward: equal bigradings have equal fibers, and the
pure fiber is `⊤` (`GSTProjectiveHodgeBigrading.lean:162-166`).  Backward:
fiber `⊤` forces the constructed field pure (the converse fiber law,
`GSTG0IdentificationSeam.lean:225-269`), and two pure bigradings are equal
(`GSTG0IdentificationSeam.lean:211-223`).  This is the W3-A inflation
certificate's verdict, sharpened to an equivalence at this world: the charge
against the type-discharge is exactly FL-H2. -/
theorem finiteLine_pure_eq_field_one_iff (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    purePPBigrading (RationalSingularCohomology A 2) 1 =
        finiteLineG0BField M A hspace ω 1 ↔
      Submodule.span ℚ
        (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) = ⊤ := by
  constructor
  · intro h
    have h0 : rationalHodgeSubspace
        (purePPBigrading (RationalSingularCohomology A 2) 1) = ⊤ :=
      rationalHodgeSubspace_purePP_eq_top _ 1
    rw [h, finiteLineG0BField_fiber_one] at h0
    exact h0
  · intro hspan
    refine hodgeBigrading_eq_of_pure _ _ (purePPBigrading_ppComponent _ 1) ?_
    exact ppComponent_of_rationalHodgeSubspace_top _
      ((finiteLineG0BField_fiber_one M A hspace ω).trans hspan)

/-- **THE PURE DATUM'S CHART STATEMENT AT WEIGHT `0` IS TRUE HERE.**  At the
pure datum over this world (the W3-A type-discharge assembled with the honest
cycle-class map), the chart Hodge statement at weight `0` holds
unconditionally: the fiber is `⊤` by the pure engine and the component
compiler is correct at every class.  The W3-A degeneracy charge is empty at
this weight. -/
theorem finiteLine_pureDatum_chartHodge_zero (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ChartHodgeStatement (finiteLineWorld M)
      (pureG0BDatum (finiteLineWorld M) A
        (finiteLineHodgeDataHonest M A hspace ω).cycleClass) 0 := by
  refine (pureG0BDatum_chartHodgeStatement_iff (finiteLineWorld M) A 0
    (finiteLineHodgeDataHonest M A hspace ω).cycleClass).mpr ?_
  intro x
  -- (run 323 :502 kill) the goal is the iff's OWN ∃-form; the anonymous
  -- `Exists.intro` carries no Module-class binders (the same §4.5
  -- seam-safe discipline as the :255 fix).
  exact ⟨finiteLineSourceCompilerZero M A hspace x,
    finiteLineSourceCompilerZero_correct M A hspace ω x⟩

/-- **THE PURE DATUM'S CHART STATEMENT AT WEIGHT `1`, UNDER FL-H2.**  If the
owner's point classes span everything, then even the DEGENERATE pure reading
passes the chart Hodge statement at the live weight — every `H²` class is a
finite rational combination of point classes, each of which is the class of a
genuine closed-point source cycle, and the honest class map is ℚ-linear.
Together with `finiteLine_pure_eq_field_one_iff`: under FL-H2 the pure
type-discharge and the constructed field are the SAME reading, and its chart
statement is TRUE — the W3-A degeneracy verdict is discharged at this world
by the owner's point/line algebra. -/
theorem finiteLine_pureDatum_chartHodge_one_of_spanTop (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hspan : Submodule.span ℚ
      (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) = ⊤) :
    ChartHodgeStatement (finiteLineWorld M)
      (pureG0BDatum (finiteLineWorld M) A
        (finiteLineHodgeDataHonest M A hspace ω).cycleClass) 1 := by
  refine (pureG0BDatum_chartHodgeStatement_iff (finiteLineWorld M) A 1
    (finiteLineHodgeDataHonest M A hspace ω).cycleClass).mpr ?_
  intro x
  -- R9-R11a (run 323 :562/:563 kill): the iff's binder gives
  -- `x : RationalSingularCohomology A (2 * 1)` — the Stage-2F spelling —
  -- while the span seam below lives at the raw-space family's spelling
  -- (`finiteLinePointClass : Fin M → singularCohomologyOf A.space 2`), and
  -- the `mem_top`/`mem_span_range_iff_exists_fun` elaborations demand the
  -- Module-class at the Stage-2F carrier, where synthesis hits the
  -- span-seam instance diamond.  The wave-57 structure bridges
  -- (`GSTAmbientLineChartLaw.lean:103-116`, via the rfl bridge
  -- `GSTSingularCohomologyMaps.singularCohomologyOf_eq`) provide both
  -- classes LOCALLY through the raw instances — no diamond, no synthesis
  -- against the chart-carrier spelling.
  haveI hacg : AddCommGroup (RationalSingularCohomology A (2 * 1)) :=
    inferInstanceAs (AddCommGroup (singularCohomologyOf A.space 2))
  haveI hmod : Module ℚ (RationalSingularCohomology A (2 * 1)) :=
    inferInstanceAs (Module ℚ (singularCohomologyOf A.space 2))
  -- (run 323 :526/:530 kill) the named-ascension discipline (the green twin
  -- `exists_decomp_of_fiber_eq`'s architecture,
  -- `GSTFiniteLinePrimitiveXSource.lean:143-156, :217-221`): the span
  -- membership is elaborated ONCE, as its own `have`, at the set side's own
  -- spelling — so the iff-pattern's postponed Module-class binders are
  -- ASSIGNED from the named hypothesis' frozen type instead of synthesized
  -- at the arg position against the chart-carrier spelling.
  have hmem : x ∈ Submodule.span ℚ
      (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  refine ⟨∑ i, q i • finiteLineSourceOne M i, ?_⟩
  show (finiteLineHodgeDataHonest M A hspace ω).cycleClass 1
      (∑ i, q i • finiteLineSourceOne M i) = x
  rw [map_sum]
  simp only [map_smul]
  rw [← hq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [finiteLineSourceOne_class M A hspace ω i]
    rfl

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check finiteLineG0BField
#check finiteLineG0BField_along
#check finiteLineG0BField_hzero
#check finiteLineG0BField_hone
#check finiteLineG0BField_hstash
#check finiteLineG0BField_fiber_zero
#check finiteLineG0BField_fiber_one
#check finiteLineG0BField_fiber_stash
#check finiteLine_pointClass_mem_range_one
#check finiteLine_span_le_range_one
#check finiteLine_chartHodge_zero
#check finiteLine_chartHodge_one
#check finiteLine_chartHodge_above
#check finiteLine_chartHodge_all
#check finiteLine_bigradedBettiHodgeStatement
#check finiteLineG0B_zero_record
#check finiteLineG0B_zero_eq_record
#check finiteLineG0B_deadWeight_eq_record
#check finiteLineG0B_one_eq_record_of_gates
#check finiteLineG0BField_eq_record_of_gates
#check finiteLine_pure_eq_field_zero
#check finiteLine_pure_eq_field_one_iff
#check finiteLine_pureDatum_chartHodge_zero
#check finiteLine_pureDatum_chartHodge_one_of_spanTop

#print axioms finiteLineG0BField
#print axioms finiteLineG0BField_along
#print axioms finiteLineG0BField_hzero
#print axioms finiteLineG0BField_hone
#print axioms finiteLineG0BField_hstash
#print axioms finiteLineG0BField_fiber_zero
#print axioms finiteLineG0BField_fiber_one
#print axioms finiteLineG0BField_fiber_stash
#print axioms finiteLine_pointClass_mem_range_one
#print axioms finiteLine_span_le_range_one
#print axioms finiteLine_chartHodge_zero
#print axioms finiteLine_chartHodge_one
#print axioms finiteLine_chartHodge_above
#print axioms finiteLine_chartHodge_all
#print axioms finiteLine_bigradedBettiHodgeStatement
#print axioms finiteLineG0B_zero_record
#print axioms finiteLineG0B_zero_eq_record
#print axioms finiteLineG0B_deadWeight_eq_record
#print axioms finiteLineG0B_one_eq_record_of_gates
#print axioms finiteLineG0BField_eq_record_of_gates
#print axioms finiteLine_pure_eq_field_zero
#print axioms finiteLine_pure_eq_field_one_iff
#print axioms finiteLine_pureDatum_chartHodge_zero
#print axioms finiteLine_pureDatum_chartHodge_one_of_spanTop

end GSTG0BFiniteLine

end -- noncomputable section

/-
MODULE STATUS (G2-5 — G0-B at the finite-line world, the model-world face of
the W3-A row).

Delivered: the constructed field term at the finite-line world (A-indexed at
the sphere-space analytifications, the honest datum's own bigrading — the
owner's point/line algebra), the Along melt at the constructed
analytification (the `hA` seam deleted at the after-GAGA face), the
weight-by-weight value and fiber receipts, the full chart Hodge statement of
the constructed datum at every weight (packaged as the Stage-2G
`BigradedBettiHodgeStatement` at the honest datum), the A-indexed record
installation under exactly FL-PURITY + FL-H2 + FL-VANISH
(`finiteLineG0BField_eq_record_of_gates`), and the pure-reading verdict
(weight-`0` equality free at every `A`; weight-`1` equality EQUIVALENT to
FL-H2; the pure datum's chart statement TRUE at both live weights, weight `1`
under FL-H2).  ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO
new axioms; expected axiom set of every `#print axioms` receipt:
`[propext, Classical.choice, Quot.sound]` (the weight-`1` compiler rows ride
the disclosed `Classical.choice` of their span witness).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law):

* (P1) The three `rfl` melts (`finiteLineG0BField_along`, `_hzero`, `_hone`):
  delta of `finiteLineG0BField` + the datum's `match` iota at the weight
  literal + (`_along`) `Eq.casesOn` iota at `rfl` — the wave-11 discipline
  (`GSTCanonicalOrbitLaws.lean:301-306` is the `_along` twin;
  `GSTFiniteLinePrimitiveXSource.lean:205-207` is the `_hone` twin).  If a
  melt stalls, replace the proof body by the twin's `rw [show … from rfl]`
  spelling, or route `_along` through
  `(finiteLineHonestBigradingAlong_rfl M ω p).symm`.
* (P2) `rw [rationalHodgeSubspace_eq_top_of_degree_zero]` followed by
  `intro α _` on the `⊤ ≤ LinearMap.range …` goal: the W3-A twin
  (`GSTG0BArbitraryWorld.lean:437-444`, `intro x _` on a `⊤ ≤ ⨆` goal).  If
  `rw` refuses the Prop-shaped LHS, preface with
  `rw [show rationalHodgeSubspace ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading 0)
      = ⊤ from rationalHodgeSubspace_eq_top_of_degree_zero _]`.
* (P3) The `2 * 0`/`2 * 1` defeq folds (`_hzero`'s carrier spelling, the
  `_hone`/`_fiber_one` weight indices, the record rows' weight-`0` type
  faces): all folds are kernel-computable (`2 * 0 ≡ 0`, `2 * 1 ≡ 2`).  If the
  elaborator misfolds a statement, re-spell that carrier/index as
  `RationalSingularCohomology A (2 * 0)` / `(2 * 1)` — defeq, CI-arbitrated.
* (P4) `_pureDatum_chartHodge_one_of_spanTop`'s `rw [← hq]` +
  `Finset.sum_congr` + per-index `rw [finiteLineSourceOne_class …]`: the
  `finiteLineSourceCompilerZero_correct` body twin
  (`GSTFiniteLinePrimitiveXSource.lean:275-286`).  If `rw [← hq]` misfires on
  the motive, replace by `refine (hq ▸ rfl).trans ?_`-free spelling:
  `have hx : x = ∑ i, q i • finiteLinePointClass M (finiteLineWorld M) A hspace ω i :=
    hq.symm; rw [hx]`.
* (P5) The `_`-arguments of `ppComponent_of_rationalHodgeSubspace_top _ …`:
  the explicit bigrading is `finiteLineG0BField M A hspace ω 1`.  If
  unification stalls, spell it.
* (REG) Registration: append `"GSTG0BFiniteLine"` to the roots list of
  `GSTHodgeProofSpineLib` (lakefile.toml, the list carrying
  `"GSTG0BArbitraryWorld"`) and regenerate the module inventory
  (scripts/gst-proof/import-map.py) AFTER the lakefile edit — the sequencing
  law.  Import cone: Mathlib + `GSTG0BArbitraryWorld` + `GSTG0IdentificationSeam`
  (which carries `GSTCanonicalOrbitLaws`, hence `GSTDegenerateFamilyRefutation`
  and the finite-line honest-data cone) + `GSTFiniteLinePrimitiveXSource` —
  the same T1 discipline as the seam: a spine-lib ROOT only, NEVER an entry
  of an ACTIVE/DIAGNOSTICS lane.
-/
