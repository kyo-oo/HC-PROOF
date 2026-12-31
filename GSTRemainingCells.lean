import Mathlib
import GSTConstructibleHCRegistry
import GSTFiniteLineHonestHodgeData
import GSTFiniteLinePrimitiveXSource
import GSTFiniteLineGeneralMLaw
import GSTFiniteLinePointsGateDischarge
import GSTCanonicalOrbitLaws
import GSTHodgeSingleHypothesisOrbitCore
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

/-!
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# G4-9 — THE REMAINING LIVE CELLS OF THE FINITE-POINT/LINE WORLDS

**Task (SWARM-G4, row 9):** *"the finite-point/line worlds' live cells not
yet closed (any weight where the HC row is open) — close them."*

The open-cell map is the landed registry (`GSTConstructibleHCRegistry`,
kernel-registered at `5afdba9`).  At the honest data every weight of both
worlds is closed (registry rows 1, 2 — `finitePoint_honest_hcCellClosed`,
`finiteLine_hcCellClosed`).  What the registry leaves OPEN at these two
worlds is exactly the following five cell families, and this module closes
every one that is closable from the landed corpus:

| # | Cell (world, datum, weight) | Registry status before | This module |
|---|---|---|---|
| A | `finitePointWorld (M+1)`, ANY datum with the honest analytification, ALL weights | `0` under the mass-map seam (row 1' zero), `≥ 1` dead (row 1' pos) — never packaged | **CLOSED** as one row (`anyDatum_finitePoint_hcCellClosed`) |
| B | `finitePointWorld (M+1)`, the CANONICAL record, positive weights | NO row (row 1'' is weight `0` only) | **CLOSED** under `hA` ALONE (the honest vanishing; the bigrading never read) |
| B' | `finitePointWorld (M+1)`, the CANONICAL record, ALL weights | weight `0` under `hA`/`hgenuine` (row 1'') | **CLOSED** at every weight under `hA`+`hgenuine` (through the orbit-law trap) |
| C | `finiteLineWorld M`, ANY datum with the honest space, weight `0` (LIVE: `H⁰ ≃ ℚ^M`) | NO row at all | **CLOSED** under the space seam + the weight-`0` class-map seam |
| D | `finiteLineWorld M`, ANY datum with the honest space, weight `1` (LIVE: the point-class span) | NO row at all | **CLOSED** under the space seam + the weight-`1` bigrading/class-map seams |
| E | `finiteLineWorld M`, the CANONICAL record, ALL weights (the record's only live cells are `0` and `1`) | NO row at all | **CLOSED** three ways: weight `0` under the space seam + the weight-`0` class seam (NO `hA`, NO FL gates); weight `1` under the space seam + the two weight-`1` seams; ALL weights under the wave-11 field identification (`hA`/`hbig`/`hcl`) through `canonical_finiteLine_orbitLaw` + the trap |

The engines are ALL owner's-maths, all landed:

* **THE PER-CHART ORBIT TRAP (§0).**  One cyclic realized-correspondence
  certificate at a chart forces `AlgebraicHodgeSubspace = ⊤` there
  (`RealizedCorrespondenceKrylovCertificate.algebraicHodgeSubspace_eq_top`,
  `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:128-136` — the
  certificate's own trapped-orbit law, the engine inside the corpus's
  `chartHodgeStatement_of_GSTHypothesis`, `GSTStratificationGate.lean:446-459`).
  Packaged here at the certificate and at the single-fold orbit law.
* **THE A-TYPED COMPILERS (§2).**  The honest line datum's source compilers
  are A-TYPED at every honest-space analytification
  (`finiteLineSourceCompilerZero_correct`,
  `finiteLineSourceCompilerOne_correct`,
  `GSTFiniteLinePrimitiveXSource.lean:258-264, :309-317`): the class of the
  compiled cycle IS the class, for EVERY degree-`0` class and EVERY class of
  the honest weight-`1` fiber.  The any-datum rows feed an arbitrary datum's
  fields through the identification premises and fire the compilers
  verbatim — the same engine the honest rows run, never restated.
* **THE IDENTIFICATION SEAMS, SHARPENED (§2-§3).**  The registry's canonical
  rows ride `hA` (the whole analytification).  The line world's any-datum
  rows ride only the SPACE seam
  `hspace : D.analytification.space = TopCat.of (sphereUnionSpace M)` — the
  honest datum constructor `finiteLineHodgeDataHonest M A hspace ω`
  (`GSTFiniteLineHonestHodgeData.lean:202-217`) is A-typed and needs nothing
  else — so the canonical weight-`0` cell closes with NO `hA` and NONE of the
  FL gates (FL-PURITY/FL-H2/FL-VANISH are about the BIGRADING; weight `0`
  never reads it — the degree-`0` fiber is `⊤` for every datum,
  `rationalHodgeSubspace_eq_top_of_degree_zero`,
  `GSTFinitePointHodgeData.lean:460-476`).

**Non-vacuity (the self-checks, §2').**  The any-datum rows re-derive the
registry's honest row-2 cells at `lineDatum M ω` through the NEW engine
(`lineDatum_hcCellClosed_zero_of_anyDatum`,
`lineDatum_hcCellClosed_one_of_anyDatum`), via the one-datum melt
`lineDatum_eq_honest` (the two spellings of the honest line datum are ONE
datum, `rfl`) — the new engine provably contains the landed rows, and the
two closed-world receipts intersect.

**The honest residue, named with routes (never re-dressed as a gate):**

* **THE ANY-DATUM DEAD COLUMN at the line world (`p ≥ 2`).**  A datum with a
  wild bigrading (e.g. the pure reading, fiber `⊤`) has a LIVE `p ≥ 2` chart
  unless the honest group vanishes.  The closing input is
  `Subsingleton (RationalSingularCohomology D.analytification (2 * p))` —
  the GROUP-level honest vanishing FL-VANISH
  (`H^{2p}(sphereUnionSpace M) = 0`, `p ≥ 2`; the sphere-union is the sigma
  union of `M` 2-spheres, `GSTSphereUnionComponents.lean:169-170`).  Open,
  classical-unimplemented; the generic registry row
  `hcCellClosed_of_cohomology_subsingleton`
  (`GSTConstructibleHCRegistry.lean:157-164`) closes the cell the moment it
  lands — restated here as the line-world row
  `anyDatum_line_dead_hcCellClosed_of_vanishing` to pin the gate's location.
  The finite-point world needs NO such gate: its group vanishing is landed
  (`finitePointCohomology_subsingleton`,
  `GSTFinitePointCohomology.lean:607-608`).
* **FL-H2** (`H²(sphereUnionSpace M) = span of the point classes`): gates the
  pure-reading weight-`1` cell and the record's `hbig` face at weight `1`
  (via `finiteLine_hbig_of_gates`, `GSTG0IdentificationSeam.lean:405`).  The
  route is Mayer–Vietoris along the components; nothing in the corpus
  computes it.  NOT consumed anywhere here.
* **The record-without-seam cells.**  For an arbitrary `inp :
  ClassicalG0Inputs` the canonical fields at these worlds are free — the
  weight-`0` canonical cell of the finite-point world is REFUTED for a
  zero class map (`noOrbitLawForZeroCycleClass`, the W4-I §1.1 kill), so no
  seam-free row can exist.  The seams carried here are M1 instances (audit
  W2-I R6): the space seam, the class-map seams, the wave-11 field
  identification.

## CI REPAIR POINTS (P1–P6; every fallback is a re-spelling, never new math)

* **P1 — the canonical projection melts.**  `canonicalGenuineFamilyOf` is a
  plain `def` assembling a structure literal
  (`GSTCanonicalGenuineFamily.lean:296-299`), so the three field projections
  are `rfl`-equal to the record's fields; the corpus lands the
  analytification/cycleClass receipts
  (`canonicalGenuineFamilyOf_analytification`/`_cycleClass`,
  `GSTCanonicalGenuineFamily.lean:303-313`), and this module lands the
  missing `hodgeBigrading` twin (`canonicalGenuineFamilyOf_hodgeBigrading`,
  §3's preamble).
  §3 rewrites with all three; fallbacks: `show` the field form, or
  `Eq.mpr` transpositions through the same receipts.
* **P2 — proof-irrelevance at the `hspace`/`ω` slots.**  The honest datum's
  `hspace` argument is a proof; two defeq-typed proofs are interchangeable
  by proof irrelevance (the corpus's own discipline:
  `anyDatum_capacity_cyclic M (finitePointHodgeData (M+1)) rfl rfl`,
  `GSTFinitePointCapacityAssembly.lean:808-811`).  Where a `have` closes by
  `exact hsp`/`exact hbig1` across an `hspace`-spelling difference, the
  fallback is the explicit melt chain (`rw [lineDatum_analytification]`
  first, then the receipt), never a new lemma.
* **P3 — the `rw [← hbig1]` direction** in the weight-`1` membership
  transport.  Fallback: `rw [hbig1] at hα; exact hα` (the corpus's
  rw-at-hypothesis idiom, `GSTFiniteLineGeneralMLaw.lean:234`).
* **P4 — the match-iota `rfl`s** (`lineDatum_eq_honest`, the non-vacuity
  premises, both arms).  Both sides of each are the same structure-literal
  arm spelled through `@[reducible] lineDatum` vs `finiteLineHodgeDataHonest`
  (`GSTFiniteLineChartBasis.lean:163-182`,
  `GSTFiniteLineHonestHodgeData.lean:202-217`); fallback: the two-step
  rewrite `rw [lineDatum_analytification, lineDatum_eq_honest]` (the `rw`
  closes the syntactic goal itself), or
  `simp only [lineDatum_analytification, lineDatum_eq_honest]`.
* **P5 — the `omega`/`Nat.succ_pos` side goals** (the `2 * p ≠ 0` feed of
  `finitePointCohomology_subsingleton`; the `q + 1` positivity of the dead
  split): green twins at `GSTConstructibleHCRegistry.lean:207-209` and
  `GSTFinitePointCapacityAssembly.lean:754-755`.
* **P6 — registration.**  Land FLAT at the repo root as a
  `GSTHodgeProofSpineLib` ROOT + the `GSTSourceConstructionLib` double
  registration + the long-lane trigger path, per REGISTRATION-RECIPE §4.  The
  import cone carries the `GSTTwelvePoint*` taint through
  `GSTConstructibleHCRegistry`/`GSTAssemblyIntegration` — legal ONLY as a
  spine-lib ROOT (T1); NEVER an import of an ACTIVE/DIAGNOSTICS lane entry.

## HONESTY LEDGER

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide` (the only
textual hits are this prose ledger and the `#print axioms` receipt commands —
the corpus's own pattern).  Every proof is a short composition of
kernel-landed corpus rows; the two any-datum compiler rows are the honest
datum's own engines re-fired under explicit identification premises.
Expected axiom set of every receipt: `[propext, Classical.choice,
Quot.sound]` (the compilers ride the disclosed `Classical.choice` of the
span witness — the corpus's own honesty marker,
`GSTFiniteLinePrimitiveXSource.lean:289-304`).
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeExactClayStatement
open GSTStratificationGate
open GSTCanonicalGenuineFamily
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTCanonicalOrbitLaws
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePrimitiveXSource
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointsGateDischarge
open GSTAssemblyIntegration
open GSTConstructibleHCRegistry

namespace GSTRemainingCells

/-! ## §0 The per-chart orbit trap (the engine) -/

/-- **ONE CYCLIC CERTIFICATE CLOSES ONE CELL.**  The certificate's own
trapped-orbit law: the Krylov orbit spans the fiber, every orbit element is
an algebraic cycle class (`hodgeOrbit_algebraic`), hence the algebraic
Hodge subspace of the chart is the whole fiber.  This is the per-chart slice
of the corpus's `chartHodgeStatement_of_GSTHypothesis`
(`GSTStratificationGate.lean:446-459`), packaged at a single datum — the
engine the wave-2/3 certification layer and the W2-9 stratification strike
used by name. -/
theorem hcCellClosed_of_cyclic_certificate
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p : Nat} (C : RealizedCorrespondenceKrylovCertificate V H p)
    (hcyc : C.IsKrylovCyclic) : HCCellClosed V H p :=
  C.algebraicHodgeSubspace_eq_top hcyc

/-- **THE ORBIT TRAP AT THE SINGLE-FOLD LAW.**  A datum satisfying the
single-fold orbit law at every weight has every HC cell closed: one cyclic
certificate per weight, one application of the trap per weight.  The
elementwise twin (`exactHodge_of_one_GST_fold_orbit`,
`GSTHodgeSingleHypothesisOrbitCore.lean:40-45`) + the registry's
`hcCellClosed_of_everyHodgeClass` give the same row; the certificate route
is the shorter composition. -/
theorem hcCellClosed_of_orbitLaw
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h : NativeGSTSingleFoldOrbitLaw V H) (p : Nat) :
    HCCellClosed V H p := by
  obtain ⟨C, hcyc⟩ := h p
  exact hcCellClosed_of_cyclic_certificate C hcyc

/-! ## §1 The finite-point world — the any-datum row and the canonical rows -/

/-- **ROW 1' PACKAGED: every weight of every honest-analytification datum.**
The registry's two row-1' cells (weight `0` under the mass-map seam,
positive weights dead) composed into the all-weights row at ANY datum of
the finite-point world.  The twin route: `anyDatum_orbitLaw`
(`GSTFinitePointCapacityAssembly.lean:761-767`) + the §0 trap. -/
theorem anyDatum_finitePoint_hcCellClosed (M : ℕ)
    (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (hgenuine : D.cycleClass 0 = zeroCycleClassAlong M hA)
    (p : Nat) : HCCellClosed (finitePointWorld (M+1)) D p := by
  rcases p with _ | q
  · exact finitePoint_anyDatum_hcCellClosed_zero M D hA hgenuine
  · exact finitePoint_anyDatum_hcCellClosed_of_pos M D hA (q + 1)
      (Nat.succ_pos q)

/-- **THE CANONICAL POSITIVE CELLS UNDER `hA` ALONE.**  The record's
positive-weight cells at the finite-point world are DEAD once the record's
analytification there is the honest one: the honest vanishing
(`finitePointCohomology_subsingleton`, `GSTFinitePointCohomology.lean:607`)
through the registry's datum-blind dead row.  NO `hgenuine`, NO `hbig` —
the bigrading field is never read.  Sharper than the orbit-law route; the
complement of the registry's weight-`0` row 1''. -/
theorem canonical_finitePoint_pos_hcCellClosed (M : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M+1))
      = finitePointAnalytification (M+1))
    (p : Nat) (hp : 0 < p) :
    HCCellClosed (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p := by
  have hA' : (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))).analytification
      = finitePointAnalytification (M+1) := by
    rw [canonicalGenuineFamilyOf_analytification]
    exact hA
  have hvan : Subsingleton (RationalSingularCohomology
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))).analytification
      (2 * p)) := by
    rw [hA']
    exact finitePointCohomology_subsingleton (M + 1) (2 * p) (by omega)
  exact hcCellClosed_of_cohomology_subsingleton hvan

/-- **ROW 1'' COMPLETED: every weight of the canonical record at the
finite-point world, under the two record-field seams.**  The orbit-law
route: `finite_world_orbit_law_row`
(`GSTAssemblyIntegration.lean:178-185`, the corpus's canonical finite-point
law) + the §0 trap packages ALL weights at once — weight `0` through the
fired capacity engine (the same content as the registry's row 1'' via
`finite_world_residual_row`), the dead weights through the law's own free
certificates.  `hgenuine` is the record's weight-`0` class-map seam
(an M1 instance, audit W2-I R6), carried openly. -/
theorem canonical_finitePoint_hcCellClosed (M : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M+1))
      = finitePointAnalytification (M+1))
    (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
      = zeroCycleClassAlong M hA)
    (p : Nat) :
    HCCellClosed (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p :=
  hcCellClosed_of_orbitLaw
    (finite_world_orbit_law_row M inp hA hgenuine) p

/-! ## §2 The finite-line world, ANY datum — the two live cells -/

/-- **THE ANY-DATUM WEIGHT-`0` CELL AT THE LINE WORLD (LIVE: `H⁰ ≃ ℚ^M`).**
Any datum whose analytification has the honest sphere-union SPACE and whose
weight-`0` class map is the honest component mass map has its weight-`0`
cell closed: the weight-`0` fiber is `⊤` for every datum (the degree-`0`
top law — the Hodge premise is vacuous), and the honest datum's A-typed
weight-`0` compiler manufactures the cycle for EVERY degree-`0` class
(`finiteLineSourceCompilerZero_correct`,
`GSTFiniteLinePrimitiveXSource.lean:258-264`).  The finite-point twin is
`finitePoint_anyDatum_hcCellClosed_zero`; the engine here is the line
world's own component machine — the honest datum is DISCONNECTED (`M`
2-spheres), so the augmentation would collapse the component classes
(`augmentation_collapses_component_classes`,
`GSTG0CArbitraryWorld.lean:327-332`); the honest map is the component mass
map, and the compiler is its readout (`span_range_finiteLineComponentClass`,
`GSTFiniteLineGeneralMLaw.lean:417-445`, inside the compiler's own proof).
NO `hA`, NO `hbig`: the space seam + the weight-`0` class-map seam close
the cell.  The `ω` binder is inert at this weight (the honest datum's
weight-`0` arm never reads it) and carried only for the uniform honest-datum
spelling. -/
theorem anyDatum_line_chartHodge_zero (M : ℕ) [NeZero M]
    (D : HodgeBigradedBettiData (finiteLineWorld M))
    (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hcl0 : D.cycleClass 0 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 0) :
    ChartHodgeStatement (finiteLineWorld M) D 0 := by
  intro α _
  refine LinearMap.mem_range.mpr
    ⟨finiteLineSourceCompilerZero M D.analytification hspace α, ?_⟩
  rw [hcl0]
  exact finiteLineSourceCompilerZero_correct M D.analytification hspace ω α

/-- Row §2-zero in the landed cell form. -/
theorem anyDatum_line_hcCellClosed_zero (M : ℕ) [NeZero M]
    (D : HodgeBigradedBettiData (finiteLineWorld M))
    (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hcl0 : D.cycleClass 0 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 0) :
    HCCellClosed (finiteLineWorld M) D 0 :=
  hcCellClosed_of_chartHodgeStatement
    (anyDatum_line_chartHodge_zero M D hspace ω hcl0)

/-- **THE ANY-DATUM WEIGHT-`1` CELL AT THE LINE WORLD (LIVE: the point-class
span).**  Any datum whose analytification has the honest space and whose
weight-`1` bigrading and class map are the honest ones has its weight-`1`
cell closed: the fiber transports along `hbig1` to the honest fiber — the
span of the honest source classes — and the A-typed weight-`1` compiler
manufactures the cycle for every class of that fiber
(`finiteLineSourceCompilerOne_correct`,
`GSTFiniteLinePrimitiveXSource.lean:309-317`).  NO liveness fence: the
span certificate exists at every `ω` (independence is never read — the
registry's own fence discipline for row 2). -/
theorem anyDatum_line_chartHodge_one (M : ℕ) [NeZero M]
    (D : HodgeBigradedBettiData (finiteLineWorld M))
    (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hbig1 : D.hodgeBigrading 1 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).hodgeBigrading 1)
    (hcl1 : D.cycleClass 1 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 1) :
    ChartHodgeStatement (finiteLineWorld M) D 1 := by
  intro α hα
  have hα' : α ∈ rationalHodgeSubspace
      ((finiteLineHodgeDataHonest M D.analytification hspace ω).hodgeBigrading 1) := by
    rw [← hbig1]
    exact hα
  refine LinearMap.mem_range.mpr
    ⟨finiteLineSourceCompilerOne M D.analytification hspace ω α hα', ?_⟩
  rw [hcl1]
  exact finiteLineSourceCompilerOne_correct M D.analytification hspace ω α hα'

/-- Row §2-one in the landed cell form. -/
theorem anyDatum_line_hcCellClosed_one (M : ℕ) [NeZero M]
    (D : HodgeBigradedBettiData (finiteLineWorld M))
    (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hbig1 : D.hodgeBigrading 1 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).hodgeBigrading 1)
    (hcl1 : D.cycleClass 1 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 1) :
    HCCellClosed (finiteLineWorld M) D 1 :=
  hcCellClosed_of_chartHodgeStatement
    (anyDatum_line_chartHodge_one M D hspace ω hbig1 hcl1)

/-- **THE ANY-DATUM DEAD COLUMN AT THE LINE WORLD — the FL-VANISH slot.**
The `p ≥ 2` cell of ANY datum closes the moment the honest group vanishes
in degree `2p` — the registry's datum-blind row, restated at the line world
to pin WHERE the named classical gate FL-VANISH
(`Subsingleton (RationalSingularCohomology _ (2 * p))`, `p ≥ 2` — the
group-level honest vanishing `H^{2p}(sphereUnionSpace M) = 0`) lands.  The
finite-point world needs no twin: its group vanishing is landed.  This row
is a location pin, not a new engine. -/
theorem anyDatum_line_dead_hcCellClosed_of_vanishing (M : ℕ) [NeZero M]
    (D : HodgeBigradedBettiData (finiteLineWorld M))
    (p : Nat) (hp : 1 < p)
    (hvan : Subsingleton
      (RationalSingularCohomology D.analytification (2 * p))) :
    HCCellClosed (finiteLineWorld M) D p :=
  hcCellClosed_of_cohomology_subsingleton hvan

/-! ## §2' Non-vacuity — the new engine re-derives the registry's honest rows -/

/-- **THE TWO SPELLINGS OF THE HONEST LINE DATUM ARE ONE DATUM.**  The
registry's row-2 datum `lineDatum M ω`
(`GSTFiniteLineChartBasis.lean:163-182`) and the A-typed honest datum at the
constructed analytification (`finiteLineHodgeDataHonest M A hspace ω`,
`GSTFiniteLineHonestHodgeData.lean:202-217`) have the same three field
arms at `A := finiteLineAnalytificationUnconditional M`,
`hspace := finiteLineAnalytificationUnconditional_space M` — `rfl` through
the structure literals (P4 fallback recorded in the module header). -/
theorem lineDatum_eq_honest (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    lineDatum M ω =
      finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω :=
  rfl

/-- **NON-VACUITY, WEIGHT `0`.**  The §2 engine fed the honest datum
re-derives the registry's row-2 weight-`0` cell
(`finiteLine_zero_hcCellClosed` /
`GSTWeaponPackaging.lineZeroAlgebraicHodgeSubspace_eq_top` — a DIFFERENT
proof of the same cell): the space receipt from `lineDatum_analytification`
(`GSTFiniteLineChartBasis.lean:185-189`), the class-map premise by the
one-datum melt (`rfl`, P4). -/
theorem lineDatum_hcCellClosed_zero_of_anyDatum (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    HCCellClosed (finiteLineWorld M) (lineDatum M ω) 0 :=
  anyDatum_line_hcCellClosed_zero M (lineDatum M ω)
    (finiteLineAnalytificationUnconditional_space M) ω
    (by rfl)

/-- **NON-VACUITY, WEIGHT `1`.**  The weight-`1` twin: the §2 engine
re-derives the registry's row-2 weight-`1` cell
(`finiteLine_one_hcCellClosed` /
`GSTFiniteLineCapacityChart.lineOne_chartHodgeStatement` — different proof,
same cell) at the honest datum, both identification premises by the
one-datum melt (`rfl`, P4). -/
theorem lineDatum_hcCellClosed_one_of_anyDatum (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    HCCellClosed (finiteLineWorld M) (lineDatum M ω) 1 :=
  anyDatum_line_hcCellClosed_one M (lineDatum M ω)
    (finiteLineAnalytificationUnconditional_space M) ω
    (by rfl)
    (by rfl)

/-- **THE MISSING CANONICAL FIELD RECEIPT** — the `hodgeBigrading` twin of
the corpus's `canonicalGenuineFamilyOf_analytification`/`_cycleClass`
(`GSTCanonicalGenuineFamily.lean:303-313`): the canonical datum's bigrading
field is the record's bigrading field, definitionally (the family assembles
the structure literal from the three fields).  Landed here because §3's
weight-`1` row is the first canonical row that must REWRITE the bigrading
projection. -/
theorem canonicalGenuineFamilyOf_hodgeBigrading (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (canonicalGenuineFamilyOf inp V).hodgeBigrading p = inp.hodgeBigrading V p :=
  rfl

/-! ## §3 The finite-line world, the canonical record — its only live cells -/

/-- **THE CANONICAL WEIGHT-`0` CELL AT THE LINE WORLD — NO `hA`, NO FL
GATES.**  The record's weight-`0` cell closes from the SPACE seam and the
weight-`0` class-map seam alone: the canonical datum's analytification and
class map are the record's fields (definitionally,
`canonicalGenuineFamilyOf_analytification`/`_cycleClass`,
`GSTCanonicalGenuineFamily.lean:303-313`), and §2's any-datum row fires.
The weight-`0` cell never reads the bigrading, so the FL-PURITY/FL-H2/
FL-VANISH decomposition of `hbig` is not merely undischarged — it is
UNNECESSARY at this weight.  Both seams are M1 instances (audit W2-I R6),
carried openly. -/
theorem canonical_line_zero_hcCellClosed (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hsp : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (hcl0 : inp.cycleClass (finiteLineWorld M) 0 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hsp ω).cycleClass 0) :
    HCCellClosed (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 0 := by
  have hsp' : (canonicalGenuineFamilyOf inp (finiteLineWorld M)).analytification.space
      = TopCat.of (sphereUnionSpace M) := by
    rw [canonicalGenuineFamilyOf_analytification]
    exact hsp
  have hcl0' : (canonicalGenuineFamilyOf inp (finiteLineWorld M)).cycleClass 0 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hsp ω).cycleClass 0 := by
    rw [canonicalGenuineFamilyOf_cycleClass]
    exact hcl0
  exact anyDatum_line_hcCellClosed_zero M _ hsp' ω hcl0'

/-- **THE CANONICAL WEIGHT-`1` CELL AT THE LINE WORLD — the space seam + the
two weight-`1` seams.**  The record's weight-`1` cell closes from the space
seam and the weight-`1` bigrading/class-map seams (both M1 instances, the
`hbig`/`hcl` faces at exactly this weight): the canonical fields melt to
the record fields and §2's any-datum row fires.  No liveness fence. -/
theorem canonical_line_one_hcCellClosed (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hsp : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (hbig1 : inp.hodgeBigrading (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hsp ω).hodgeBigrading 1)
    (hcl1 : inp.cycleClass (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hsp ω).cycleClass 1) :
    HCCellClosed (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 1 := by
  have hsp' : (canonicalGenuineFamilyOf inp (finiteLineWorld M)).analytification.space
      = TopCat.of (sphereUnionSpace M) := by
    rw [canonicalGenuineFamilyOf_analytification]
    exact hsp
  have hbig1' : (canonicalGenuineFamilyOf inp (finiteLineWorld M)).hodgeBigrading 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hsp ω).hodgeBigrading 1 := by
    rw [canonicalGenuineFamilyOf_hodgeBigrading]
    exact hbig1
  have hcl1' : (canonicalGenuineFamilyOf inp (finiteLineWorld M)).cycleClass 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hsp ω).cycleClass 1 := by
    rw [canonicalGenuineFamilyOf_cycleClass]
    exact hcl1
  exact anyDatum_line_hcCellClosed_one M _ hsp' ω hbig1' hcl1'

/-- **THE CANONICAL LINE ROW, ALL WEIGHTS — the wave-11 identification.**
Under the record-field identification with the honest datum at the
constructed analytification (`hA`; `hbig`/`hcl` in the
`finiteLineHonest*Along` spelling — the exact premises of the corpus's
`canonical_finiteLine_orbitLaw`, `GSTCanonicalOrbitLaws.lean:352-366`), the
canonical datum satisfies the single-fold orbit law, and the §0 trap closes
EVERY cell — the live weights through the law, the dead weights through the
same law (the honest datum's dead fibers carry their own free certificates
inside the landed law).  This is the line-world twin of the registry's row
1''; `hbig` here IS the FL-PURITY/FL-H2/FL-VANISH composite face (the
sharpened §3 rows above show the live cells need none of it). -/
theorem canonical_line_hcCellClosed_of_identification (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M)
      = finiteLineAnalytificationUnconditional M)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading (finiteLineWorld M) p =
      finiteLineHonestBigradingAlong M hA ω p)
    (hcl : ∀ p : ℕ, inp.cycleClass (finiteLineWorld M) p =
      finiteLineHonestCycleClassAlong M hA ω p)
    (p : Nat) :
    HCCellClosed (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) p :=
  hcCellClosed_of_orbitLaw
    (canonical_finiteLine_orbitLaw M inp ω hA hbig hcl) p

/-! ## §4 The coverage receipt — what this module adds to the registry -/

/-- **THE FINITE-POINT REMAINING CELLS, CLOSED.**  The three finite-point
rows of this module as one conjunction: the any-datum all-weights row, the
canonical positive row (`hA` alone), the canonical all-weights row
(`hA` + `hgenuine`).  Together with the registry's rows 1/1'/1'' this
exhausts the finite-point world's cell map: honest data (landed), any
honest-analytification datum (this module), the record under the two record
seams (this module); the seam-free record cells are REFUTABLE-class open
(the zero class map), never closable here. -/
def finitePoint_remaining_cells_closedStatement : Prop :=
    (∀ (M : ℕ) (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
        (hA : D.analytification = finitePointAnalytification (M+1)),
        D.cycleClass 0 = zeroCycleClassAlong M hA →
        ∀ p : Nat, HCCellClosed (finitePointWorld (M+1)) D p) ∧
    (∀ (M : ℕ) (inp : ClassicalG0Inputs),
        inp.analytification (finitePointWorld (M+1))
          = finitePointAnalytification (M+1) →
        ∀ p : Nat, 0 < p →
          HCCellClosed (finitePointWorld (M+1))
            (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p) ∧
    (∀ (M : ℕ) (inp : ClassicalG0Inputs)
        (hA : inp.analytification (finitePointWorld (M+1))
          = finitePointAnalytification (M+1)),
        inp.cycleClass (finitePointWorld (M+1)) 0
          = zeroCycleClassAlong M hA →
        ∀ p : Nat,
          HCCellClosed (finitePointWorld (M+1))
            (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p)

theorem finitePoint_remaining_cells_closed : finitePoint_remaining_cells_closedStatement :=
  ⟨fun M D hA hg p => anyDatum_finitePoint_hcCellClosed M D hA hg p,
    fun M inp hA p hp => canonical_finitePoint_pos_hcCellClosed M inp hA p hp,
    fun M inp hA hg p => canonical_finitePoint_hcCellClosed M inp hA hg p⟩

/-- **THE FINITE-LINE REMAINING CELLS, CLOSED.**  The line-world rows of
this module as one conjunction: the any-datum weight-`0` cell, the
any-datum weight-`1` cell, the canonical weight-`0` cell (no FL gates), the
canonical weight-`1` cell, the canonical all-weights row under the wave-11
identification, and the FL-VANISH-slot dead row.  Together with the
registry's row 2 (honest data, all weights) and the non-vacuity receipts
§2', this exhausts the line world's cell map except the named classical
slots: FL-H2 (the pure-reading weight-`1` cell; the record's `hbig` face),
FL-VANISH (the any-datum dead column), and the seam-free record cells
(refutable-class). -/
def finiteLine_remaining_cells_closedStatement : Prop :=
    (∀ (M : ℕ) [NeZero M] (D : HodgeBigradedBettiData (finiteLineWorld M))
        (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2),
        D.cycleClass 0 =
          (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 0 →
        HCCellClosed (finiteLineWorld M) D 0) ∧
    (∀ (M : ℕ) [NeZero M] (D : HodgeBigradedBettiData (finiteLineWorld M))
        (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2),
        D.hodgeBigrading 1 =
          (finiteLineHodgeDataHonest M D.analytification hspace ω).hodgeBigrading 1 →
        D.cycleClass 1 =
          (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 1 →
        HCCellClosed (finiteLineWorld M) D 1) ∧
    (∀ (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (hsp : (inp.analytification (finiteLineWorld M)).space =
          TopCat.of (sphereUnionSpace M)),
        inp.cycleClass (finiteLineWorld M) 0 =
          (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
            hsp ω).cycleClass 0 →
        HCCellClosed (finiteLineWorld M)
          (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 0) ∧
    (∀ (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (hsp : (inp.analytification (finiteLineWorld M)).space =
          TopCat.of (sphereUnionSpace M)),
        inp.hodgeBigrading (finiteLineWorld M) 1 =
          (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
            hsp ω).hodgeBigrading 1 →
        inp.cycleClass (finiteLineWorld M) 1 =
          (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
            hsp ω).cycleClass 1 →
        HCCellClosed (finiteLineWorld M)
          (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 1) ∧
    (∀ (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (hA : inp.analytification (finiteLineWorld M)
          = finiteLineAnalytificationUnconditional M),
        (∀ p : ℕ, inp.hodgeBigrading (finiteLineWorld M) p =
          finiteLineHonestBigradingAlong M hA ω p) →
        (∀ p : ℕ, inp.cycleClass (finiteLineWorld M) p =
          finiteLineHonestCycleClassAlong M hA ω p) →
        ∀ p : Nat,
          HCCellClosed (finiteLineWorld M)
            (canonicalGenuineFamilyOf inp (finiteLineWorld M)) p) ∧
    (∀ (M : ℕ) [NeZero M] (D : HodgeBigradedBettiData (finiteLineWorld M))
        (p : Nat), 1 < p →
        Subsingleton (RationalSingularCohomology D.analytification (2 * p)) →
        HCCellClosed (finiteLineWorld M) D p)

theorem finiteLine_remaining_cells_closed : finiteLine_remaining_cells_closedStatement :=
  ⟨fun M _ D hspace ω hcl0 =>
      anyDatum_line_hcCellClosed_zero M D hspace ω hcl0,
    fun M _ D hspace ω hbig1 hcl1 =>
      anyDatum_line_hcCellClosed_one M D hspace ω hbig1 hcl1,
    fun M _ inp ω hsp hcl0 =>
      canonical_line_zero_hcCellClosed M inp ω hsp hcl0,
    fun M _ inp ω hsp hbig1 hcl1 =>
      canonical_line_one_hcCellClosed M inp ω hsp hbig1 hcl1,
    fun M _ inp ω hA hbig hcl p =>
      canonical_line_hcCellClosed_of_identification M inp ω hA hbig hcl p,
    fun M _ D p hp hvan =>
      anyDatum_line_dead_hcCellClosed_of_vanishing M D p hp hvan⟩

/-- **G4-9's DELIVERY.**  The two coverage conjunctions in one receipt: the
remaining live cells of the finite-point/line worlds are closed to the
exact extent the landed corpus allows, and every surviving openness is a
NAMED classical slot (FL-H2, FL-VANISH) or a record seam (an M1 instance) —
never a hidden hypothesis. -/
theorem remaining_live_cells_closed :
    finitePoint_remaining_cells_closedStatement ∧ finiteLine_remaining_cells_closedStatement :=
  ⟨finitePoint_remaining_cells_closed, finiteLine_remaining_cells_closed⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check hcCellClosed_of_cyclic_certificate
#check hcCellClosed_of_orbitLaw
#check canonicalGenuineFamilyOf_hodgeBigrading
#check anyDatum_finitePoint_hcCellClosed
#check canonical_finitePoint_pos_hcCellClosed
#check canonical_finitePoint_hcCellClosed
#check anyDatum_line_chartHodge_zero
#check anyDatum_line_hcCellClosed_zero
#check anyDatum_line_chartHodge_one
#check anyDatum_line_hcCellClosed_one
#check anyDatum_line_dead_hcCellClosed_of_vanishing
#check lineDatum_eq_honest
#check lineDatum_hcCellClosed_zero_of_anyDatum
#check lineDatum_hcCellClosed_one_of_anyDatum
#check canonical_line_zero_hcCellClosed
#check canonical_line_one_hcCellClosed
#check canonical_line_hcCellClosed_of_identification
#check finitePoint_remaining_cells_closed
#check finiteLine_remaining_cells_closed
#check remaining_live_cells_closed

#print axioms hcCellClosed_of_cyclic_certificate
#print axioms hcCellClosed_of_orbitLaw
#print axioms canonicalGenuineFamilyOf_hodgeBigrading
#print axioms anyDatum_finitePoint_hcCellClosed
#print axioms canonical_finitePoint_pos_hcCellClosed
#print axioms canonical_finitePoint_hcCellClosed
#print axioms anyDatum_line_chartHodge_zero
#print axioms anyDatum_line_hcCellClosed_zero
#print axioms anyDatum_line_chartHodge_one
#print axioms anyDatum_line_hcCellClosed_one
#print axioms anyDatum_line_dead_hcCellClosed_of_vanishing
#print axioms lineDatum_eq_honest
#print axioms lineDatum_hcCellClosed_zero_of_anyDatum
#print axioms lineDatum_hcCellClosed_one_of_anyDatum
#print axioms canonical_line_zero_hcCellClosed
#print axioms canonical_line_one_hcCellClosed
#print axioms canonical_line_hcCellClosed_of_identification
#print axioms finitePoint_remaining_cells_closed
#print axioms finiteLine_remaining_cells_closed
#print axioms remaining_live_cells_closed

end GSTRemainingCells

/-! ## Status note (drop-only, pre-registration)

CI-ONLY LAW HELD: no local Lean exists in this sandbox; nothing was compiled
here.  The module is a strike drop at `/home/z/my-project/strike-drops/`;
the integration agents commit it FLAT at the repo root, register it per the
module header's P6 (REGISTRATION-RECIPE §4: `GSTHodgeProofSpineLib` root +
`GSTSourceConstructionLib` + the long-lane trigger path, inventory regen
AFTER the lakefile edit, ONE commit, ONE push), and read the verdict:
`Built GSTRemainingCells` must appear in `gst-proof-spine.log`. -/
