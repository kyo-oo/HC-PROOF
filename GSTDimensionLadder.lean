import Mathlib
import GSTHodgeProofSpine
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTClassicalHodgeFiberedCosmology
import GSTGeometricRealizationStage2D
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTNativeCodimensionCyclePresentation
import GSTHypothesisBBHSAssembler
import GSTEmptyChartLaw

/-!
# THE DIMENSION LADDER (Wave 6, lane 6-c)

`NativeGSTSingleFoldOrbitLaw`
(GSTHodgeSingleHypothesisOrbitCore.lean:29-34) demands a cyclic
`RealizedCorrespondenceKrylovCertificate` at EVERY natural weight. Geometrically,
charts die above the carrier's dimension: above a coheight bound the
codimension-p strata are empty, the codimension-p cycle charts are trivial, and
— the classical half — the degree-2p fibers should vanish. This module is the
ladder that turns the infinitely-quantified orbit law into finitely many
live-weight obligations plus an above-d death gate, in the exact wave-5 record
wording: "certs at p ≤ d + dead above d ⇒ full law"
(research/proof-assembly/wave5/FARM_ROUND.md:103).

## §1 The ladder

`native_fold_orbit_law_of_bounded`: cyclic certificates at every weight `p ≤ d`
plus dead (subsingleton) rational Hodge fibers at every weight `p > d` imply
the FULL law. The dead-weight discharge is the active-cone dead-chart closer
`exists_cyclic_certificate_of_subsingleton_fiber`
(GSTHypothesisBBHSAssembler.lean:89-98, the restated dead branch of
`GSTTriangularAt.native`, GSTHodgeTriangularDischarge.lean:81-91): on a
subsingleton fiber the empty-word zero-seed certificate is cyclic because a
subsingleton module is spanned by zero. No dimension restriction occurs anywhere
in the certificate machinery; the theorem pins the dimension-blindness of the
reduction at EVERY `d ≥ 0`.

`native_fold_orbit_law_iff_bounded`: given the death-above gate, the full law is
EQUIVALENT to the finite (d+1)-weight slice `∀ p ≤ d, ∃ C, C.IsKrylovCyclic` —
the finitary sufficiency corollary: only finitely many charts ever need a
certificate.

An earlier ladder with this shape exists OUTSIDE the active import cone
(`native_gst_single_fold_orbit_law_of_dimension_ladder`,
GSTHigherDimensionalStressTest.lean:151-165, whose cone imports
`GSTNativeSingleFoldOrbitLawLanding`, itself importing the hard-banned
`GSTHypothesisSpanningCompilerFace`, GSTNativeSingleFoldOrbitLawLanding.lean:5).
This module is the active-cone spelling of the same reduction: the dead branch
cites the assembler's kernel-checked restatement, and no quarantined module is
imported.

## §2 What makes a weight dead

Death in this corpus is the SUBSINGULARITY OF THE RATIONAL (p,p) FIBER. The
corpus-supported sources of death, each converted here into the
`Subsingleton (ClassicalHodgeFiber V H p)` gate consumed by §1:

* the fiber is bottom (`rationalHodgeSubspace (H.hodgeBigrading p) = ⊥`,
  the bigrading-level death convention);
* the degree-2p rational singular cohomology is subsingleton — the §4 pattern of
  the empty-chart law (GSTEmptyChartLaw.lean:199-207), restated locally below
  with attribution;
* the chart itself is empty (`IsEmpty (ComplexPoint V)`) — the empty-chart free
  law (GSTEmptyChartLaw.lean:218-223) is dead at EVERY weight, folded into the
  ladder as a per-weight disjunct.

HONEST LIMIT. A cycle-space triviality (`Subsingleton (codimensionCycles V.X p)`,
provable in §3 from an empty codimension-p stratum) is NOT a death source for the
fiber: `ClassicalHodgeFiber V H p` is a submodule of the degree-2p rational
singular cohomology (GSTClassicalHodgeFiberedCosmology.lean:44-48,
GSTGeometricRealizationStage2G.lean:103-118) with no definitional dependence on
the codimension-p strata, and the corpus contains NO theorem turning cycle-side
emptiness into fiber-side death. The fiber death above `d` therefore remains an
explicit HYPOTHESIS of every ladder statement here.

## §3 The chart level: genuine coheight machinery

The corpus DOES carry genuine order/coheight machinery: a codimension-p point is
exactly a coheight-p point (GSTNativeCodimensionCyclePresentation.lean:33-34),
the stalk Krull dimension equals the coheight
(GSTClassicalHodgeSchemeCodimensionStalk.lean:31-34, Mathlib's
`AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`), and coheight is ℕ∞-valued
with the standard cast API (pinned snapshot Order_KrullDimension.lean:100;
corpus cast usage GSTClassicalHodgeSeparatorRelativeCoheightOne.lean:145 and
GSTFiniteLinePointAlgebra.lean:1215). From a coheight bound `d` this module
proves the chart-level half of the dimension bookkeeping:

* `isEmpty_codimensionPoint_of_coheight_le`: no point has coheight above `d`,
  so every codimension-p stratum with `d < p` is empty;
* `subsingleton_codimensionCycles_of_isEmpty`: an empty exact stratum makes the
  codimension-p cycle chart trivial (every native codimension-p cycle is zero;
  the point-normal-form support pattern, GSTClassicalHodgePointNormalForm.lean:104-107).

What remains CLASSICAL, explicitly NOT discharged here: (i) the coheight bound
itself for a smooth projective complex carrier — the corpus has no theorem
bounding all point coheights by a scheme-level dimension; (ii) the cohomological
half of the vanishing — the corpus has NO dimension theory for rational singular
cohomology (only the empty-SPACE case is proved, GSTEmptyChartLaw.lean:151-180),
so the degree-2p subsingletonity above `d` enters as the HYPOTHESIS `hvanish` of
the ladder's dimension instantiation
`native_fold_orbit_law_of_bounded_cohomology_vanishing`. Both discharges are
G0-classical-debt tasks and are NOT silently assumed anywhere in this file.

## §4 Family level

`GSTHypothesis_of_bounded_family` and `GSTHypothesis_iff_bounded_family`: for a
family `data : GSTHodgeProofSpine.HodgeDataFamily` with a per-world bound
`dbound`, per-world live certificates and per-world death-above assemble into —
and are equivalent to — the full `GSTHodgeProofSpine.GSTHypothesis data`
(the spine's exact spelling, GSTHodgeProofSpine.lean:13-16).

## §5 Consumption

`hodge_pattern_closure_of_bounded` composes the ladder with
`GSTHodgeProofSpine.closeAt` (GSTHodgeProofSpine.lean:22-26): the pattern
(finitely many cyclic certificates + dead above) closes BOTH conjecture forms at
the world.

Zero sorry, zero new axioms, no native_decide. Every classical or hypothetical
input is a labeled hypothesis of exactly the statement that consumes it; the
GitHub CI lane owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTHypothesisBBHSAssembler
open GSTNativeCodimensionCyclePresentation
open GSTHodgeProofSpine
open GSTEmptyChartLaw

namespace GSTDimensionLadder

/-! ## §1 The dimension ladder -/

/-- **THE DIMENSION LADDER.** Cyclic Krylov certificates at every live weight
`p ≤ d`, plus honestly dead (subsingleton) rational Hodge fibers at every
weight `p > d`, imply the FULL `NativeGSTSingleFoldOrbitLaw`.

The live weights consume the hypothesis certificates verbatim; the dead weights
consume the active-cone dead-chart closer
`exists_cyclic_certificate_of_subsingleton_fiber`
(GSTHypothesisBBHSAssembler.lean:89-98): on a subsingleton fiber the empty-word
zero-seed certificate is cyclic. The death-above gate is a HYPOTHESIS —
see §2 and §3 of the module docstring for exactly which classical inputs would
discharge it; this theorem claims only the reduction. -/
theorem native_fold_orbit_law_of_bounded
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (habove : ∀ p : Nat, d < p →
      Subsingleton (ClassicalHodgeFiber V H p)) :
    NativeGSTSingleFoldOrbitLaw V H := by
  intro p
  by_cases hpd : p ≤ d
  · exact hbelow p hpd
  · have hlt : d < p := by omega
    exact exists_cyclic_certificate_of_subsingleton_fiber (habove p hlt)

/-- **THE FINITARY SUFFICIENCY COROLLARY.** Under the death-above gate, the
full orbit law is EQUIVALENT to the finite slice: cyclic certificates are only
ever needed at the `d + 1` weights `p ≤ d`. The forward direction needs no
death hypothesis (the law a fortiori gives the slice); the backward direction
is the ladder `native_fold_orbit_law_of_bounded`. -/
theorem native_fold_orbit_law_iff_bounded
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (habove : ∀ p : Nat, d < p →
      Subsingleton (ClassicalHodgeFiber V H p)) :
    NativeGSTSingleFoldOrbitLaw V H ↔
      ∀ p : Nat, p ≤ d →
        ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
          C.IsKrylovCyclic := by
  constructor
  · intro hlaw p _hp
    exact hlaw p
  · intro hbelow
    exact native_fold_orbit_law_of_bounded V H d hbelow habove

/-! ## §2 What makes a weight dead: the corpus-supported death bridges -/

/-- **Bigrading-level death.** A rational (p,p) fiber that is bottom is a
subsingleton, hence dead for the ladder: only the zero class lives there, and
the zero class is spanned by the zero word. This is the generic form of the
bigrading-level dead-weight convention (the stash-bigrading gates of the
research corpus are the special case; the `subsingleton_hodgeFiber_of_eq_bot`
original sits in the banned-cone module
GSTNativeSingleFoldOrbitLawLanding.lean, so the three-line body is restated
here with attribution). -/
theorem classicalHodgeFiber_subsingleton_of_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p : Nat}
    (hbot : ClassicalHodgeFiber V H p = ⊥) :
    Subsingleton (ClassicalHodgeFiber V H p) := by
  refine ⟨fun x y => ?_⟩
  have hx : x.1 = 0 := by
    have hmem : x.1 ∈
        (⊥ : Submodule ℚ (RationalSingularCohomology H.analytification (2 * p))) := by
      have h0 : x.1 ∈ ClassicalHodgeFiber V H p := x.2
      rw [← hbot]
      exact h0
    exact (Submodule.mem_bot (R := ℚ)).mp hmem
  have hy : y.1 = 0 := by
    have hmem : y.1 ∈
        (⊥ : Submodule ℚ (RationalSingularCohomology H.analytification (2 * p))) := by
      have h0 : y.1 ∈ ClassicalHodgeFiber V H p := y.2
      rw [← hbot]
      exact h0
    exact (Submodule.mem_bot (R := ℚ)).mp hmem
  exact Subtype.ext (hx.trans hy.symm)

/-- **COHOMOLOGY-LEVEL DEATH — the corpus's actual conversion.** If the
degree-`2p` rational singular cohomology of the analytification is a
subsingleton, then the rational (p,p) Hodge fiber inside it is dead.

This is the §4 pattern of the empty-chart law
(GSTEmptyChartLaw.lean:199-207: a submodule of a subsingleton module is a
subsingleton), restated as a standalone death bridge so the ladder's gate can
be fed by any cohomology-vanishing input. It is the ONLY conversion from
ambient triviality to fiber death the corpus supports: nothing connects a
codimension-p cycle-space triviality to this fiber (see the module docstring's
honest limit). -/
theorem classicalHodgeFiber_subsingleton_of_cohomology_subsingleton
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p : Nat}
    (hco :
      Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V H p) :=
  ⟨fun x y => Subtype.ext (@Subsingleton.elim _ hco x.1 y.1)⟩

/-- **VANISHING-ABOVE ⇒ DEAD-ABOVE.** A degree-2p cohomology vanishing family
above the bound `d` converts, weight by weight, into exactly the death gate
consumed by the ladder. This is the death hypothesis shape a classical
dimension theory would produce. -/
theorem habove_of_cohomology_vanishing
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (d : Nat)
    (hvanish : ∀ p : Nat, d < p →
      Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    ∀ p : Nat, d < p →
      Subsingleton (ClassicalHodgeFiber V H p) :=
  fun p hp => classicalHodgeFiber_subsingleton_of_cohomology_subsingleton
    (hvanish p hp)

/-- **THE DIMENSION INSTANTIATION OF THE LADDER (conditional).** Certificates
below `d` plus the CLASSICAL cohomological vanishing above `d` give the full
law. The hypothesis `hvanish` is exactly the classical statement that a
degree-`2p` cohomology group of a `d`-dimensional carrier vanishes for
`2p > 2d`; the corpus proves this only in the empty-space case
(GSTEmptyChartLaw.lean:151-180) and it is NOT discharged here. The companion
chart-level half (empty strata and trivial cycle charts above `d`, provable
from a coheight bound) is §3 below; by the honest limit of the module
docstring it cannot replace `hvanish`. -/
theorem native_fold_orbit_law_of_bounded_cohomology_vanishing
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (hvanish : ∀ p : Nat, d < p →
      Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    NativeGSTSingleFoldOrbitLaw V H :=
  native_fold_orbit_law_of_bounded V H d hbelow
    (habove_of_cohomology_vanishing V H d hvanish)

/-- **THE LADDER WITH THE EMPTY-CHART DEATH FORM.** Above the bound, each
weight is dead EITHER because the whole chart is empty (no complex points:
the empty-chart law kills EVERY weight unconditionally,
GSTEmptyChartLaw.lean:218-223) or because its fiber is honestly subsingleton.
This is the per-chart dead/live disjunction shape of the assembler
(GSTHypothesisBBHSAssembler.lean:119-126), instantiated at the ladder's
above-`d` gate. -/
theorem native_fold_orbit_law_of_bounded_or_empty_chart
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (habove : ∀ p : Nat, d < p →
      IsEmpty (ComplexPoint V) ∨
        Subsingleton (ClassicalHodgeFiber V H p)) :
    NativeGSTSingleFoldOrbitLaw V H := by
  intro p
  by_cases hpd : p ≤ d
  · exact hbelow p hpd
  · have hlt : d < p := by omega
    rcases habove p hlt with hempty | hsub
    · exact exists_cyclic_certificate_of_subsingleton_fiber
        (classicalHodgeFiber_subsingleton_of_empty_chart hempty H p)
    · exact exists_cyclic_certificate_of_subsingleton_fiber hsub

/-! ## §3 The chart level: coheight bounds kill the codimension charts -/

/-- **COHEIGHT BOUND ⇒ EMPTY STRATA.** If every point of the scheme has
coheight at most `d`, then no codimension-`p` point exists above the bound:
`Order.coheight` is ℕ∞-valued (pinned snapshot Order_KrullDimension.lean:100),
so the bound compares against the natural cast via `ENat.coe_le_coe`
(corpus cast precedent: GSTClassicalHodgeSeparatorRelativeCoheightOne.lean:145).

The bound hypothesis is the CLASSICAL Krull-dimension input for the carrier:
the corpus proves coheight = stalk Krull dimension
(GSTClassicalHodgeSchemeCodimensionStalk.lean:31-34) but contains no theorem
bounding all point coheights of a smooth projective complex scheme, so the
bound is stated, not discharged. -/
theorem isEmpty_codimensionPoint_of_coheight_le
    {X : Scheme} (d : Nat)
    (hbd : ∀ x : X, Order.coheight x ≤ (d : ℕ∞)) :
    ∀ p : Nat, d < p → IsEmpty (CodimensionPoint X p) := by
  intro p hp
  refine ⟨fun x => ?_⟩
  have hle : Order.coheight x.1 ≤ (d : ℕ∞) := hbd x.1
  rw [x.2] at hle
  have hpd : p ≤ d := ENat.coe_le_coe.mp hle
  exact absurd hpd (by omega)

/-- **EMPTY STRATUM ⇒ TRIVIAL CYCLE CHART.** With no codimension-`p` points,
every native codimension-`p` cycle is zero (a nonzero coefficient at a point
would exhibit a coheight-`p` point in its support, contradicting emptiness), so
the codimension-`p` cycle submodule is a subsingleton. This is the chart-level
death: the codimension-`p` chart is trivially small. The support pattern is the
kernel-green point-normal-form argument
(GSTClassicalHodgePointNormalForm.lean:86-107).

By the module docstring's honest limit, this cycle-chart death is NOT fiber
death: the rational (p,p) fiber lives in cohomology and is NOT defined through
the cycle chart, so this theorem feeds bookkeeping and corollaries only. -/
theorem subsingleton_codimensionCycles_of_isEmpty
    {X : Scheme} (p : Nat)
    (hempty : IsEmpty (CodimensionPoint X p)) :
    Subsingleton (codimensionCycles X p) := by
  refine ⟨fun Z W => ?_⟩
  apply Subtype.ext
  ext y
  have hZy : (Z.1 : AlgebraicCycle X ℚ) y = 0 := by
    by_contra hne
    have hySupport : y ∈ (Z.1 : AlgebraicCycle X ℚ).support := hne
    haveI := hempty
    exact IsEmpty.false (⟨y, Z.2 hySupport⟩ : CodimensionPoint X p)
  have hWy : (W.1 : AlgebraicCycle X ℚ) y = 0 := by
    by_contra hne
    have hySupport : y ∈ (W.1 : AlgebraicCycle X ℚ).support := hne
    haveI := hempty
    exact IsEmpty.false (⟨y, W.2 hySupport⟩ : CodimensionPoint X p)
  show (Z.1 : AlgebraicCycle X ℚ) y = (W.1 : AlgebraicCycle X ℚ) y
  exact hZy.trans hWy.symm

/-- **COHEIGHT BOUND ⇒ TRIVIAL CYCLE CHARTS ABOVE THE BOUND.** Composition of
the two chart-level steps: above a coheight bound `d` every codimension-`p`
cycle chart is trivial. This is everything the corpus's genuine dimension
machinery proves from a bound on the carrier; the fiber-side vanishing above
`d` remains the classical hypothesis `hvanish` of
`native_fold_orbit_law_of_bounded_cohomology_vanishing`. -/
theorem subsingleton_codimensionCycles_of_coheight_le
    (X : Scheme) (d : Nat)
    (hbd : ∀ x : X, Order.coheight x ≤ (d : ℕ∞)) :
    ∀ p : Nat, d < p → Subsingleton (codimensionCycles X p) :=
  fun p hp => subsingleton_codimensionCycles_of_isEmpty p
    (isEmpty_codimensionPoint_of_coheight_le d hbd p hp)

/-! ## §4 Family level -/

/-- **FAMILY LADDER.** For a Hodge data family with a per-world bound, per-world
certificates at the live weights and per-world death above the bound assemble
the full `GSTHypothesis` for the family (the spine's exact spelling,
GSTHodgeProofSpine.lean:15-16). The per-world bound may vary with the carrier. -/
theorem GSTHypothesis_of_bounded_family
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (dbound : SmoothProjectiveComplexScheme → Nat)
    (hbelow : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      p ≤ dbound V →
      ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) p,
        C.IsKrylovCyclic)
    (habove : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      dbound V < p →
      Subsingleton (ClassicalHodgeFiber V (data V) p)) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  fun V =>
    native_fold_orbit_law_of_bounded V (data V) (dbound V)
      (hbelow V) (habove V)

/-- **FAMILY FINITARY SUFFICIENCY.** Under the per-world death-above gate, the
family hypothesis is EQUIVALENT to the per-world finite slices: each world
contributes only its `dbound V + 1` live certificate obligations. -/
theorem GSTHypothesis_iff_bounded_family
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (dbound : SmoothProjectiveComplexScheme → Nat)
    (habove : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      dbound V < p →
      Subsingleton (ClassicalHodgeFiber V (data V) p)) :
    GSTHodgeProofSpine.GSTHypothesis data ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        p ≤ dbound V →
        ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) p,
          C.IsKrylovCyclic := by
  constructor
  · intro hlaw V p _hp
    exact hlaw V p
  · intro hbelow
    exact GSTHypothesis_of_bounded_family data dbound hbelow habove

/-! ## §5 Consumption -/

/-- **THE PATTERN CLOSURE.** The ladder composed with the spine
(`GSTHodgeProofSpine.closeAt`, GSTHodgeProofSpine.lean:22-26): finitely many
cyclic certificates below the bound plus the death gate close BOTH conjecture
forms at the world, exactly the dimension-d pattern of the research corpus's
stress test (GSTHigherDimensionalStressTest.lean:186-203) restated inside the
active cone. -/
theorem hodge_pattern_closure_of_bounded
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (habove : ∀ p : Nat, d < p →
      Subsingleton (ClassicalHodgeFiber V H p)) :
    EveryHodgeClassIsRationalAlgebraic H ∧
      EveryHodgeClassIsFiniteRationalCombination H :=
  GSTHodgeProofSpine.closeAt
    (native_fold_orbit_law_of_bounded V H d hbelow habove)

#print axioms native_fold_orbit_law_of_bounded
#print axioms native_fold_orbit_law_iff_bounded
#print axioms classicalHodgeFiber_subsingleton_of_eq_bot
#print axioms classicalHodgeFiber_subsingleton_of_cohomology_subsingleton
#print axioms habove_of_cohomology_vanishing
#print axioms native_fold_orbit_law_of_bounded_cohomology_vanishing
#print axioms native_fold_orbit_law_of_bounded_or_empty_chart
#print axioms isEmpty_codimensionPoint_of_coheight_le
#print axioms subsingleton_codimensionCycles_of_isEmpty
#print axioms subsingleton_codimensionCycles_of_coheight_le
#print axioms GSTHypothesis_of_bounded_family
#print axioms GSTHypothesis_iff_bounded_family
#print axioms hodge_pattern_closure_of_bounded

end GSTDimensionLadder

end -- noncomputable section

/-
STATUS (WAVE 6 FILE, lane 6-c). Staged at campaign/wave6/lane-6c/. Zero sorry,
zero new axioms, no native_decide; expected axiom audit
[propext, Classical.choice, Quot.sound] only. Every classical input is an
explicit labeled hypothesis: the death-above gate (the ladder's `habove`), the
cohomological vanishing above the bound (`hvanish`, the classical dimension
vanishing for singular cohomology — NOT in the corpus), and the coheight bound
(`hbd`, the classical Krull-dimension bound for the carrier — the corpus proves
coheight = stalk dimension but no scheme-level bound).

Import cone: Mathlib + the green repo-root modules GSTHodgeProofSpine (the
ACTIVE implication lane of scripts/gst-proof/import-map.py),
GSTClassicalHodgeRealizedCorrespondenceKrylovFinale,
GSTClassicalHodgeFiberedCosmology, GSTGeometricRealizationStage2D/2F/2G,
GSTNativeCodimensionCyclePresentation, GSTHypothesisBBHSAssembler, and
GSTEmptyChartLaw (wave 4, green). No hard-banned twelve-point /
spanning-compiler / hypothesis-complete / universal-closure /
degenerate-family-refutation module occurs in the transitive closure; the
earlier stress-test ladder is NOT imported precisely because its cone reaches
GSTHypothesisSpanningCompilerFace.

CI REPAIR POINTS (for the commander's repair log):
(1) `ENat.coe_le_coe.mp hle` in `isEmpty_codimensionPoint_of_coheight_le` —
    if the coheight cast seam bites (coheight is ℕ∞-valued per the pin and the
    corpus cast usage), first try `by exact_mod_cast hle` for `p ≤ d`, then the
    fully cast-free hypothesis reshaping
    `hbd : ∀ x : X, ∀ p : Nat, d < p → Order.coheight x ≠ p`
    with proof body `⟨fun x => hbd x.1 p hp x.2⟩`.
(2) `rw [x.2] at hle` in the same theorem — if `x.2`'s coe spelling differs,
    replace the two steps by
    `have hle' : (p : ℕ∞) ≤ (d : ℕ∞) := by rw [← x.2]; exact hbd x.1`.
(3) `subsingleton_codimensionCycles_of_isEmpty` — the `Subtype.ext` / `ext y` /
    `show` chain mirrors the kernel-green pattern
    GSTClassicalHodgePointNormalForm.lean:86-107 verbatim; if `ext y` picks a
    different path, fall back to the named lemma
    `Function.locallyFinsuppWithin.ext` (pinned snapshot
    Topology_LocallyFinsupp.lean:146-147), and if the `show` pin mismatches,
    close with `rw [hZy, hWy]` instead of `exact hZy.trans hWy.symm`.
(4) `haveI := hempty; exact IsEmpty.false (⟨y, Z.2 hySupport⟩ : CodimensionPoint X p)`
    — the `haveI`-then-`IsEmpty.false` shape is the kernel-green empty-chart
    pattern (GSTEmptyChartLaw.lean:58-59) and the anonymous constructor is
    type-ascribed (the campaign's binder-pinning rule); fallback
    `exact isEmptyElim (⟨y, Z.2 hySupport⟩ : CodimensionPoint X p)`, or an
    instance-implicit binder `[hempty : IsEmpty (CodimensionPoint X p)]`
    (GSTClassicalHodgeCodimensionPointTower.lean:205) with `isEmptyElim`.
(5) `(Submodule.mem_bot (R := ℚ)).mp hmem` — corpus spelling
    (GSTNativeSingleFoldOrbitLawLanding.lean:180); fallback `simp at hmem ⊢`
    after the `rw [hbot] at hmem`.
(6) `by_cases hpd : p ≤ d` / `have hlt : d < p := by omega` — identical shape
    re-elaborates green (GSTHigherDimensionalStressTest.lean:161-163); `omega`
    needs no names.
-/
