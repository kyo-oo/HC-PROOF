/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib
import GSTAmbientSuccessorFoldSupply

/-!
# WAVE 14 — LANE 14-a: THE RANK-ONE CLOSURE AT EVERY CHART

The wave-12 collapse isolated gate C-2's entire content at a live chart to two
faces: the chart-level Hodge statement and the realized successor-fold
operator supply.  The wave-13 lane opened the supply face at rank one (the
fold is the zero operator and lies in every realized-letter span) and pinned
the rank ≥ 2 supply to exactly a non-scalar Hodge-compatible realized letter.

This lane closes the OTHER face at every ONE-DIMENSIONAL chart, by theorem:

* **THE RANK-ONE CLOSURE** (`chartHodgeStatement_of_finrank_one_seed`,
  `exists_cyclic_certificate_of_finrank_one_seed`,
  `liveCapacityChart_of_finrank_one_seed`).  From
  `Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1` and ONE native
  codimension-`p` cycle whose class is Hodge and nonzero, the green Mathlib
  rank-one idiom (`finrank_eq_one_iff_of_nonzero'`, the engine behind the
  corpus's rank-one geometric realization) forces every rational Hodge class
  of the chart to be a rational multiple of the seed class — so the
  chart-level Hodge statement holds, the monogenic certificate engine fires,
  AND the full cardinal-capacity configuration `LiveCapacityChart` of gate
  C-2 is DERIVED (the wave-12 collapse's reverse face: the wave-13 free
  rank-one supply and the singleton-basis compiler).  Everything at a
  rank-one chart with a nonzero seed closes.

* **HODGE COMPATIBILITY IS FREE AT AN EQ-TOP CHART**
  (`hodgeCompatible_of_rationalHodgeSubspace_eq_top`).  At a chart whose
  rational Hodge subspace is everything — e.g. every weight of the ambient
  projective worlds under the wave-9 pure-(p,p) bigrading `purePPBigrading`,
  by `rationalHodgeSubspace_purePP_eq_top` — EVERY realized closed correspondence is
  Hodge-compatible, including every graph letter of every endomorphism
  (`canonicalGraphLetter`, given the G0-D spine field).  This opens the
  wave-13-pinned non-scalar letter front's COMPATIBILITY FACE: the
  compatibility of the supply's letters at ambient charts is free, and the
  remaining content is exactly the fold-spanning (non-scalarity itself is
  NOT claimed here).

* **THE CANONICAL AMBIENT RANK-ONE ROWS** (§3).  At the canonical genuine
  family at the ambient projective world `projectiveWorld n`, given the
  wave-9 bigrading premise (`hbg`), the one-dimensionality of the honest
  degree-`2p` fiber (the named classical input `hrank`), and the nonvanishing
  of the class of a native codimension-`p` cycle (the named classical input
  `hne`), the chart closes on BOTH routes: the monogenic certificate AND the
  full `LiveCapacityChart` — the per-chart instance of the C-2 discharge
  shape, with every premise explicit and nothing assumed hidden.  The
  remaining classical debt of the ambient rows is thereby isolated to three
  clean named inputs per `(n, p)`: the pure-(p,p) bigrading identification
  (`hbg`), the Betti one-dimensionality (`hrank`), and the fundamental-class
  nonvanishing (`hne`).

Every theorem below is a composition of CI-green pieces only; ZERO
placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTHodgeSingleHypothesisConditional
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTStratificationGate
open GSTLiveChartCollapse
open GSTAmbientSuccessorFoldSupply
open GSTProjectiveHodgeBigrading
open GSTNativeCodimensionCyclePresentation

namespace GSTAmbientRankOneClosure

/-! ## §1 The rank-one closure engines (generic in the chart) -/

/-- The seed subtype is nonzero exactly when the class is nonzero (the
wave-13 `congrArg Subtype.val` transport idiom). -/
theorem seed_ne_zero_of_class_ne_zero
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    {Z : codimensionCycles V.X p}
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : H.cycleClass p Z ≠ 0) :
    (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p) ≠ 0 := by
  intro h0
  apply hne
  have hv := congrArg Subtype.val h0
  simpa using hv

/-- **CHART-HODGE FROM RANK ONE AND A NONZERO SEED.**  At a one-dimensional
fiber, the nonzero seed class spans every rational Hodge class rationally, so
every rational Hodge class is the class of a rational multiple of the seed
cycle. -/
theorem chartHodgeStatement_of_finrank_one_seed
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : H.cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1) :
    ChartHodgeStatement V H p := by
  have hseed := seed_ne_zero_of_class_ne_zero hZ hne
  intro x hx
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' ⟨H.cycleClass p Z, hZ⟩ hseed).mp hrank ⟨x, hx⟩
  refine LinearMap.mem_range.mpr ⟨c • Z, ?_⟩
  rw [map_smul]
  have hv := congrArg Subtype.val hc
  simpa using hv

/-- **THE MONOGENIC CERTIFICATE FROM RANK ONE AND A NONZERO SEED.**  The
one-dimensional fiber is generated by the seed class, so the monogenic
engine of the universal closure fires and the chart's Krylov-cyclic
certificate exists. -/
theorem exists_cyclic_certificate_of_finrank_one_seed
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : H.cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  have hseed := seed_ne_zero_of_class_ne_zero hZ hne
  refine exists_cyclic_certificate_of_monogenic_chart Z hZ ?_
  intro x hx
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' ⟨H.cycleClass p Z, hZ⟩ hseed).mp hrank ⟨x, hx⟩
  exact ⟨c, by
    have hv := congrArg Subtype.val hc
    simpa using hv.symm⟩

/-- **THE FULL LIVE CAPACITY CONFIGURATION FROM RANK ONE AND A NONZERO
SEED.**  At a one-dimensional fiber the singleton-basis compiler turns the
seed into a finite basis, the wave-13 free rank-one supply holds, and the
rank-one chart-Hodge engine closes the Hodge face — so the entire
cardinal-capacity configuration `LiveCapacityChart` of gate C-2 is derived
through the wave-12 collapse. -/
theorem liveCapacityChart_of_finrank_one_seed
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : H.cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1) :
    LiveCapacityChart V H p := by
  have hseed := seed_ne_zero_of_class_ne_zero hZ hne
  have hgen : ∀ x : ClassicalHodgeFiber V H p,
      ∃ r : ℚ, x = r • ⟨H.cycleClass p Z, hZ⟩ := by
    intro x
    obtain ⟨c, hc⟩ :=
      (finrank_eq_one_iff_of_nonzero' ⟨H.cycleClass p Z, hZ⟩ hseed).mp hrank x
    exact ⟨c, hc.symm⟩
  refine (liveCapacityChart_iff V H p).mpr
    ⟨0, singletonBasis ⟨H.cycleClass p Z, hZ⟩ hseed hgen,
      successorFold_rank_one_mem_span _,
      chartHodgeStatement_of_finrank_one_seed Z hZ hne hrank⟩

/-! ## §2 Hodge compatibility is free at an eq-top chart -/

/-- **HODGE COMPATIBILITY IS FREE AT AN EQ-TOP CHART.**  A realized closed
correspondence is Hodge-compatible exactly when its cohomology operator
carries fiber elements into the rational Hodge subspace; when that subspace
is everything, every operator does. -/
theorem hodgeCompatible_of_rationalHodgeSubspace_eq_top
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (htop : rationalHodgeSubspace (H.hodgeBigrading p) = ⊤)
    (R : RealizedFiniteClosedCorrespondence V H p) :
    R.HodgeCompatible := by
  intro alpha
  rw [htop]
  trivial

/-! ## §3 The canonical ambient rank-one rows -/

section CanonicalAmbient

variable (n p : Nat) (inp : ClassicalG0Inputs)

/-- The rational Hodge subspace of the canonical datum at the ambient
projective world is everything, given the wave-9 pure-(p,p) bigrading
premise — stated against the CARRIER-GENERIC `purePPBigrading` so the
premise lives over the input's own analytification (the family-vs-input
spelling is definitional). -/
theorem canonical_ambient_rationalHodgeSubspace_eq_top
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p) :
    rationalHodgeSubspace
        ((canonicalGenuineFamilyOf inp (projectiveWorld n)).hodgeBigrading p) = ⊤ := by
  show rationalHodgeSubspace (inp.hodgeBigrading (projectiveWorld n) p) = ⊤
  rw [hbg]
  exact rationalHodgeSubspace_purePP_eq_top _ p

variable {n p inp}

/-- The class of any native codimension-`p` cycle of the ambient world is
Hodge in the canonical datum, given the bigrading premise — the seed face of
the ambient rows is free. -/
theorem canonical_ambient_cycleClass_is_hodge
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (Z : codimensionCycles (projectiveWorld n).X p) :
    (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p Z ∈
      rationalHodgeSubspace
        ((canonicalGenuineFamilyOf inp (projectiveWorld n)).hodgeBigrading p) := by
  rw [canonical_ambient_rationalHodgeSubspace_eq_top n p inp hbg]
  trivial

/-- **THE CANONICAL AMBIENT CHART-HODGE ROW.**  At the ambient projective
world, given the pure-(p,p) bigrading premise, the one-dimensionality of the
honest degree-`2p` fiber (the named classical input) and the nonvanishing of
the class of a native codimension-`p` cycle (the named classical input), the
chart-level Hodge statement holds for the canonical genuine family. -/
theorem canonical_ambient_chartHodge_of_rank_one
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (Z : codimensionCycles (projectiveWorld n).X p)
    (hne : (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) = 1) :
    ChartHodgeStatement (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  chartHodgeStatement_of_finrank_one_seed Z
    (canonical_ambient_cycleClass_is_hodge hbg Z) hne hrank

/-- **THE CANONICAL AMBIENT MONOGENIC CERTIFICATE ROW.**  Under the same
three named inputs, the chart's Krylov-cyclic certificate exists for the
canonical genuine family — the monogenic route of the C-2 discharge shape. -/
theorem canonical_ambient_cyclic_of_rank_one
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (Z : codimensionCycles (projectiveWorld n).X p)
    (hne : (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) = 1) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p, C.IsKrylovCyclic :=
  exists_cyclic_certificate_of_finrank_one_seed Z
    (canonical_ambient_cycleClass_is_hodge hbg Z) hne hrank

/-- **THE CANONICAL AMBIENT LIVE-CAPACITY ROW.**  Under the same three
named inputs, the full cardinal-capacity configuration `LiveCapacityChart`
of gate C-2 holds at the chart — the capacity route of the C-2 discharge
shape, fully derived, never assumed. -/
theorem canonical_ambient_liveCapacityChart_of_rank_one
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (Z : codimensionCycles (projectiveWorld n).X p)
    (hne : (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) = 1) :
    LiveCapacityChart (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  liveCapacityChart_of_finrank_one_seed Z
    (canonical_ambient_cycleClass_is_hodge hbg Z) hne hrank

/-- **THE CANONICAL AMBIENT GRAPH-LETTER ROW** (the non-scalar letter
front's compatibility face opened).  Given the bigrading premise, EVERY
graph letter of EVERY endomorphism of the ambient world is Hodge-compatible
at the chart — the first green non-diagonal letter family of the corpus.
The wave-13 diagonal classification pins the rank ≥ 2 supply to a
non-scalar Hodge-compatible letter; at ambient charts the compatibility
face of that demand is now free, and the remaining content is exactly the
fold-spanning.  Non-scalarity of any particular letter is NOT claimed
here. -/
theorem canonical_ambient_graphLetter_hodgeCompatible
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (f : ComplexSchemeEndomorphism (projectiveWorld n)) :
    (canonicalGraphLetter inp (projectiveWorld n) f p).HodgeCompatible :=
  hodgeCompatible_of_rationalHodgeSubspace_eq_top
    (canonical_ambient_rationalHodgeSubspace_eq_top n p inp hbg) _

end CanonicalAmbient

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check seed_ne_zero_of_class_ne_zero
#check chartHodgeStatement_of_finrank_one_seed
#check exists_cyclic_certificate_of_finrank_one_seed
#check liveCapacityChart_of_finrank_one_seed
#check hodgeCompatible_of_rationalHodgeSubspace_eq_top
#check canonical_ambient_rationalHodgeSubspace_eq_top
#check canonical_ambient_cycleClass_is_hodge
#check canonical_ambient_chartHodge_of_rank_one
#check canonical_ambient_cyclic_of_rank_one
#check canonical_ambient_liveCapacityChart_of_rank_one
#check canonical_ambient_graphLetter_hodgeCompatible
#print axioms seed_ne_zero_of_class_ne_zero
#print axioms chartHodgeStatement_of_finrank_one_seed
#print axioms exists_cyclic_certificate_of_finrank_one_seed
#print axioms liveCapacityChart_of_finrank_one_seed
#print axioms hodgeCompatible_of_rationalHodgeSubspace_eq_top
#print axioms canonical_ambient_rationalHodgeSubspace_eq_top
#print axioms canonical_ambient_cycleClass_is_hodge
#print axioms canonical_ambient_chartHodge_of_rank_one
#print axioms canonical_ambient_cyclic_of_rank_one
#print axioms canonical_ambient_liveCapacityChart_of_rank_one
#print axioms canonical_ambient_graphLetter_hodgeCompatible

end GSTAmbientRankOneClosure

end -- noncomputable section

/-!
MODULE STATUS (Wave 14, lane 14-a — the rank-one closure).  New content:
`seed_ne_zero_of_class_ne_zero` (the seed transport), the THREE rank-one
closure engines (`chartHodgeStatement_of_finrank_one_seed`,
`exists_cyclic_certificate_of_finrank_one_seed`,
`liveCapacityChart_of_finrank_one_seed`: finrank-one + nonzero Hodge seed ⇒
chart-Hodge, the monogenic certificate, AND the full derived
`LiveCapacityChart`), `hodgeCompatible_of_rationalHodgeSubspace_eq_top`
(compatibility free at an eq-top chart), and the canonical ambient rows
(`canonical_ambient_rationalHodgeSubspace_eq_top`,
`canonical_ambient_cycleClass_is_hodge`,
`canonical_ambient_chartHodge_of_rank_one`,
`canonical_ambient_cyclic_of_rank_one`,
`canonical_ambient_liveCapacityChart_of_rank_one`,
`canonical_ambient_graphLetter_hodgeCompatible` — the first green
non-diagonal letter family at ambient charts, the non-scalar front's
compatibility face opened).
ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms;
expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.

REGISTRATION NOTE for the push protocol (WAVE2 §P): registered as a NEW ROOT
of `GSTHodgeProofSpineLib` (appended `"GSTAmbientRankOneClosure"` after
`"GSTAmbientSuccessorFoldSupply"` in the roots list in lakefile.toml) with
the module inventory regenerated in the SAME commit.  The import cone is
exactly the wave-13 cone (`GSTAmbientSuccessorFoldSupply`) plus `Mathlib`;
no new corpus module enters the cone, and no checked lane's closure changes.
-/
