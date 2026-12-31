import Mathlib
import GSTCanonicalOrbitLaws
import GSTTwelvePointLawLanding
import GSTRealizationWeld
import GSTQuadricHodgeData
import GSTQuadricFinalAssembly
import GSTQuadricPointsGateDischarge
import GSTQuadricPathJoined

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE PACKAGING LANE, PART 2 — THE ORBIT LAWS AT THE TWELVE-POINT AND QUADRIC
# WORLDS (the siblings of `GSTCanonicalOrbitLaws`)

**Strike W1-H** of the GST Hodge campaign (the wave-22 frontier, item 4:
"the remaining packaging: the twelvePoint/quadricWorld orbit laws
(`GSTCanonicalOrbitLaws`'s siblings)").  The landed part 1
(`GSTCanonicalOrbitLaws.lean`) built the identification seam —
`canonical_orbitLaw_of_identification`, the Along-casts, the twelve-point rows
in GATE form (the law a hypothesis, the `GSTTwelvePoint*` chain banned on that
lane), and the finite-line rows riding the wave-13 fence apex.  THIS module
executes the two fronts part 1 left as gates:

* **THE TWELVE-POINT SEAM, EXECUTED (§0).**  This module imports the
  twelve-point law landing directly — `GSTTwelvePointLawLanding`, the cone
  part 1 designated as "a commander-level registration decision" — and fires
  the designated one-line instantiation:
  `canonical_twelvePoint_orbitLaw inp twelvePointHodgeData twelvePoint_law …`.
  The hlaw gate of part 1 is DISCHARGED by the kernel-certified
  `twelvePoint_law` (`GSTTwelvePointLawLanding.lean:396-405`); the surviving
  premises are exactly the G0 field identifications `hA`/`hbig`/`hcl`, which
  are the canonical family's own input ledger, not new geometry.

* **THE QUADRIC WORLD LAW (§1–§3).**  The corpus had NO
  `NativeGSTSingleFoldOrbitLaw` instance at the quadric world — the quadric
  front closed BOTH CONJECTURE FORMS at `quadricWorld m`
  (`quadric_world_hodge_closure`, `GSTQuadricHodgeData.lean:1095-1129`)
  without ever exporting the law itself.  The law was sitting inside the
  strike-124 weld (`GSTRealizationWeld.quadric_world_pattern_closure`,
  `GSTRealizationWeld.lean:360-397`): its proof body constructs the FULL
  per-weight Krylov certificate supply `hcerts` (middle weight through
  `quadric_middle_swap_certificate`, every rank-one live weight through
  `emptyWordCertificate` + `emptyWordCertificate_cyclic`) and then spends it
  on the dimension-ladder pattern closure.  §1 exports that supply as a
  theorem in its own right — `orbitLaw_of_quadric_pattern`: the weld's
  plug-in gates (rank-one atlases with algebraic seeds, the middle swap-letter
  weld, dead fibers above `2m`) imply THE ORBIT LAW, by the weld's own
  certificate construction consumed through
  `native_gst_single_fold_orbit_law_of_dimension_ladder`
  (`GSTHigherDimensionalStressTest.lean:151-165`).  §2 lands it at the
  genuine quadric datum: `quadric_orbitLaw_at_world` takes exactly the named
  gates of `quadric_world_hodge_closure` (A, κ with nonvanishing, the
  monogenic H⁰, the ruling pair α β, the truncation family Z, the ruling
  seeds, the realized swap word triple) and derives the law — the proof is
  the closure proof's own gate-discharge block (the rank-one atlases, the
  middle package, the dead fibers), ported verbatim from the CI-green source
  (`GSTQuadricHodgeData.lean:1130-1294`) and fired at the law instead of the
  pattern closure.  The word-triple gates are then CONSTRUCTED away
  (`quadric_orbitLaw_at_world_of_wordTriple`,
  `quadric_orbitLaw_of_unconditionalWorld`) through the final assembly's own
  word construction (`quadricRulingSwapWord` + `_hodge` + `_hconj`,
  `GSTQuadricFinalAssembly.lean:327/387/452`).  §3 rides the law through
  part 1's identification seam at the quadric world.

## The mathematics (all packaging, zero new geometry)

Every statement is a transport, an extraction, or a verbatim port of
kernel-certified corpus content:

* §0: one application of part 1's generic seam at the discharged gate —
  the designated instantiation seam of `GSTCanonicalOrbitLaws.lean`'s header,
  executed;
* §1: the strike-124 weld proof body, its `hcerts` have promoted to a
  theorem conclusion, closed by the wave-43 ladder engine;
* §2: the strike-128 closure proof's gate-discharge block, ported line for
  line, its target swapped from the Clay pair to the law;
* §3: one application of part 1's generic seam per row, riding §2.

## HONESTY LEDGER

Identification, extraction and port only: NO new geometry, NO new cohomology,
NO new capacity content.  The quadric rows carry EXACTLY the named gates the
quadric front already froze (`quadric_world_hodge_closure`'s own hypothesis
list, `GSTQuadricHodgeData.lean:1095-1125`); everything between those gates
and the orbit law is proved.  ZERO placeholder tokens, ZERO kernel-bridging
tactics, ZERO new axioms, ZERO decision-procedure bridges. -/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeExactClayStatement
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTHigherDimensionalStressTest
open GSTQuadricPrimitiveRulingGeometry
open GSTRealizationWeld
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricClassScaffold
open GSTQuadricRulingLattice GSTQuadricTruncationTower
open GSTQuadricAnalytification GSTQuadricRulingWord
open GSTQuadricPathJoined
open GSTQuadricHodgeData
open GSTQuadricFinalAssembly
open GSTQuadricPointsGateDischarge

namespace GSTCanonicalOrbitLawsSiblings

/-! ## §0 The twelve-point seam, executed (the designated instantiation of
part 1, its law gate discharged by `twelvePoint_law`) -/

/-- **THE CANONICAL TWELVE-POINT ORBIT LAW, THE LAW GATE DISCHARGED.**  At the
concrete twelve-point world: if the canonical input record's three fields at
`twelvePointWorld` are the fields of the genuine twelve-point datum
(`twelvePointHodgeData`, `GSTTwelvePointHodgeData.lean:390-402`), then the
canonical genuine family's datum at the twelve-point world carries the
single-fold orbit law.  The law gate of part 1
(`GSTCanonicalOrbitLaws.canonical_twelvePoint_orbitLaw`) is DISCHARGED here by
the kernel-certified `twelvePoint_law`
(`GSTTwelvePointLawLanding.lean:396-405`: weight 0 through the 26-letter
fold-word certificate, cyclic by the twelve-cell spanning; dead weights
through the empty word) — this is the designated one-line instantiation seam
of part 1's module header, executed.  The surviving premises are exactly the
G0 field identifications, the canonical family's own input ledger. -/
theorem canonical_twelvePoint_orbitLaw_of_honestData (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld =
      twelvePointHodgeData.analytification)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong twelvePointHodgeData hA p)
    (hcl : ∀ p : ℕ, inp.cycleClass twelvePointWorld p =
      cycleClassAlong twelvePointHodgeData hA p) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  canonical_orbitLaw_of_identification inp twelvePointHodgeData twelvePoint_law
    hA hbig hcl

/-- **THE CANONICAL TWELVE-POINT ORBIT LAW, ANCHORED AT THE GENUINE
ANALYTIFICATION.**  The same row with the analytification premise anchored at
`twelvePointAnalytification` (`GSTTwelvePointAnalytification.lean:448-453`):
the anchor premise closes through the datum's own `rfl` receipt
`twelvePointHodgeData_analytification_eq`
(`GSTTwelvePointHodgeData.lean:421-422`), and the row is part 1's
`canonical_twelvePoint_orbitLaw_at_honestAnalytification` with its law gate
discharged. -/
theorem canonical_twelvePoint_orbitLaw_of_honestAnalytification
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong twelvePointHodgeData
        (hA.trans twelvePointHodgeData_analytification_eq.symm) p)
    (hcl : ∀ p : ℕ, inp.cycleClass twelvePointWorld p =
      cycleClassAlong twelvePointHodgeData
        (hA.trans twelvePointHodgeData_analytification_eq.symm) p) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  canonical_twelvePoint_orbitLaw_of_honestData inp
    (hA.trans twelvePointHodgeData_analytification_eq.symm) hbig hcl

/-- **BOTH CONJECTURE FORMS AT THE CANONICAL TWELVE-POINT DATUM.**  The
repository's conditional chain fired at the canonical family's twelve-point
datum: every rational Hodge class is the class of a genuine rational
algebraic cycle, and a finite rational combination of genuine point-cycle
classes (`exactHodge_of_one_GST_fold_orbit` /
`finiteRationalCombination_of_one_GST_fold_orbit`,
`GSTHodgeSingleHypothesisOrbitCore.lean:40-53`). -/
theorem canonical_twelvePoint_everyHodge_of_identification
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld =
      twelvePointHodgeData.analytification)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong twelvePointHodgeData hA p)
    (hcl : ∀ p : ℕ, inp.cycleClass twelvePointWorld p =
      cycleClassAlong twelvePointHodgeData hA p) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp twelvePointWorld) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (canonicalGenuineFamilyOf inp twelvePointWorld) := by
  have hlaw := canonical_twelvePoint_orbitLaw_of_honestData inp hA hbig hcl
  exact ⟨exactHodge_of_one_GST_fold_orbit hlaw,
    finiteRationalCombination_of_one_GST_fold_orbit hlaw⟩

/-! ## §1 THE WELD→LAW EXTRACTION ENGINE (the strike-124 certificate supply,
exported as the orbit law) -/

/-- **THE ORBIT LAW OF THE QUADRIC PATTERN.**  At ANY smooth projective
complex world, ANY Hodge data on it, ANY `m`: the strike-124 weld's plug-in
gates — a rank-one coordinate atlas with an algebraic seed reading `1` at
every live weight `p ≤ 2m` other than the middle; the middle swap-letter weld
at weight `m` (a ruling atlas, a realized word conjugating to the ruling
swap, an algebraic ruling seed reading `[A]`); dead fibers above `2m` — imply
the FULL single-fold orbit law.  The proof is the weld's own certificate
construction (`quadric_world_pattern_closure`'s `hcerts` have,
`GSTRealizationWeld.lean:385-396`): the middle weight through
`quadric_middle_swap_certificate` (the letter-conjugation transport law over
`span_rulingSwapOrbit_eq_top`), every other live weight through the
empty-word certificate over the rank-one atlas — closed here by the
wave-43 ladder engine
(`native_gst_single_fold_orbit_law_of_dimension_ladder`,
`GSTHigherDimensionalStressTest.lean:151-165`) instead of the pattern
closure.  The law was always one `have` short of export; this theorem is
that export. -/
theorem orbitLaw_of_quadric_pattern
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (m : ℕ)
    (hrank1 : ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      ∃ (e : ClassicalHodgeFiber V H p ≃ₗ[ℚ] ℚ)
        (Z : codimensionCycles V.X p)
        (hZ : H.cycleClass p Z ∈
          rationalHodgeSubspace (H.hodgeBigrading p)),
        e ⟨H.cycleClass p Z, hZ⟩ = (1 : ℚ))
    (hmiddle : ∃ (e : ClassicalHodgeFiber V H m ≃ₗ[ℚ] RulingCycle)
        (W : RealizedCorrespondenceWord V H m)
        (W_hodge : ∀ α : ClassicalHodgeFiber V H m,
          (realizedWordPair W).cohomologyOperator α.1 ∈
            rationalHodgeSubspace (H.hodgeBigrading m))
        (Z : codimensionCycles V.X m)
        (hZ : H.cycleClass m Z ∈
          rationalHodgeSubspace (H.hodgeBigrading m)),
        (∀ α : ClassicalHodgeFiber V H m,
          e ⟨(realizedWordPair W).cohomologyOperator α.1, W_hodge α⟩
            = rulingSwapLetter (e α)) ∧
          e ⟨H.cycleClass m Z, hZ⟩ = rulingA)
    (hdead : ∀ p : ℕ, 2 * m < p →
      Subsingleton (ClassicalHodgeFiber V H p)) :
    NativeGSTSingleFoldOrbitLaw V H := by
  have hcerts : ∀ p : ℕ, p ≤ 2 * m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
        C.IsKrylovCyclic := by
    intro p hp
    by_cases hpm : p = m
    · rw [hpm]
      rcases hmiddle with ⟨e, W, W_hodge, Z, hZ, hconj, hseed⟩
      exact quadric_middle_swap_certificate V H m e W W_hodge Z hZ
        hconj hseed
    · rcases hrank1 p hp hpm with ⟨e, Z, hZ, he⟩
      exact ⟨emptyWordCertificate V H p Z hZ,
        emptyWordCertificate_cyclic V H p Z hZ e he⟩
  exact native_gst_single_fold_orbit_law_of_dimension_ladder V H (2 * m)
    hcerts hdead

/-! ## §2 The quadric world law (the genuine datum, the front's own named
gates) -/

/-- **THE QUADRIC ORBIT LAW AT THE GENUINE WORLD.**  At the genuine quadric
world (`quadricWorld m`, the smooth split quadric of dimension `2m`,
`GSTQuadricWorld.lean:121`), at the assembled Hodge datum
(`quadricHodgeData`, `GSTQuadricHodgeData.lean:865-887`): the front's own
named gates — the analytification `A`, the hyperplane-class family `κ` with
its live-weight nonvanishing, the monogenic `H⁰` (the connectedness content),
the two ruling classes `α β` with independence, the truncation family `Z`
with nonvanishing, the ruling seeds `Z_A Z_B` with independence and the
seed-swap, and the ruling-swap realized word triple `W`/`W_hodge`/`hconj` —
imply the single-fold orbit law.  The gates are EXACTLY the hypothesis list
of the front's executed closure (`quadric_world_hodge_closure`,
`GSTQuadricHodgeData.lean:1095-1125`): everything between the gates and the
law is proved — the rank-one atlases with algebraic seeds at every live
non-middle weight, the middle atlas package, and the dead fibers above `2m`
(`quadricHodgeData_deadFiber`, `GSTQuadricHodgeData.lean:1056-1076`), all
discharged verbatim from the closure proof's own CI-green block
(`GSTQuadricHodgeData.lean:1130-1294`) and fired at §1's extraction engine. -/
theorem quadric_orbitLaw_at_world (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0)
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (W_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      (realizedWordPair W).cohomologyOperator γ.1 ∈
        rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
    (hconj : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
        (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
        ⟨(realizedWordPair W).cohomologyOperator γ.1, W_hodge γ⟩
        = rulingSwapLetter
          (quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
            (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ)) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) := by
  -- the middle membership receipt: the class of Z_A is α, in the fiber
  have hclassA : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        Z_A = α := by
    rw [quadricHodgeData_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap]
    exact quadricMiddleCycleClassC_seedA m A α β Z_A Z_B hZAB hswap
  have hZAmem : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        Z_A ∈ rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) :=
    Eq.mpr (congrArg (fun S => (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        Z_A ∈ S) (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap))
      (Eq.mpr (congrArg (fun x => x ∈ Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))) hclassA)
        (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩))
  -- RANK ONE at every live weight p ≤ 2m, p ≠ m
  have hrank1 : ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      ∃ (e : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p ≃ₗ[ℚ] ℚ)
        (Z₀ : codimensionCycles (quadricWorld m).X p)
        (hZ₀ : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p Z₀ ∈
          rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p)),
        e ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p Z₀,
            hZ₀⟩ = (1 : ℚ) := by
    intro p hple hpm
    by_cases hp0 : p = 0
    · subst hp0
      -- the weight-zero case: the monogenic H⁰ (the connectedness gate)
      have hspan₀ : rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0)
          = Submodule.span ℚ
              ({κ 0} : Set (RationalSingularCohomology A (2 * 0))) := by
        rw [show rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0)
            = ⊤ from
          quadricHodgeData_zeroFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
        apply le_antisymm
        · intro x _
          show x ∈ Submodule.span ℚ
              ({κ 0} : Set (RationalSingularCohomology
                (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification (2 * 0)))
          obtain ⟨r, hr⟩ := hmono₀ x
          exact Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩
        · exact le_top
      have h0le : (0 : ℕ) ≤ 2 * m := by omega
      have h0ne : (0 : ℕ) ≠ m := by omega
      have hclass₀ : ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0).toFun
          (Z 0) = κ 0 := by
        rw [quadricHodgeData_cycleClass_live m A κ α β Z Z_A Z_B hZne hZAB hswap 0
          h0le h0ne]
        exact quadricWeightCycleClass_seed m A κ Z hZne 0 h0le h0ne
      have hκmem₀ : κ 0 ∈ rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0) := by
        rw [hspan₀]
        exact Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ (κ 0)⟩
      have hmem₀ : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0
          (Z 0) ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0) :=
        (congrArg (fun x => x ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0))
          hclass₀).mpr hκmem₀
      have hpair₀ : (⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0
            (Z 0), hmem₀⟩ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) 0)
          = ⟨κ 0, hκmem₀⟩ := Subtype.ext hclass₀
      have hread₀ : quadricRankOneAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ 0)
            (hκne 0 h0le h0ne) hspan₀
            ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0 (Z 0),
              hmem₀⟩ = (1 : ℚ) := by
        rw [hpair₀]
        exact quadricRankOneAtlas_seed
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ 0)
          (hκne 0 h0le h0ne) hspan₀
      exact ⟨quadricRankOneAtlas
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ 0)
          (hκne 0 h0le h0ne) hspan₀,
        Z 0, hmem₀, hread₀⟩
    · have hp0pos : 0 < p := by omega
      -- the live case: the span of the hyperplane class
      have hspanp : rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p)
          = Submodule.span ℚ
              ({κ p} : Set (RationalSingularCohomology A (2 * p))) :=
        quadricHodgeData_liveFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p
          hp0pos hple hpm
      have hclassp : ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p).toFun
          (Z p) = κ p := by
        rw [quadricHodgeData_cycleClass_live m A κ α β Z Z_A Z_B hZne hZAB hswap p
          hple hpm]
        exact quadricWeightCycleClass_seed m A κ Z hZne p hple hpm
      have hκmemp : κ p ∈ rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) := by
        rw [hspanp]
        exact Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ (κ p)⟩
      have hmemp : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p
          (Z p) ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) :=
        (congrArg (fun x => x ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p))
          hclassp).mpr hκmemp
      have hpairp : (⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p
            (Z p), hmemp⟩ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p)
          = ⟨κ p, hκmemp⟩ := Subtype.ext hclassp
      have hreadp : quadricRankOneAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ p)
            (hκne p hple hpm) hspanp
            ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p (Z p),
              hmemp⟩ = (1 : ℚ) := by
        rw [hpairp]
        exact quadricRankOneAtlas_seed
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ p)
          (hκne p hple hpm) hspanp
      exact ⟨quadricRankOneAtlas
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ p)
          (hκne p hple hpm) hspanp,
        Z p, hmemp, hreadp⟩
  -- THE MIDDLE: the ruling atlas + the swap word + the seeds
  have hmiddle : ∃ (e : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m ≃ₗ[ℚ] RulingCycle)
      (W₀ : RealizedCorrespondenceWord (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
      (W₀_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
        (realizedWordPair W₀).cohomologyOperator γ.1 ∈
          rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
      (Z₀ : codimensionCycles (quadricWorld m).X m)
      (hZ₀ : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z₀ ∈
        rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m)),
      (∀ γ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
        e ⟨(realizedWordPair W₀).cohomologyOperator γ.1, W₀_hodge γ⟩
          = rulingSwapLetter (e γ))
        ∧ e ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z₀,
              hZ₀⟩ = rulingA :=
    ⟨quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
        (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap),
      W, W_hodge, Z_A, hZAmem, hconj,
        (congrArg
          (fun x : ClassicalHodgeFiber (quadricWorld m)
            (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m =>
            quadricMiddleAtlas (V := quadricWorld m)
              (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
              (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) x)
          (Subtype.ext hclassA)).trans
        (quadricMiddleAtlas_seedA
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
          (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap))⟩
  -- THE EXTRACTION: §1's engine, the dead weights the datum's own receipt
  exact orbitLaw_of_quadric_pattern (quadricWorld m)
    (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m hrank1 hmiddle
    (quadricHodgeData_deadFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)

/-- **THE QUADRIC ORBIT LAW — THE WORD TRIPLE CONSTRUCTED.**  The same law
with the three word gates `W`/`W_hodge`/`hconj` DISCHARGED by the final
assembly's own construction (`quadricRulingSwapWord` and its Hodge-stability
and conjugation receipts, `GSTQuadricFinalAssembly.lean:327/387/452` — the
Route C word front through strike 140's point swap): beyond the quadric
front's named data gates (the classification gate G0, the path-joinedness
gate G2, the live-homology gate G3, the middle pair with independence, the
ruling-lattice gate G5, the truncation family with nonvanishing) NO word-side
hypothesis survives.  The κ-family and the monogenic `H⁰` are the final
assembly's own reductions (`quadricKappa`, `quadricKappa_ne_zero`,
`mono₀_of_gates`), exactly as in the front's gate-reduced closure
(`quadric_world_hodge_closure_of_gates`, `GSTQuadricFinalAssembly.lean:201-314`). -/
theorem quadric_orbitLaw_at_world_of_wordTriple (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (G2 : QuadricSpacePathJoined m)
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) :=
  quadric_orbitLaw_at_world m
    (quadricAnalytificationOfGate m G0)
    (quadricKappa m G0 G3)
    (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
    (mono₀_of_gates m (quadricAnalytificationOfGate m G0)
      (quadricKappa m G0 G3)
      (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne) G2)
    α β hαβ Z hZne
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))
    (quadricRulingSwapWord m G0 G3 α β hαβ G5 Z hZne)
    (quadricRulingSwapWord_hodge m G0 G3 α β hαβ G5 Z hZne)
    (quadricRulingSwapWord_hconj m G0 G3 α β hαβ G5 Z hZne)

/-- **THE QUADRIC ORBIT LAW AT THE UNCONDITIONAL ANALYTIFICATION.**  The law
at the CONSTRUCTED points gate (`quadricPointsGate`,
`GSTQuadricPointsGateDischarge.lean:1227-1231`): the assembled datum on the
unconditional analytification `quadricAnalytificationUnconditional`
(`GSTQuadricPointsGateDischarge.lean:1237-1239`) carries the single-fold orbit
law from the front's data gates alone — the path-joinedness gate G2 is
DISCHARGED by the corpus's own construction `quadricSpacePathJoined`
(`GSTQuadricPathJoined.lean:851-855`, definitional at the cone-quotient
carrier), and the gate-form and unconditional spellings melt together at the
one delta of the unconditional definition. -/
theorem quadric_orbitLaw_of_unconditionalWorld (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationUnconditional m)
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) :=
  quadric_orbitLaw_at_world_of_wordTriple m (quadricPointsGate m)
    (quadricSpacePathJoined m) G3 α β hαβ G5 Z hZne

/-! ## §3 The canonical quadric identification rows (part 1's seam, riding
the quadric world law) -/

/-- **THE CANONICAL QUADRIC ORBIT LAW.**  At the concrete quadric world: if
the canonical input record's three fields at `quadricWorld m` are the
assembled datum's three fields (the analytification by `hA`, the bigrading and
the cycle-class map by the Along-transported field equations), then the
canonical genuine family's datum at the quadric world carries the single-fold
orbit law.  The engine is §2's world law; the seam is part 1's
`canonical_orbitLaw_of_identification`
(`GSTCanonicalOrbitLaws.lean:196-218`). -/
theorem canonical_quadric_orbitLaw_of_identification (m : ℕ) [NeZero m]
    (inp : ClassicalG0Inputs)
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0)
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (W_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      (realizedWordPair W).cohomologyOperator γ.1 ∈
        rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
    (hconj : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
        (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
        ⟨(realizedWordPair W).cohomologyOperator γ.1, W_hodge γ⟩
        = rulingSwapLetter
          (quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
            (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ))
    (hA : inp.analytification (quadricWorld m) =
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading (quadricWorld m) p =
      hodgeBigradingAlong
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) hA p)
    (hcl : ∀ p : ℕ, inp.cycleClass (quadricWorld m) p =
      cycleClassAlong
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) hA p) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (canonicalGenuineFamilyOf inp (quadricWorld m)) :=
  canonical_orbitLaw_of_identification inp
    (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (quadric_orbitLaw_at_world m A κ hκne hmono₀ α β hαβ Z hZne Z_A Z_B hZAB
      hswap W W_hodge hconj)
    hA hbig hcl

/-- **THE CANONICAL QUADRIC ORBIT LAW AT THE UNCONDITIONAL ANALYTIFICATION,
WORD TRIPLE CONSTRUCTED.**  The packaging row at the constructed points gate:
the canonical genuine family's quadric datum carries the single-fold orbit law
once its three fields are identified with the assembled datum's fields on the
unconditional analytification — the word side is the final assembly's own
construction (§2), the path-joinedness gate is discharged by
`quadricSpacePathJoined`, and the identification anchor closes through the
datum's own `rfl` receipt `quadricHodgeData_analytification`
(`GSTQuadricHodgeData.lean:890-900`). -/
theorem canonical_quadric_orbitLaw_at_unconditionalAnalytification
    (m : ℕ) [NeZero m]
    (inp : ClassicalG0Inputs)
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hA : inp.analytification (quadricWorld m) =
      quadricAnalytificationUnconditional m)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading (quadricWorld m) p =
      hodgeBigradingAlong
        (quadricHodgeData m (quadricAnalytificationUnconditional m)
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
        (hA.trans (quadricHodgeData_analytification m
          (quadricAnalytificationUnconditional m)
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).symm) p)
    (hcl : ∀ p : ℕ, inp.cycleClass (quadricWorld m) p =
      cycleClassAlong
        (quadricHodgeData m (quadricAnalytificationUnconditional m)
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
        (hA.trans (quadricHodgeData_analytification m
          (quadricAnalytificationUnconditional m)
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).symm) p) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (canonicalGenuineFamilyOf inp (quadricWorld m)) :=
  canonical_quadric_orbitLaw_of_identification m inp
    (quadricAnalytificationUnconditional m)
    (quadricKappa m (quadricPointsGate m) G3)
    (fun p hple hpne => quadricKappa_ne_zero m (quadricPointsGate m) G3 hple hpne)
    (mono₀_of_gates m (quadricAnalytificationUnconditional m)
      (quadricKappa m (quadricPointsGate m) G3)
      (fun p hple hpne => quadricKappa_ne_zero m (quadricPointsGate m) G3 hple hpne)
      (quadricSpacePathJoined m))
    α β hαβ Z hZne
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))
    (quadricRulingSwapWord m (quadricPointsGate m) G3 α β hαβ G5 Z hZne)
    (quadricRulingSwapWord_hodge m (quadricPointsGate m) G3 α β hαβ G5 Z hZne)
    (quadricRulingSwapWord_hconj m (quadricPointsGate m) G3 α β hαβ G5 Z hZne)
    (hA.trans (quadricHodgeData_analytification m
      (quadricAnalytificationUnconditional m)
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
      hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).symm)
    hbig hcl

/-- **BOTH CONJECTURE FORMS AT THE CANONICAL QUADRIC DATUM.**  The
repository's conditional chain fired at the canonical family's quadric datum
under the identifications of the row above: every rational Hodge class is the
class of a genuine rational algebraic cycle, and a finite rational
combination of genuine point-cycle classes. -/
theorem canonical_quadric_everyHodge_of_identification (m : ℕ) [NeZero m]
    (inp : ClassicalG0Inputs)
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0)
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (W_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      (realizedWordPair W).cohomologyOperator γ.1 ∈
        rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
    (hconj : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
        (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
        ⟨(realizedWordPair W).cohomologyOperator γ.1, W_hodge γ⟩
        = rulingSwapLetter
          (quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
            (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ))
    (hA : inp.analytification (quadricWorld m) =
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading (quadricWorld m) p =
      hodgeBigradingAlong
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) hA p)
    (hcl : ∀ p : ℕ, inp.cycleClass (quadricWorld m) p =
      cycleClassAlong
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) hA p) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp (quadricWorld m)) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (canonicalGenuineFamilyOf inp (quadricWorld m)) := by
  have hlaw := canonical_quadric_orbitLaw_of_identification m inp A κ hκne hmono₀
    α β hαβ Z hZne Z_A Z_B hZAB hswap W W_hodge hconj hA hbig hcl
  exact ⟨exactHodge_of_one_GST_fold_orbit hlaw,
    finiteRationalCombination_of_one_GST_fold_orbit hlaw⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check canonical_twelvePoint_orbitLaw_of_honestData
#check canonical_twelvePoint_orbitLaw_of_honestAnalytification
#check canonical_twelvePoint_everyHodge_of_identification
#check orbitLaw_of_quadric_pattern
#check quadric_orbitLaw_at_world
#check quadric_orbitLaw_at_world_of_wordTriple
#check quadric_orbitLaw_of_unconditionalWorld
#check canonical_quadric_orbitLaw_of_identification
#check canonical_quadric_orbitLaw_at_unconditionalAnalytification
#check canonical_quadric_everyHodge_of_identification

#print axioms canonical_twelvePoint_orbitLaw_of_honestData
#print axioms canonical_twelvePoint_orbitLaw_of_honestAnalytification
#print axioms canonical_twelvePoint_everyHodge_of_identification
#print axioms orbitLaw_of_quadric_pattern
#print axioms quadric_orbitLaw_at_world
#print axioms quadric_orbitLaw_at_world_of_wordTriple
#print axioms quadric_orbitLaw_of_unconditionalWorld
#print axioms canonical_quadric_orbitLaw_of_identification
#print axioms canonical_quadric_orbitLaw_at_unconditionalAnalytification
#print axioms canonical_quadric_everyHodge_of_identification

end GSTCanonicalOrbitLawsSiblings

end -- noncomputable section

/-
MODULE STATUS (Strike W1-H — the packaging lane, part 2).

The two fronts of the wave-22 frontier item 4 delivered: the twelve-point
orbit-law rows with their law gate DISCHARGED (the designated instantiation
seam of part 1, executed at `twelvePointHodgeData` + `twelvePoint_law`), and
the quadric-world orbit law — extracted from the strike-124 weld's own
certificate supply (§1), landed at the genuine quadric datum from the front's
named gates (§2), and ridden through part 1's identification seam (§3).  ZERO
placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms; expected
axiom set for every `#print axioms` receipt above: `[propext,
Classical.choice, Quot.sound]` (the rows ride the consumed laws' own axiom
sets).

PORT NOTES (the designated CI repair points of this file):

* (P1) The §0 field-bridging defeq checks: `twelvePointHodgeData.analytification`
  and the Along-casts melt at default transparency through the datum's own
  `rfl` receipts (`twelvePointHodgeData_analytification_eq`,
  `GSTTwelvePointHodgeData.lean:421-422`; the generic `_rfl` melt receipts of
  part 1 §0).  If the `.analytification`-projection spelling stalls in a
  binder, respell the premise at `twelvePointAnalytification` and bridge with
  the receipt — the shape §0's second row already uses.
* (P2) The §2 port: the block is the CI-green closure proof
  (`GSTQuadricHodgeData.lean:1130-1294`) verbatim, binder-for-binder, with the
  final application swapped from `quadric_world_pattern_closure` to §1's
  `orbitLaw_of_quadric_pattern` and the dead fibers fed explicitly.  The
  block's own discipline is preserved: `exact` at instance boundaries, `rw`
  only at the corpus receipts the source itself rewrites.  If a `show`-bridge
  stalls, the fallback is the source's own alternate spellings recorded in
  the PORT NOTES of `GSTQuadricHodgeData.lean`.
* (P3) The §1 engine consumes the weld's exported constructors
  (`emptyWordCertificate`, `emptyWordCertificate_cyclic`,
  `quadric_middle_swap_certificate`, `GSTRealizationWeld.lean:169/192/234`)
  with the weld's own argument order; the anonymous-constructor pattern
  `⟨emptyWordCertificate …, emptyWordCertificate_cyclic …⟩` is the weld's
  proof-body spelling.  Fallback: bind the certificate with `refine ⟨?_, ?_⟩`
  and `exact` each field.
* (P4) The §2/§3 gate-instantiation rows consume the final assembly's word
  triple at the gate-spelled data; the unconditional rows melt the
  gate-form/unconditional spellings at the one delta of
  `quadricAnalytificationUnconditional` (`GSTQuadricPointsGateDischarge.lean:1237-1239`)
  and the datum's `rfl` analytification receipt
  (`quadricHodgeData_analytification`, `GSTQuadricHodgeData.lean:890-900`).
  The G2 discharge sites pass `quadricSpacePathJoined m`
  (`GSTQuadricPathJoined.lean:854-855`) where `∀ x y : ↥A.space, Path x y` is
  expected — the space melts at the gate-form structure's own `space` field
  (`quadricAnalytificationOfGate`, `GSTQuadricAnalytification.lean:201-206`).
  If a delta stalls at reduced transparency, spell the bridge as an explicit
  `have` and `exact` through it (the part 1 (P1) discipline).
* (P5) The `NeZero` pass-throughs: every quadric row carries `[NeZero m]`
  exactly as the consumed corpus theorems do; no anonymous-instance
  synthesis occurs anywhere.
* (REG) Registration: append `"GSTCanonicalOrbitLawsSiblings"` to the roots
  list of `GSTHodgeProofSpineLib` (lakefile.toml, the list carrying
  `"GSTCanonicalOrbitLaws"` at HEAD 04f43ce) and regenerate the module
  inventory (scripts/gst-proof/import-map.py) — the sequencing law (inventory
  AFTER the lakefile edit), burned once at ea4c173.  The import cone adds the
  twelve-point law landing and the quadric/weld cones to part 1's cone; all
  are CI-green roots of their own libs at HEAD.
-/
