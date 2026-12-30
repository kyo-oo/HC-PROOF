import Mathlib
import GSTWeightZeroFoldSupply
import GSTBlockPairLetterOperator

/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# R6-B21 — THE S1-B2 FIBER ROWS: `s`, `hfiber`, `hcoheight`, `hline` AT THE
# CONSTRUCTED BLOCK PAIR — hT1'S GEOMETRY DISCHARGED MODULO ONE NAMED SEAM

THE TARGET (the letter interface, `GSTBlockPairLetter.lean:370-384` and the
assembly `GSTBlockPairLetterOperator.lean:307-365`, verbatim): the block-pair
letter's geometry family — per `j : Fin (M-1)` at the pinned R4 leg order
`(c, c') = (lineShiftRead M j, lineShiftWrite M j)`:

    K       := blockPairCorrespondence M c c'          (GAP-B, LANDED, green)
    s       : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier
    hfiber  : K.leftFiberFinset ξ.1 = if lineIndexOfGeneric M (lineComponentOf M ξ) = c
                then {s ξ} else ∅
    hcoheight : Order.coheight (K.right (s ξ)) = 1
    hweight : pointResidueWeight K.right z = 1         (LANDED, green, GAP-C)
    hline   : lineIndexOfGeneric M (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c'

Feed all six and `GSTBlockPairLetterOperator.blockPairLetter_fold_supply`
fires W1-E's frozen reduction `lineOne_fold_supply` — the chart's `hT1`, the
M4 debt row at the finite-line weight-`1` chart.

## THE KILL (weight-0 twin lifted one weight)

The weight-`0` twin `blockPairCorrespondence_leftFiberFinset_zero`
(GSTWeightZeroFoldSupply.lean:334-370, rides the push) computes the left fiber
over the COHEIGHT-ZERO points: the ℙ¹ generic point is constructed, the block
embedding's point action is the ideal comap
(`lineBlockEmbedding_apply_ideal`), the bottom ideal comaps to the c-th
generic ideal (the comap-kernel chain), injectivity is the closed immersion,
and off-line fibers die by incomparability of distinct generic ideals.

THIS MODULE lifts every one of those moves one weight, at the COHEIGHT-ONE
points — the comap-kernel chain the twin uses, lifted:

* §1 THE COMPONENT-IDEAL BRIDGE — the on-line ideal containment
  (`lineIndexOfGeneric M (lineComponentOf M ξ) = c → lineGenericIdeal M c ≤
  ξ.1.asHomogeneousIdeal.toIdeal`), the ←-direction of the landed image law
  (`lineBlockEmbedding_image`, GSTLineBlockEmbedding.lean:712-722, verbatim).
* §2 THE TWO-LINE DISJOINTNESS LAW — a world point whose ideal contains the
  generic ideals of two distinct lines contains every variable image, hence
  the irrelevant ideal — extracted as a law from the inline core of
  `exists_unique_generic_above` (GSTFiniteLinePointAlgebra.lean:1361-1370).
* §3 EVERY WORLD POINT LIES ON SOME LINE — the missing-variable primeness
  argument of `exists_eq_lineGenericPoint` (:1294-1314), packaged.
* §4 THE SECTION `blockPairSection` — CONSTRUCTED: on-line points take
  `lineBlockEmbedding_pointOfOnLine` (the landed ℙ¹ lift, GSTLineBlockEmbedding.lean:615,
  the comap-image ideal at the c-retraction); off-line points take the SAME
  lift at the write line's closed point (so the right image is
  `lineClosedPointAt M c'`, coheight ONE by the green receipt, whatever the
  junk branch does).
* §5 THE SECTION LAW — `e_c (s ξ) = ξ.1`: the point equality from the ideal
  equality via the comap chain (`lineBlockEmbedding_apply_ideal` +
  `HomogeneousIdeal.toIdeal_comap` + `toIdeal_map` + the comap-map roundtrip
  `comap_map_eq_of_le_ker` + `projectiveSpectrum_ext`) — the twin's
  `lineBlockEmbedding_genericPoint` route at one weight up.
* §6 **THE FIBER ROW `hfiber`, KILLED** — `blockPairCorrespondence_leftFiberFinset_one`:
  the singleton `{s ξ}` exactly on line `c` (the twin template: `mem_leftFiberFinset`,
  R4-left, the section law, `lineBlockEmbedding_injective`), empty off line
  (the image ideal carries `I_c` by the twin's `lineBlockEmbedding_ideal_le_generic`,
  the component ideal carries `I_i`, and §2 kills the two-line point).
* §7-§8 THE RIGHT LEG'S ORDER RECEIPTS — the image ideal is non-bottom
  (else the roundtrip forces `ξ.1 = lineGenericPoint M c` and the coheights
  disagree), and the right image sits STRICTLY below the write line's generic
  point (the kernel-under-comap law `lineGenericIdeal_le_comap` gives ≤; the
  NEW surjection correspondence `blockProjQuotAt_comap_eq_ker` — comap `= ker ↔ = ⊥`
  — gives ≠).
* §9-§10 THE COHEIGHT AND LINE ROWS, under ONE NAMED SEAM —
  `ProjectiveLinePrimePair`: the ℙ¹ prime-pair law (a prime ideal `I ≤` a
  non-bottom point-prime of `ℂ[X₀,X₁]` is `⊥` or the point-prime itself).
  Under it: every point strictly above the right image lies ON line `c'`
  (§3 + the block-variable kill through the c'-retraction, mirroring the
  `pointOfOnLine` variable-kill at :651-664), its transported image ideal is
  prime (`imageIdeal_isPrime`) and `≤` the section's image ideal, so the seam
  splits it: `⊥` forces the point to be the generic (the roundtrip +
  `eq_lineGenericPoint_of_le`), the point-prime itself forces the point to BE
  the right image (dead by strictness).  `Order.coheight_le_coe_iff` then
  bounds the coheight by one; `Order.coheight_add_one_le` at the strict
  generic bounds it below.  The line row rides `lineComponentOf_unique` at the
  same strictness.
* §11 THE HWEIGHT ROW — the green `blockPairCorrespondence_pointResidueWeight_one`,
  restated at the pinned legs.
* §12 THE FEED — all rows instantiated at the pinned leg order and fired into
  W2-B's frozen assemblers: `blockPairLetter_fold_supply` (the chart's `hT1`
  membership, THE M4 ROW) and `blockPairLetter_liveCapacityChart` (the ternary
  `LiveCapacityChart` row), each modulo the one seam, per `j : Fin (M-1)`.

## THE SEAM (one, named, carried in the open)

`ProjectiveLinePrimePair` — the ℙ¹ prime-pair law at `ℂ[X₀, X₁]` — is the
designated next strike's target; it is the full height-one classification of
the point-prime lattice of `Proj (ProjectiveGrading 1)` and is NOT proved
here (the corpus has only its closed-point instance, `no_intermediate_pointAt`,
whose elementary descent runs at the principal ideal `(X₁)`).  Everything
else is landed: the section datum, the fiber row, the strictness receipts,
the order machinery, and both assembly feeds.  The seam enters ONLY through
the `hcoheight`/`hline` rows; `hfiber` and `hweight` are seam-free.

Every Mathlib name below is pin-verified at 51e6992efd06126df61a496bebf8f49482a4e129
(research/pin/mathlib-51e6992/) or CI-green in the corpus.  Zero sorry, zero
admit, zero new axioms, zero native_decide.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC GSTFiniteLineRing
attribute [local instance] MvPolynomial.gradedAlgebra
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTNativeCodimensionCyclePresentation
open GSTSphereUnionComponents
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTBlockPairNativeImage
open GSTFiniteLineShiftSupply
open GSTLineOneFoldSupply
open GSTBlockPairCorrespondence
open GSTLineBlockEmbedding
open GSTBlockPairLetterOperator
open GSTWeightZeroFoldSupply
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure

/- The specialization order on scheme points, as the order bridge
`le_iff_ideal` and every coheight receipt consume it (the green corpus's own
local instance, GSTFiniteLinePointAlgebra.lean:802). -/
attribute [local instance] specializationOrder

namespace GSTBlockPairLetterFiberRows

/-! ## §1 The component-ideal bridge (the on-line ideal containment) -/

/-- **THE COMPONENT-IDEAL BRIDGE** — a coheight-one point whose component
index is `c` carries the `c`-th generic ideal under its point ideal: the
←-direction of the landed image law
(GSTLineBlockEmbedding.lean:712-722), extracted as a named law so both the
fiber row and the section construction consume it. -/
theorem lineComponentOf_ideal_le (M : ℕ) [NeZero M]
    (ξ : CodimensionPoint (finiteLineWorld M).X 1) (c : Fin M)
    (hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c) :
    lineGenericIdeal M c ≤ ξ.1.asHomogeneousIdeal.toIdeal := by
  have hη : (lineComponentOf M ξ).1 = lineGenericPoint M c := by
    rw [← hc, lineIndexOfGeneric_spec]
  have habove : ξ.1 < (lineComponentOf M ξ).1 := lineComponentOf_above M ξ
  rw [hη] at habove
  have hgen : (lineGenericPoint M c).asHomogeneousIdeal.toIdeal ≤
      ξ.1.asHomogeneousIdeal.toIdeal :=
    (le_iff_ideal M ξ.1 (lineGenericPoint M c)).mp (le_of_lt habove)
  rw [lineGenericPoint_asIdeal] at hgen
  exact hgen

/-! ## §2 The two-line disjointness law -/

/-- **NO POINT LIES ON TWO LINES** — a world point whose ideal contains the
generic ideals of two distinct lines contains every variable image (each
variable lies in one of the two generic ideals by the block split), hence the
irrelevant ideal by `irrelevant_le_of_mem_variables`, contradicting the
`Proj` point axiom.  The inline core of `exists_unique_generic_above`
(GSTFiniteLinePointAlgebra.lean:1361-1370), extracted as a law. -/
theorem linePoint_not_on_two_lines (M : ℕ) {i c : Fin M} (hic : i ≠ c)
    (P : finiteLineScheme M)
    (hi : lineGenericIdeal M i ≤ P.asHomogeneousIdeal.toIdeal)
    (hc : lineGenericIdeal M c ≤ P.asHomogeneousIdeal.toIdeal) : False := by
  apply P.not_irrelevant_le
  show (HomogeneousIdeal.irrelevant (lineGrading M)).toIdeal ≤
    P.asHomogeneousIdeal.toIdeal
  exact irrelevant_le_of_mem_variables M _ (fun a => by
    rcases eq_or_ne (a.val / 2) c.val with hblock | hblock
    · exact hi (mem_lineGenericIdeal M i
        (fun hcon => hic (Fin.ext (by omega))))
    · exact hc (mem_lineGenericIdeal M c hblock))

/-! ## §3 Every world point lies on some line -/

/-- **EVERY WORLD POINT LIES ON SOME LINE** — for any point of the line world
there is a block index whose generic ideal sits under the point's ideal: take
a variable image avoiding the ideal (`exists_variable_not_mem`); every other
block's variable image lies IN the ideal (else the cross-product vanishing
`crossMul_eq_zero` and primality force the avoiding variable in); so the
missing variable's own block index works.  The argument core of
`exists_eq_lineGenericPoint` (GSTFiniteLinePointAlgebra.lean:1294-1314),
packaged. -/
theorem exists_lineGenericIdeal_le (M : ℕ) (w : finiteLineScheme M) :
    ∃ i : Fin M, lineGenericIdeal M i ≤ w.asHomogeneousIdeal.toIdeal := by
  obtain ⟨a, ha⟩ := exists_variable_not_mem M w
  refine ⟨⟨a.val / 2, by have := a.isLt; omega⟩, ?_⟩
  have hblock : ∀ b : Fin (2 * M), b.val / 2 ≠ a.val / 2 →
      lineQuotientMap M (MvPolynomial.X b) ∈ w.asHomogeneousIdeal.toIdeal := by
    intro b hb
    have hzero : lineQuotientMap M (MvPolynomial.X a) *
        lineQuotientMap M (MvPolynomial.X b) = 0 :=
      crossMul_eq_zero M (fun hcon => hb hcon.symm)
    have hmem : lineQuotientMap M (MvPolynomial.X a) *
        lineQuotientMap M (MvPolynomial.X b) ∈ w.asHomogeneousIdeal.toIdeal := by
      rw [hzero]; exact Submodule.zero_mem _
    rcases w.isPrime.mem_or_mem hmem with h1 | h2
    · exact absurd h1 ha
    · exact h2
  rw [lineGenericIdeal, Ideal.span_le]
  rintro _ ⟨b, rfl⟩
  exact hblock b.1 b.2

/-! ## §4 The section datum -/

/-- **THE FIBER SECTION** — the S1-B2 datum `s`, CONSTRUCTED.  On-line
coheight-one points (component index `c`) take the landed ℙ¹ lift
`lineBlockEmbedding_pointOfOnLine` at the c-retraction (the comap-image ideal
of the point's ideal); off-line points take the SAME lift at the write line's
closed point, so the right image is `lineClosedPointAt M c'` — a green
coheight-one point — on every branch. -/
noncomputable def blockPairSection (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    (blockPairCorrespondence M c c').carrier :=
  if h : lineIndexOfGeneric M (lineComponentOf M ξ) = c then
    lineBlockEmbedding_pointOfOnLine M c ξ (lineComponentOf_ideal_le M ξ c h)
  else
    lineBlockEmbedding_pointOfOnLine M c'
      ⟨lineClosedPointAt M c', lineClosedPointAt_coheight M c'⟩
      (by rw [lineClosedPointAt_asIdeal M c']
          exact lineGenericIdeal_le_lineClosedIdealAt M c')

/-! ## §5 The section law -/

/-- **THE RAW LIFT'S LEFT LAW** — the ℙ¹ lift of an on-line coheight-one
point reads back through the embedding as the point itself: the point
equality is the ideal equality through the comap chain — the embedding's
ideal action (`lineBlockEmbedding_apply_ideal`, the weight-0 twin), the
homogeneous-comap bridge (`HomogeneousIdeal.toIdeal_comap`), the lift's
image ideal (`HomogeneousIdeal.toIdeal_map` at the landed construction's
own field), and the comap-map roundtrip (`comap_map_eq_of_le_ker`,
crossed at `exact` through the green `toRingHom` bridge — the
`lineBlockEmbedding_image` discipline, GSTLineBlockEmbedding.lean:723-729)
— closed by `projectiveSpectrum_ext` + `HomogeneousIdeal.ext`.  Stated at
the RAW `lineBlockEmbedding_pointOfOnLine` term (no `dite`), so both the
on-line and the off-line branch of the section consume it without ever
unfolding a stuck `dite`. -/
theorem lineBlockEmbedding_pointOfOnLine_left (M : ℕ) (c : Fin M)
    (x : CodimensionPoint (finiteLineScheme M) 1)
    (hx : lineGenericIdeal M c ≤ x.1.asHomogeneousIdeal.toIdeal) :
    lineBlockEmbedding M c (lineBlockEmbedding_pointOfOnLine M c x hx) = x.1 := by
  refine projectiveSpectrum_ext ?_
  refine HomogeneousIdeal.ext ?_
  rw [lineBlockEmbedding_apply_ideal M c
      (lineBlockEmbedding_pointOfOnLine M c x hx),
    HomogeneousIdeal.toIdeal_comap]
  have hmap : (lineBlockEmbedding_pointOfOnLine M c x hx).asHomogeneousIdeal.toIdeal =
      Ideal.map (blockProjQuotAt M c).toRingHom x.1.asHomogeneousIdeal.toIdeal :=
    HomogeneousIdeal.toIdeal_map (blockProjGradedHom M c)
  rw [hmap]
  exact comap_map_eq_of_le_ker M c _ hx

/-- **THE SECTION LAW** — over an on-line coheight-one point the section
lands the left leg at the point itself: `e_c (s ξ) = ξ.1` (the raw lift's
left law at the `dif_pos`-rewritten section). -/
theorem blockPairSection_left' (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c) :
    lineBlockEmbedding M c (blockPairSection M c c' ξ) = ξ.1 := by
  have hs : blockPairSection M c c' ξ =
      lineBlockEmbedding_pointOfOnLine M c ξ (lineComponentOf_ideal_le M ξ c hc) :=
    dif_pos hc
  rw [hs]
  exact lineBlockEmbedding_pointOfOnLine_left M c ξ
    (lineComponentOf_ideal_le M ξ c hc)

/-- **THE SECTION LAW AT THE CORRESPONDENCE** — the K-shaped form of §5 at
R4-left. -/
theorem blockPairSection_left (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c) :
    (blockPairCorrespondence M c c').left (blockPairSection M c c' ξ) = ξ.1 := by
  rw [blockPairCorrespondence_left M c c']
  exact blockPairSection_left' M c c' ξ hc

/-- **THE OFF-LINE BRANCH'S RIGHT IMAGE** — off line `c` the section's right
image IS the write line's closed point (the raw lift's left law at
`(c', closed)`), a green coheight-one point. -/
theorem blockPairSection_right_closedPoint (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hc : ¬ lineIndexOfGeneric M (lineComponentOf M ξ) = c) :
    (blockPairCorrespondence M c c').right (blockPairSection M c c' ξ) =
      lineClosedPointAt M c' := by
  have hs : blockPairSection M c c' ξ =
      lineBlockEmbedding_pointOfOnLine M c'
        ⟨lineClosedPointAt M c', lineClosedPointAt_coheight M c'⟩
        (by rw [lineClosedPointAt_asIdeal M c']
            exact lineGenericIdeal_le_lineClosedIdealAt M c') :=
    dif_neg hc
  rw [blockPairCorrespondence_right M c c', hs]
  exact lineBlockEmbedding_pointOfOnLine_left M c'
    ⟨lineClosedPointAt M c', lineClosedPointAt_coheight M c'⟩ _

/-! ## §6 THE FIBER ROW (S1-B2's load-bearing kill) -/

/-- **THE LEFT FIBER OF THE BLOCK-PAIR CORRESPONDENCE AT A COHEIGHT-ONE
POINT.**  The weight-one lift of the weight-zero twin
(`blockPairCorrespondence_leftFiberFinset_zero`): over an on-line point the
fiber is the singleton `{s ξ}` (R4-left, the section law, and the closed
immersion's injectivity); over an off-line point the fiber is EMPTY (the
image ideal carries the `c`-th generic ideal by the twin's
`lineBlockEmbedding_ideal_le_generic`, the point's component ideal carries
its own line's generic ideal, and §2's two-line disjointness law kills the
point).  THE `hfiber` ROW OF THE LETTER INTERFACE, DISCHARGED AT THE
CONSTRUCTED PAIR. -/
theorem blockPairCorrespondence_leftFiberFinset_one (M : ℕ) [NeZero M]
    (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    (blockPairCorrespondence M c c').leftFiberFinset ξ.1 =
      if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
        {blockPairSection M c c' ξ} else ∅ := by
  by_cases hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c
  · rw [if_pos hc]
    ext z
    simp only [FiniteClosedCorrespondence.mem_leftFiberFinset, Finset.mem_singleton]
    constructor
    · intro hz
      rw [blockPairCorrespondence_left M c c'] at hz
      exact lineBlockEmbedding_injective M c
        (hz.trans (blockPairSection_left' M c c' ξ hc).symm)
    · intro hz
      rw [blockPairCorrespondence_left M c c', hz]
      exact blockPairSection_left' M c c' ξ hc
  · rw [if_neg hc]
    ext z
    simp only [FiniteClosedCorrespondence.mem_leftFiberFinset, Finset.notMem_empty]
    refine iff_of_false (fun hz => ?_) (fun hcon => hcon.elim)
    rw [blockPairCorrespondence_left M c c'] at hz
    have hle : lineGenericIdeal M c ≤ ξ.1.asHomogeneousIdeal.toIdeal := by
      rw [← hz]
      exact lineBlockEmbedding_ideal_le_generic M c z
    have h2 : lineGenericIdeal M (lineIndexOfGeneric M (lineComponentOf M ξ)) ≤
        ξ.1.asHomogeneousIdeal.toIdeal :=
      lineComponentOf_ideal_le M ξ _ rfl
    exact linePoint_not_on_two_lines M hc ξ.1 h2 hle

/-! ## §7 The image ideal of the section is non-bottom -/

/-- **THE SURJECTION CORRESPONDENCE** — under the surjective block retraction
(`blockProjQuotAt_surjective`), the comap of an ideal equals the kernel (the
c-th generic ideal) exactly when the ideal is bottom.  The ←-direction is
the comap-kernel chain of the weight-zero twin; the →-direction lifts
witnesses through the surjection.  NEW LAW, composed from the kernel law,
the surjectivity, and `Ideal.mem_comap`. -/
theorem blockProjQuotAt_comap_eq_ker (M : ℕ) (c : Fin M)
    (J : Ideal (MvPolynomial (Fin 2) ℂ)) :
    Ideal.comap (blockProjQuotAt M c).toRingHom J = lineGenericIdeal M c ↔
      J = ⊥ := by
  constructor
  · intro h
    refine le_antisymm ?_ bot_le
    intro y hy
    obtain ⟨x, rfl⟩ := (blockProjQuotAt_surjective M c) y
    have hx : x ∈ Ideal.comap (blockProjQuotAt M c).toRingHom J :=
      Ideal.mem_comap.mpr (show (blockProjQuotAt M c).toRingHom x ∈ J from hy)
    rw [h] at hx
    have h0 : blockProjQuotAt M c x = 0 := (mem_lineGenericIdeal_iff M c x).mp hx
    rw [Submodule.mem_bot]
    exact h0
  · intro h
    rw [h, ← ker_blockProjQuotAt M c, RingHom.ker_eq_comap_bot]

/-- **THE SECTION'S IMAGE IDEAL IS NON-BOTTOM** — the ℙ¹ point lifting an
on-line coheight-one point has a nonzero point ideal: if the image ideal were
bottom, the comap-map roundtrip would force `ξ`'s ideal to be the c-th generic
ideal, hence `ξ.1 = lineGenericPoint M c` (`eq_lineGenericPoint_of_le`), and
the coheights disagree (`1 ≠ 0`).  The coheight-mismatch idiom of the landed
image law (GSTLineBlockEmbedding.lean:698-704). -/
theorem blockPairSection_imageIdeal_ne_bot (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c) :
    (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal ≠ ⊥ := by
  intro hbot
  have hQmap : (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal =
      Ideal.map (blockProjQuotAt M c).toRingHom ξ.1.asHomogeneousIdeal.toIdeal := by
    have hs : blockPairSection M c c' ξ =
        lineBlockEmbedding_pointOfOnLine M c ξ (lineComponentOf_ideal_le M ξ c hc) :=
      dif_pos hc
    rw [hs]
    exact HomogeneousIdeal.toIdeal_map (blockProjGradedHom M c)
  have hker : ξ.1.asHomogeneousIdeal.toIdeal = lineGenericIdeal M c := by
    rw [← comap_map_eq_of_le_ker M c _ (lineComponentOf_ideal_le M ξ c hc),
      ← hQmap, hbot, ← ker_blockProjQuotAt M c, RingHom.ker_eq_comap_bot]
  have hpt : ξ.1 = lineGenericPoint M c :=
    eq_lineGenericPoint_of_le M c ξ.1 (le_of_eq hker)
  have h1 : Order.coheight ξ.1 = Order.coheight (lineGenericPoint M c) := by
    exact congrArg (fun x : finiteLineScheme M => Order.coheight x) hpt
  erw [ξ.2, lineGenericPoint_coheight] at h1
  simp at h1

/-! ## §8 The right leg sits strictly below the write line's generic point -/

/-- **THE RIGHT IMAGE IS STRICTLY BELOW THE WRITE LINE'S GENERIC POINT** —
over an on-line point, `e_{c'} (s ξ) < lineGenericPoint M c'`.  The ≤-half is
the kernel-under-comap law `lineGenericIdeal_le_comap` at R4-right; the ≠-half
is §7 through the surjection correspondence (if the right image were the
generic point, its ideal would be the comap of the section's ideal equal to
the kernel, forcing the section's image ideal bottom). -/
theorem blockPairSection_right_lt_generic (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c) :
    (blockPairCorrespondence M c c').right (blockPairSection M c c' ξ) <
      lineGenericPoint M c' := by
  refine lt_of_le_of_ne ((le_iff_ideal M _ _).mpr ?_) ?_
  · erw [blockPairCorrespondence_right M c c',
      lineBlockEmbedding_apply_ideal M c' (blockPairSection M c c' ξ),
      HomogeneousIdeal.toIdeal_comap, lineGenericPoint_asIdeal M c']
    exact lineGenericIdeal_le_comap M c'
      (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal
  · intro heq
    have hcongr := congrArg ProjectiveSpectrum.asHomogeneousIdeal heq
    have htoI := congrArg HomogeneousIdeal.toIdeal hcongr
    erw [lineGenericPoint_asIdeal] at htoI
    erw [blockPairCorrespondence_right M c c',
      lineBlockEmbedding_apply_ideal M c' (blockPairSection M c c' ξ),
      HomogeneousIdeal.toIdeal_comap] at htoI
    have hbot := (blockProjQuotAt_comap_eq_ker M c'
      (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal).mp htoI
    exact blockPairSection_imageIdeal_ne_bot M c c' ξ hc hbot

/-! ## §9 The seam (the ℙ¹ prime-pair law) -/

/-- **THE SEAM — THE ℙ¹ PRIME-PAIR LAW.**  A prime ideal of `ℂ[X₀, X₁]`
contained in a point-prime is either bottom or the point-prime itself — the
height-one classification of the point-prime lattice of
`Proj (ProjectiveGrading 1)`.  This is the ONE named interface this module
carries in the open; the corpus owns only its closed-point instance
(`no_intermediate_pointAt`, whose elementary descent runs at the principal
ideal `(X₁)`).  Everything downstream of it is landed here. -/
def ProjectiveLinePrimePair (Q : ProjectiveSpectrum (ProjectiveGrading 1)) :
    Prop :=
  ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
    I ≤ Q.asHomogeneousIdeal.toIdeal →
    I = ⊥ ∨ I = Q.asHomogeneousIdeal.toIdeal

/-! ## §10 The coheight row (under the seam) -/

/-- **THE COHEIGHT ROW `hcoheight`, DISCHARGED MODULO THE SEAM.**  The right
image of the section has coheight ONE.

Off line `c`: the right image is the write line's closed point — the green
receipt `lineClosedPointAt_coheight`.

On line `c`: the strict generic chain bounds below by one
(`Order.coheight_add_one_le` at §8).  Above: every strictly-higher point `w`
lies ON line `c'` — §3 hands a block index `i₀` with `I_{i₀} ≤ w`'s ideal; if
`i₀ ≠ c'`, the two write-line block variables land in the section's image
ideal through the c'-retraction comap, the landed `section_var_mem` pulls
them back to `ξ`'s ideal at the c-retraction, and the point's own
irrelevance kill (`irrelevant_le_of_mem_variables` +
`not_irrelevant_le`, the `pointOfOnLine` variable-kill at
GSTLineBlockEmbedding.lean:651-664, mirrored) dies — so `i₀ = c'`.  The
transported image ideal is prime (`imageIdeal_isPrime` at the kernel law)
and lies under the section's image ideal (the membership route through
`mem_map_iff_of_surjective` + `mem_comap`), so the seam splits it: bottom
forces `w` to be the write line's generic point (the comap roundtrip +
`eq_lineGenericPoint_of_le`); the section's ideal itself forces `w` to BE
the right image, dead by strictness.  Hence every strictly-higher point is
the generic point, `Order.coheight_le_coe_iff` bounds above by one, and the
green ending (`ENat.ne_top_iff_exists` + `natCast_le_natCast`, the
`lineClosedPointAt_coheight` closer) fuses the bounds. -/
theorem blockPairSection_coheight_of_primePair (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hpair : ProjectiveLinePrimePair (blockPairSection M c c' ξ)) :
    Order.coheight ((blockPairCorrespondence M c c').right
      (blockPairSection M c c' ξ)) = 1 := by
  by_cases hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c
  · -- the on-line branch: the seam machinery
    have hlt : (blockPairCorrespondence M c c').right (blockPairSection M c c' ξ) <
        lineGenericPoint M c' :=
      blockPairSection_right_lt_generic M c c' ξ hc
    have hzideal : ((blockPairCorrespondence M c c').right
        (blockPairSection M c c' ξ)).asHomogeneousIdeal.toIdeal =
        Ideal.comap (blockProjQuotAt M c').toRingHom
          (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal := by
      erw [blockPairCorrespondence_right M c c',
        lineBlockEmbedding_apply_ideal M c' (blockPairSection M c c' ξ),
        HomogeneousIdeal.toIdeal_comap]
      rfl
    have hlower : (1 : ℕ∞) ≤
        Order.coheight ((blockPairCorrespondence M c c').right
          (blockPairSection M c c' ξ)) := by
      have h := Order.coheight_add_one_le hlt
      erw [lineGenericPoint_coheight M c'] at h
      simpa using h
    have hupper : Order.coheight ((blockPairCorrespondence M c c').right
        (blockPairSection M c c' ξ)) ≤ ((1 : ℕ) : ℕ∞) := by
      rw [Order.coheight_le_coe_iff]
      intro w hw
      have hwle : w.asHomogeneousIdeal.toIdeal ≤
          Ideal.comap (blockProjQuotAt M c').toRingHom
            (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal := by
        rw [← hzideal]
        exact (le_iff_ideal M _ w).mp hw.le
      obtain ⟨i₀, hi₀⟩ := exists_lineGenericIdeal_le M w
      have hi₀c : i₀ = c' := by
        by_contra hne
        -- the two write-line variables land in the section's image ideal
        have hvarmem : ∀ a : Fin 2, (MvPolynomial.X a : MvPolynomial (Fin 2) ℂ) ∈
            (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal := by
          intro a
          rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha0
          · have ha : a = (⟨0, by omega⟩ : Fin 2) := Fin.ext (by omega)
            have hmemL : lineQuotientMap M (MvPolynomial.X (blockVarLeft M c')) ∈
                lineGenericIdeal M i₀ :=
              mem_lineGenericIdeal M i₀
                (fun hcon => hne (Fin.ext (by
                  rw [blockVarLeft_block M c'] at hcon; omega)))
            have hcomapL : lineQuotientMap M (MvPolynomial.X (blockVarLeft M c')) ∈
                Ideal.comap (blockProjQuotAt M c').toRingHom
                  (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal :=
              hwle (hi₀ hmemL)
            rw [Ideal.mem_comap] at hcomapL
            rw [ha, ← blockProjQuotAt_X_left M c']
            exact hcomapL
          · have ha : a = (⟨1, by omega⟩ : Fin 2) := Fin.ext (by omega)
            have hmemR : lineQuotientMap M (MvPolynomial.X (blockVarRight M c')) ∈
                lineGenericIdeal M i₀ :=
              mem_lineGenericIdeal M i₀
                (fun hcon => hne (Fin.ext (by
                  rw [blockVarRight_block M c'] at hcon; omega)))
            have hcomapR : lineQuotientMap M (MvPolynomial.X (blockVarRight M c')) ∈
                Ideal.comap (blockProjQuotAt M c').toRingHom
                  (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal :=
              hwle (hi₀ hmemR)
            rw [Ideal.mem_comap] at hcomapR
            rw [ha, ← blockProjQuotAt_X_right M c']
            exact hcomapR
        -- pulled back at the c-retraction: the two block-c variable images
        -- lie in ξ's ideal (the landed projector-stability receipt)
        have hQmap : (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal =
            Ideal.map (blockProjQuotAt M c).toRingHom
              ξ.1.asHomogeneousIdeal.toIdeal := by
          have hs : blockPairSection M c c' ξ =
              lineBlockEmbedding_pointOfOnLine M c ξ
                (lineComponentOf_ideal_le M ξ c hc) :=
            dif_pos hc
          rw [hs]
          exact HomogeneousIdeal.toIdeal_map (blockProjGradedHom M c)
        have hgen := lineComponentOf_ideal_le M ξ c hc
        have hmemvar : ∀ a : Fin 2,
            lineQuotientMap M (blockInclFamily M c a) ∈
            ξ.1.asHomogeneousIdeal.toIdeal := by
          intro a
          have hv : (MvPolynomial.X a : MvPolynomial (Fin 2) ℂ) ∈
              Ideal.map (blockProjQuotAt M c).toRingHom
                ξ.1.asHomogeneousIdeal.toIdeal := by
            rw [← hQmap]
            exact hvarmem a
          exact section_var_mem hgen a hv
        have hall : ∀ b : Fin (2 * M),
            lineQuotientMap M (MvPolynomial.X b) ∈
            ξ.1.asHomogeneousIdeal.toIdeal := by
          intro b
          rcases eq_or_ne (b.val / 2) c.val with hblock | hblock
          · have h2 : b.val = 2 * c.val ∨ b.val = 2 * c.val + 1 := by omega
            rcases h2 with hL | hR
            · rw [show b = blockVarLeft M c from Fin.ext (by
                  rw [blockVarLeft_val]; exact hL)]
              exact hmemvar ⟨0, by omega⟩
            · rw [show b = blockVarRight M c from Fin.ext (by
                  rw [blockVarRight_val]; exact hR)]
              exact hmemvar ⟨1, by omega⟩
          · exact hgen (mem_lineGenericIdeal M c hblock)
        exact ξ.1.not_irrelevant_le (irrelevant_le_of_mem_variables M _ hall)
      rw [hi₀c] at hi₀
      have hprime : (Ideal.map (blockProjQuotAt M c').toRingHom
          w.asHomogeneousIdeal.toIdeal).IsPrime :=
        imageIdeal_isPrime M c' w.asHomogeneousIdeal.toIdeal w.isPrime hi₀
      have hWle : (Ideal.map (blockProjQuotAt M c').toRingHom
          w.asHomogeneousIdeal.toIdeal) ≤
          (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal := by
        intro y hy
        obtain ⟨p, hp, hpy⟩ :=
          (Ideal.mem_map_iff_of_surjective _ (blockProjQuotAt_surjective M c')).mp hy
        have hpc : p ∈ Ideal.comap (blockProjQuotAt M c').toRingHom
            (blockPairSection M c c' ξ).asHomogeneousIdeal.toIdeal :=
          hwle hp
        rw [Ideal.mem_comap] at hpc
        rw [← hpy]
        exact hpc
      rcases hpair _ hprime hWle with hW | hW
      · -- the transported prime is bottom: w is the write line's generic point
        have hwbot : w.asHomogeneousIdeal.toIdeal = lineGenericIdeal M c' := by
          rw [← comap_map_eq_of_le_ker M c' w.asHomogeneousIdeal.toIdeal hi₀,
            hW, ← ker_blockProjQuotAt M c', RingHom.ker_eq_comap_bot]
        erw [eq_lineGenericPoint_of_le M c' w (le_of_eq hwbot),
          lineGenericPoint_coheight]
        norm_num
      · -- the transported prime is the section's own ideal: w is the right
        -- image itself — dead by strictness
        have hwz : w.asHomogeneousIdeal.toIdeal =
            ((blockPairCorrespondence M c c').right
              (blockPairSection M c c' ξ)).asHomogeneousIdeal.toIdeal := by
          rw [← comap_map_eq_of_le_ker M c' w.asHomogeneousIdeal.toIdeal hi₀,
            hW, hzideal]
        exact absurd ((projectiveSpectrum_ext
          (HomogeneousIdeal.ext hwz)).symm) hw.ne
    -- fuse the bounds (the green `lineClosedPointAt_coheight` ending)
    have hne : Order.coheight ((blockPairCorrespondence M c c').right
        (blockPairSection M c c' ξ)) ≠ ⊤ := by
      intro htop
      rw [htop] at hupper
      exact absurd hupper (by simp)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn] at hupper hlower ⊢
    have hn1 : n ≤ 1 := ENat.natCast_le_natCast.mp hupper
    have hn2 : 1 ≤ n := ENat.natCast_le_natCast.mp hlower
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl]
    exact congrArg ((↑) : ℕ → ℕ∞) (le_antisymm (α := ℕ) hn1 hn2)
  · -- the off-line branch: the green closed-point coheight receipt
    rw [blockPairSection_right_closedPoint M c c' ξ hc]
    exact lineClosedPointAt_coheight M c'

/-! ## §11 The line row (under the seam) -/

/-- **THE LINE ROW `hline`, DISCHARGED MODULO THE SEAM.**  The right image's
unique generic-above point is the write line's generic point — on-line by §8
and `lineComponentOf_unique`; off-line the right image IS the write line's
closed point and `lineClosedPointAt_lt` closes.  The component index is then
`c'` by `lineIndexOfGeneric_lineGenericPoint`. -/
theorem blockPairSection_line_of_primePair (M : ℕ) [NeZero M] (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hpair : ProjectiveLinePrimePair (blockPairSection M c c' ξ)) :
    lineIndexOfGeneric M (lineComponentOf M
      ⟨(blockPairCorrespondence M c c').right (blockPairSection M c c' ξ),
        blockPairSection_coheight_of_primePair M c c' ξ hpair⟩) = c' := by
  by_cases hc : lineIndexOfGeneric M (lineComponentOf M ξ) = c
  · have hlt : (blockPairCorrespondence M c c').right (blockPairSection M c c' ξ) <
        lineGenericPoint M c' :=
      blockPairSection_right_lt_generic M c c' ξ hc
    have hcomp : lineComponentOf M
        ⟨(blockPairCorrespondence M c c').right (blockPairSection M c c' ξ),
          blockPairSection_coheight_of_primePair M c c' ξ hpair⟩ =
        ⟨lineGenericPoint M c', lineGenericPoint_coheight M c'⟩ :=
      (lineComponentOf_unique M _ _ hlt).symm
    erw [hcomp]
    exact lineIndexOfGeneric_lineGenericPoint M c'
  · have hsub : (⟨(blockPairCorrespondence M c c').right (blockPairSection M c c' ξ),
        blockPairSection_coheight_of_primePair M c c' ξ hpair⟩ :
        CodimensionPoint (finiteLineWorld M).X 1) =
        ⟨lineClosedPointAt M c', lineClosedPointAt_coheight M c'⟩ :=
      Subtype.ext (blockPairSection_right_closedPoint M c c' ξ hc)
    erw [hsub]
    have hcomp : lineComponentOf M
        ⟨lineClosedPointAt M c', lineClosedPointAt_coheight M c'⟩ =
        ⟨lineGenericPoint M c', lineGenericPoint_coheight M c'⟩ :=
      (lineComponentOf_unique M _ _ (lineClosedPointAt_lt M c')).symm
    erw [hcomp]
    exact lineIndexOfGeneric_lineGenericPoint M c'

/-! ## §12 The rows at the pinned leg order -/

/-- **THE FIBER ROW AT THE PINNED LEGS** — the `hfiber` row of W2-B's
geometry family, per `j : Fin (M-1)`, at the R4 leg order
`(lineShiftRead M j, lineShiftWrite M j)`. -/
theorem blockPairCorrespondence_leftFiberFinset_one_family (M : ℕ) [NeZero M]
    (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    (blockPairCorrespondence M (lineShiftRead M j) (lineShiftWrite M j)).leftFiberFinset
        ξ.1 =
      if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
        {blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ} else ∅ :=
  blockPairCorrespondence_leftFiberFinset_one M (lineShiftRead M j)
    (lineShiftWrite M j) ξ

/-- **THE WEIGHT ROW AT THE PINNED LEGS** — the green GAP-C receipt
(`blockPairCorrespondence_pointResidueWeight_one`,
GSTBlockPairCorrespondence.lean:252-257), restated per `j`. -/
theorem blockPairCorrespondence_pointResidueWeight_one_family (M : ℕ) [NeZero M]
    (j : Fin (M - 1))
    (z : (blockPairCorrespondence M (lineShiftRead M j) (lineShiftWrite M j)).carrier) :
    pointResidueWeight
      (blockPairCorrespondence M (lineShiftRead M j) (lineShiftWrite M j)).right z = 1 :=
  blockPairCorrespondence_pointResidueWeight_one M (lineShiftRead M j)
    (lineShiftWrite M j) z

/-! ## §13 THE FEEDS (hT1 modulo the seam) -/

/-- **THE CHART'S `hT1`, FIRED MODULO THE SEAM** — the successor-fold
membership of the weight-one line chart
(`GSTFiniteLineCapacityChart.lean:374-381`, the M4 debt row), discharged from
the constructed block-pair geometry family at the pinned leg order: W2-B's
frozen assembler `blockPairLetter_fold_supply` consumes its six rows; the
fiber and weight rows are the landed seam-free ones; the coheight and line
rows ride the seam per `j`.  Kill the ℙ¹ prime-pair law and this theorem is
unconditional. -/
theorem blockPairLetter_fold_supply_of_primePair (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hpair : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      ProjectiveLinePrimePair
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ)) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTBlockPairLetterOperator.blockPairLetter_fold_supply M hM ω hω
    (fun j => blockPairCorrespondence M (lineShiftRead M j) (lineShiftWrite M j))
    (fun j => blockPairSection M (lineShiftRead M j) (lineShiftWrite M j))
    (fun j ξ => blockPairCorrespondence_leftFiberFinset_one_family M j ξ)
    (fun j ξ => blockPairSection_coheight_of_primePair M (lineShiftRead M j)
      (lineShiftWrite M j) ξ (hpair j ξ))
    (fun j z => blockPairCorrespondence_pointResidueWeight_one_family M j z)
    (fun j ξ => blockPairSection_line_of_primePair M (lineShiftRead M j)
      (lineShiftWrite M j) ξ (hpair j ξ))

/-- **THE TERNARY LIVE-CAPACITY-CHART ROW, FIRED MODULO THE SEAM** — the
`LiveCapacityChart` row at `(finiteLineWorld M, lineDatum M ω, 1)`
(`GSTUniversalGenuineClosure.lean:194-208`), riding W2-B's capstone
`blockPairLetter_liveCapacityChart` at the same six rows. -/
theorem blockPairLetter_liveCapacityChart_of_primePair (M : ℕ) [NeZero M]
    (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hpair : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      ProjectiveLinePrimePair
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ)) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTBlockPairLetterOperator.blockPairLetter_liveCapacityChart M hM ω hω
    (fun j => blockPairCorrespondence M (lineShiftRead M j) (lineShiftWrite M j))
    (fun j => blockPairSection M (lineShiftRead M j) (lineShiftWrite M j))
    (fun j ξ => blockPairCorrespondence_leftFiberFinset_one_family M j ξ)
    (fun j ξ => blockPairSection_coheight_of_primePair M (lineShiftRead M j)
      (lineShiftWrite M j) ξ (hpair j ξ))
    (fun j z => blockPairCorrespondence_pointResidueWeight_one_family M j z)
    (fun j ξ => blockPairSection_line_of_primePair M (lineShiftRead M j)
      (lineShiftWrite M j) ξ (hpair j ξ))

/-! ## Receipts (the audit law: `#check` + `#print axioms` on every theorem) -/

#check @GSTBlockPairLetterFiberRows.lineComponentOf_ideal_le
#check @GSTBlockPairLetterFiberRows.linePoint_not_on_two_lines
#check @GSTBlockPairLetterFiberRows.exists_lineGenericIdeal_le
#check @GSTBlockPairLetterFiberRows.blockPairSection
#check @GSTBlockPairLetterFiberRows.lineBlockEmbedding_pointOfOnLine_left
#check @GSTBlockPairLetterFiberRows.blockPairSection_left'
#check @GSTBlockPairLetterFiberRows.blockPairSection_left
#check @GSTBlockPairLetterFiberRows.blockPairSection_right_closedPoint
#check @GSTBlockPairLetterFiberRows.blockPairCorrespondence_leftFiberFinset_one
#check @GSTBlockPairLetterFiberRows.blockProjQuotAt_comap_eq_ker
#check @GSTBlockPairLetterFiberRows.blockPairSection_imageIdeal_ne_bot
#check @GSTBlockPairLetterFiberRows.blockPairSection_right_lt_generic
#check @GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair
#check @GSTBlockPairLetterFiberRows.blockPairSection_coheight_of_primePair
#check @GSTBlockPairLetterFiberRows.blockPairSection_line_of_primePair
#check @GSTBlockPairLetterFiberRows.blockPairCorrespondence_leftFiberFinset_one_family
#check @GSTBlockPairLetterFiberRows.blockPairCorrespondence_pointResidueWeight_one_family
#check @GSTBlockPairLetterFiberRows.blockPairLetter_fold_supply_of_primePair
#check @GSTBlockPairLetterFiberRows.blockPairLetter_liveCapacityChart_of_primePair

#print axioms GSTBlockPairLetterFiberRows.lineComponentOf_ideal_le
#print axioms GSTBlockPairLetterFiberRows.linePoint_not_on_two_lines
#print axioms GSTBlockPairLetterFiberRows.exists_lineGenericIdeal_le
#print axioms GSTBlockPairLetterFiberRows.lineBlockEmbedding_pointOfOnLine_left
#print axioms GSTBlockPairLetterFiberRows.blockPairSection_left'
#print axioms GSTBlockPairLetterFiberRows.blockPairSection_left
#print axioms GSTBlockPairLetterFiberRows.blockPairSection_right_closedPoint
#print axioms GSTBlockPairLetterFiberRows.blockPairCorrespondence_leftFiberFinset_one
#print axioms GSTBlockPairLetterFiberRows.blockProjQuotAt_comap_eq_ker
#print axioms GSTBlockPairLetterFiberRows.blockPairSection_imageIdeal_ne_bot
#print axioms GSTBlockPairLetterFiberRows.blockPairSection_right_lt_generic
#print axioms GSTBlockPairLetterFiberRows.blockPairSection_coheight_of_primePair
#print axioms GSTBlockPairLetterFiberRows.blockPairSection_line_of_primePair
#print axioms GSTBlockPairLetterFiberRows.blockPairCorrespondence_leftFiberFinset_one_family
#print axioms GSTBlockPairLetterFiberRows.blockPairCorrespondence_pointResidueWeight_one_family
#print axioms GSTBlockPairLetterFiberRows.blockPairLetter_fold_supply_of_primePair
#print axioms GSTBlockPairLetterFiberRows.blockPairLetter_liveCapacityChart_of_primePair

end GSTBlockPairLetterFiberRows

end -- noncomputable section

/-! ## STRIKE STATUS (R6-B21, the S1-B2 fiber rows)

LANDED HERE, seam-free: the section datum `blockPairSection` (CONSTRUCTED,
both branches), the section law (the comap chain at one weight up), THE
FIBER ROW `blockPairCorrespondence_leftFiberFinset_one` (the load-bearing
S1-B2 kill — the singleton/empty fiber law at the constructed pair), the
two-line disjointness law, the lies-on-some-line law, the surjection
correspondence `blockProjQuotAt_comap_eq_ker`, the non-bottom image ideal,
the strict below-generic receipt, and the weight row (green re-export).

LANDED HERE, modulo ONE named seam: the coheight row and the line row, both
under `ProjectiveLinePrimePair` (the ℙ¹ prime-pair law), and BOTH assembly
feeds — `blockPairLetter_fold_supply_of_primePair` (the chart's `hT1`, the
M4 debt row at the finite-line weight-`1` chart) and
`blockPairLetter_liveCapacityChart_of_primePair` (the ternary
`LiveCapacityChart` row).  The seam is the height-one classification of the
point-prime lattice of `Proj (ProjectiveGrading 1)`; the corpus owns only
the closed-point instance (`no_intermediate_pointAt`, the elementary descent
at the principal ideal `(X₁)`).

No `sorry`, no new axioms, no `native_decide`; the CI lane owns the kernel
check. -/
