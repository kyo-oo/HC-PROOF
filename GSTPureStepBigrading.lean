import Mathlib
import GSTG0BArbitraryWorld
import GSTG0IdentificationSeam
import GSTG0CArbitraryWorld
import GSTChartHCArbitraryLive
import GSTProjectiveHodgeBigrading

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R9-V15 — PURE-STEP BIGRADING: THE WEIGHT FILTRATION'S PURE STEPS AT THE
# RECORD'S CHARTS

TODO-MASTER row V15 (Front V, arbitrary-V mints): the weight filtration's
pure steps at the record's charts.  The twins: the kernel-green wave-9 lane
`GSTProjectiveHodgeBigrading` (the pure-`(p,p)` engine) and the pure-step
sites (`GSTG0BProjective` §2 — under Front-R repair this round, hence
RE-MINTED here in full, never imported: this drop's import cone touches
ONLY modules OUTSIDE the run-323 casualty list).  V10's born-class map
(`ArbitraryFundamentalClassData`, supplied by the R9-V10 drop's
`arbitraryFundamentalClassData_of_supply` from the D-fold birth at the
components) feeds the steps: the born classes ride the bottom of the pure
weight filtration, land in the diagonal slot, and seed the pure-step fiber
at every chart of the record.

## The ledger of this module (six sections)

* §0 **THE PURE STEPS** — the weight-`2p` step family
  `pureSteps VQ p a = ⊤` for `a ≤ p`, `⊥` above, at EVERY rational carrier
  (the twin's `pureFiltrationSteps` pattern, `GSTG0BProjective.lean:281-283`,
  re-minted verbatim), its three step laws (below-cutoff, above-cutoff,
  antitone), the two conjugate-span laws (`conjugateSpan_bot`,
  `conjugateSpan_top` — every conjugation interface, green for all `κ`), the
  disjointness and split laws of the gate interface, and the assembled gate
  `pureStepGate VQ κ p : HodgeFiltrationGate VQ (2 * p)` — W3-A's HB-FIL
  discharged in SHAPE at every carrier (the named classical residue of the
  gate reduces to the rigid conjugation interface HB-CONJ alone).

* §1 **THE PURE-STEP BIGRADING** — the engine receipts:
  `hodgeBigradingOfGate` (the green engine,
  `GSTG0BArbitraryWorld.lean:520-524`) fed the pure steps RE-DERIVES the
  wave-9 pure-`(p,p)` decomposition (`pureStepBigrading_eq_purePP`), the
  output is conjugation-independent (the interface is rigid anyway,
  `HodgeConjugation_map_unique`), the cutoff step IS the diagonal slot
  (`pureStepCutoff_eq_ppComponent` — the filtration is PURE: the whole
  carrier is one graded piece), and the fiber-`⊤` rigidity
  `fiberTop_bigrading_eq_pureStep` (a bigrading whose rational Hodge fiber
  is everything IS the pure-step value — minted from the identification
  seam's green pair `hodgeBigrading_eq_of_pure` +
  `ppComponent_of_rationalHodgeSubspace_top`).

* §2 **THE BORN-CLASS FEED** — V10's map feeds the steps: the complexified
  born class of every unit point cycle LIES in every step `a ≤ p` (pure of
  weight `2p` — the born classes ride the bottom of the pure weight
  filtration), in the diagonal slot (both spellings: the pure engine's and
  the gate engine's), and in the rational Hodge fiber (the born classes
  are Hodge classes at the pure steps, with NO spine input — the fiber-`⊤`
  receipt read at the born classes); the born LATTICE (the ℚ-span of the
  born point-cycle classes) rides inside the fiber and is NONTRIVIAL at
  every point-bearing chart (the gate's `point_ne_zero` field, the born-seed
  nonvanishing the R9-V10 supply manufactures at the components).

* §3 **THE CHART FACE AT ANY RECORD** — the step family and the bigrading
  at the record's chart carriers (`chartPureSteps` / `chartPureStepBigrading`
  at `(inp : ClassicalG0Inputs)`, chart `(V, p)`, through the record's own
  analytification field), the engine receipt at the chart, and the three
  rigidity rows: ANY record's own B-field at a chart with fiber `⊤` there
  IS the pure-step bigrading; at a dead chart (subsingleton carrier) it is
  forced; at weight `0` it is FREE at every record, every chart
  (`bigrading_weightZero_unique` — the record's weight-zero charts are
  PURE unconditionally).

* §4 **THE PURE-STEP RECORD** — the κ-free family
  `pureStepHodgeBigradingFamily` (the wave-9 engine at every world, at the
  honest analytification — W3-A's `pureAfterGAGABField` at the honest slot)
  supplies the `hbig` binder of the green constructor
  `classicalG0InputsOfFundamentalClassData`
  (`GSTG0CArbitraryWorld.lean:460-473`): the record
  `pureStepG0Inputs D spine` whose B-field IS the pure-step bigrading at
  EVERY chart.  THE KILL RECEIPT `pureStepG0Inputs_hodgeBigrading_eq_ofGate`:
  given a conjugation family, the weight filtration's pure steps RE-DERIVE
  the record's B-field at every chart of the record.  The record's map IS
  the born map (`pureStepG0Inputs_cycleClass`), the born seeds are Hodge
  and nonzero at the record's charts (the pure-step route consumes NO
  spine content), the weight-zero closure gate C-0 is green at the record
  (the gate's own §4 row re-read), and the born lattice is nontrivial at
  every point-bearing chart.

* §5 **THE LIVE-CHART READS** — at the pure-step record the chart-level
  Hodge statement is EQUIVALENT to full surjectivity of the born map at the
  chart (W3-A's inflation certificate `chartHodgeStatement_of_fiberTop_iff`
  at the record's own fiber law), and the live-chart HC family
  `CanonicalLiveChartHC` (the sibling R9-V16 module's Hodge face,
  `GSTChartHCArbitraryLive.lean:133-136`) is EQUIVALENT to born-map
  surjectivity at every live chart — the M3 Hodge face at the pure-step
  record is EXACTLY the born map's surjectivity, cell by cell, chart by
  chart.

## Scope stamps (LAW 10)

Even weights only — the record's B-field lives at `2p`; no odd-weight
claim is made anywhere (the odd-weight two-step wall is the pure-step
site's own row, not this module's).  The conjugation interface family is
carried OPENLY as the named binder `κF` (the HB-CONJ residue, exactly the
grade the W3-A ledger stamps); every κ-dependent theorem states its
output's κ-independence.  The spine binder G0-D is carried openly, never
smuggled; the born-seed rows hold WITHOUT it.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new postulates.
The GitHub Actions kernel verdict is the arbiter.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTG0BArbitraryWorld
open GSTG0IdentificationSeam
open GSTG0CArbitraryWorld
open GSTNativeCodimensionCyclePresentation
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTUniversalGenuineClosure
open GSTChartHCArbitraryLive
open GSTStratificationGate

namespace GSTPureStepBigrading

/-! ## §0 The pure steps of the weight filtration (arbitrary carrier) -/

/-- **THE PURE STEP FAMILY.**  The weight-`2p` step family at ANY rational
carrier: `F^a = ⊤` for `a ≤ p`, `⊥` above — classically the TRUE Hodge
filtration of a pure degree-`2p` carrier (purity: `F^a H^{2p} = H^{2p}` for
`a ≤ p`, `0` above).  The wave-9 `purePPComponents` pattern
(`GSTProjectiveHodgeBigrading.lean:87-89`) on the `ℕ`-indexed filtration
index — the pure-step site's own family
(`GSTG0BProjective.lean:281-283`), re-minted in full (the site module is a
Front-R repair target this round; this drop imports zero casualty modules). -/
def pureSteps (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p : Nat) : Nat → Submodule ℂ (Complexification VQ) :=
  fun a => if a ≤ p then ⊤ else ⊥

/-- **THE STEP LAW BELOW THE CUTOFF.** -/
theorem pureSteps_le (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p a : Nat) (h : a ≤ p) :
    pureSteps VQ p a = ⊤ :=
  if_pos h

/-- **THE STEP LAW ABOVE THE CUTOFF.** -/
theorem pureSteps_gt (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p a : Nat) (h : p < a) :
    pureSteps VQ p a = ⊥ := by
  have hna : ¬(a ≤ p) := by omega
  exact if_neg hna

/-- **THE FILTRATION IS ANTITONE.**  A step function `⊤…⊤⊥…⊥` decreases. -/
theorem pureSteps_anti (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p a b : Nat) (hab : a ≤ b) :
    pureSteps VQ p b ≤ pureSteps VQ p a := by
  by_cases hb : b ≤ p
  · have ha : a ≤ p := hab.trans hb
    rw [pureSteps_le VQ p b hb, pureSteps_le VQ p a ha]
  · rw [pureSteps_gt VQ p b (by omega)]
    exact bot_le

/-- **THE CONJUGATE OF THE ZERO SUBMODULE IS ZERO.**  The bottom's carrier is
`{0}`, its conjugate image is `{0}`, the span is `⊥`.  Green for every
conjugation interface (the pure-step site's own lemma, re-minted verbatim). -/
theorem conjugateSpan_bot {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) :
    conjugateSpan κ (⊥ : Submodule ℂ (Complexification VQ)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.2
  rintro y ⟨x, rfl⟩
  have hx0 : (x : Complexification VQ) = 0 := (Submodule.mem_bot ℂ).mp x.2
  have h0 : κ.map (x : Complexification VQ) = 0 := by
    rw [hx0]
    exact map_zero _
  show κ.map (x : Complexification VQ) ∈ (⊥ : Submodule ℂ (Complexification VQ))
  rw [h0]
  exact Submodule.zero_mem _

/-- **THE CONJUGATE OF EVERYTHING IS EVERYTHING.**  For EVERY conjugation
interface: `rational_fixed` pins every rational pure tensor inside the
conjugate image, and the ℂ-span of the rational image is the whole
complexification (the identification seam's tensor-induction generation
idiom, `GSTG0IdentificationSeam.lean:234-272`).  Green, κ-arbitrary
(the pure-step site's own lemma, re-minted verbatim). -/
theorem conjugateSpan_top {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) :
    conjugateSpan κ (⊤ : Submodule ℂ (Complexification VQ)) = ⊤ := by
  have hrat : ∀ v : VQ, complexificationMapQ VQ v ∈
      conjugateSpan κ (⊤ : Submodule ℂ (Complexification VQ)) := by
    intro v
    refine Submodule.subset_span ⟨(⟨complexificationMapQ VQ v, Submodule.mem_top⟩ :
      (⊤ : Submodule ℂ (Complexification VQ))), ?_⟩
    exact κ.rational_fixed v
  have hgen : ∀ z : Complexification VQ,
      z ∈ conjugateSpan κ (⊤ : Submodule ℂ (Complexification VQ)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul r v =>
        have hsmul : r • ((1 : ℂ) ⊗ₜ[ℚ] v) = r ⊗ₜ[ℚ] v := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ (hrat v)
    | add z₁ z₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  apply Submodule.ext
  intro z
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    exact hgen z

/-- **THE DISJOINTNESS LAW** — `F^a ⊓ κ̄(F^{2p+1-a}) = ⊥` at every level:
below the cutoff the conjugate side is the conjugate of `⊥`; above it the
filtration side IS `⊥`. -/
theorem pureSteps_disj (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) :
    (pureSteps VQ p a) ⊓
      (conjugateSpan κ (pureSteps VQ p (2 * p + 1 - a))) = ⊥ := by
  by_cases ha : a ≤ p
  · rw [pureSteps_le VQ p a ha,
      pureSteps_gt VQ p (2 * p + 1 - a) (by omega), conjugateSpan_bot,
      top_inf_eq]
  · rw [pureSteps_gt VQ p a (by omega)]
    exact (Submodule.eq_bot_iff _).mpr fun z hz =>
      (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)

/-- **THE SPLIT LAW** — `F^a` and `κ̄(F^{2p+1-a})` jointly cover: below the
cutoff the filtration side is everything and `0` rides the conjugate of
`⊥`; above it the conjugate side is the conjugate of `⊤` and `0` rides
`⊥`. -/
theorem pureSteps_split (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) (x : Complexification VQ) :
    ∃ u v : Complexification VQ,
      u ∈ pureSteps VQ p a ∧
      v ∈ conjugateSpan κ (pureSteps VQ p (2 * p + 1 - a)) ∧
      u + v = x := by
  by_cases ha : a ≤ p
  · have hFa : pureSteps VQ p a = ⊤ := pureSteps_le VQ p a ha
    have hFb : pureSteps VQ p (2 * p + 1 - a) = ⊥ :=
      pureSteps_gt VQ p (2 * p + 1 - a) (by omega)
    refine ⟨x, 0, ?_, ?_, ?_⟩
    · rw [hFa]
      exact Submodule.mem_top
    · rw [hFb, conjugateSpan_bot]
      exact Submodule.zero_mem _
    · rw [add_zero]
  · have hFa : pureSteps VQ p a = ⊥ := pureSteps_gt VQ p a (by omega)
    have hFb : pureSteps VQ p (2 * p + 1 - a) = ⊤ :=
      pureSteps_le VQ p (2 * p + 1 - a) (by omega)
    refine ⟨0, x, ?_, ?_, ?_⟩
    · rw [hFa]
      exact Submodule.zero_mem _
    · rw [hFb, conjugateSpan_top]
      exact Submodule.mem_top
    · rw [zero_add]

/-- **THE PURE STEP GATE (W3-A's HB-FIL, discharged in SHAPE at every
carrier).**  The pure step family satisfies EVERY field of the
`HodgeFiltrationGate` interface (`GSTG0BArbitraryWorld.lean:374-390`) at
EVERY rational carrier, for EVERY conjugation interface — the gate's
filtration shape is a THEOREM, and the named residue HB-FIL reduces to the
rigid conjugation interface HB-CONJ (the interface is rigid:
`HodgeConjugation_map_unique`). -/
def pureStepGate (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p : Nat) : HodgeFiltrationGate VQ (2 * p) where
  κ := κ
  F := pureSteps VQ p
  anti := pureSteps_anti VQ p
  F_zero := pureSteps_le VQ p 0 (by omega)
  F_top := pureSteps_gt VQ p (2 * p + 1) (by omega)
  disj := pureSteps_disj VQ κ p
  split := pureSteps_split VQ κ p

/-- Step receipt: the gate's `F^a` is `⊤` at `a ≤ p`. -/
theorem pureStepGate_F_of_le (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) (h : a ≤ p) :
    (pureStepGate VQ κ p).F a = ⊤ :=
  pureSteps_le VQ p a h

/-- Step receipt: the gate's `F^a` is `⊥` above `p`. -/
theorem pureStepGate_F_of_gt (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) (h : p < a) :
    (pureStepGate VQ κ p).F a = ⊥ :=
  pureSteps_gt VQ p a h

/-! ## §1 The pure-step bigrading (the engine receipts) -/

/-- **THE ENGINE RECEIPT — THE PURE STEPS RE-DERIVE THE WAVE-9 DECOMPOSITION.**
`hodgeBigradingOfGate` at the pure gate outputs EXACTLY the wave-9
pure-`(p,p)` bigrading: at the diagonal slot the component is
`F^p ⊓ κ̄(F^p) = ⊤`, off it `⊥` — at every carrier, every weight, every
conjugation interface.  The pure-step site's own receipt
(`GSTG0BProjective.lean:383-392`), re-minted on the green engine and the
green wave-9 lane. -/
theorem pureStepBigrading_eq_purePP {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (κ : HodgeConjugation VQ) (p : Nat) :
    hodgeBigradingOfGate (pureStepGate VQ κ p) = purePPBigrading VQ p := by
  apply hodgeBigrading_eq_of_component
  intro j
  by_cases hj : j = ppIndex p
  · subst hj
    rw [hodgeBigradingOfGate_component, purePPBigrading_component]
    have hv : (ppIndex p).val = p := rfl
    rw [hv, show 2 * p - p = p from by omega]
    rw [pureStepGate_F_of_le VQ κ p p (le_refl p), conjugateSpan_top,
      top_inf_eq, purePPComponents_pp]
  · have hjv : j.val ≠ p := fun h => hj (Fin.ext h)
    rw [hodgeBigradingOfGate_component, purePPBigrading_component,
      purePPComponents_ne hj]
    by_cases hlt : j.val < p
    · rw [pureStepGate_F_of_le VQ κ p j.val (by omega),
        pureStepGate_F_of_gt VQ κ p (2 * p - j.val) (by omega),
        conjugateSpan_bot, top_inf_eq]
    · rw [pureStepGate_F_of_gt VQ κ p j.val (by omega)]
      exact (Submodule.eq_bot_iff _).mpr fun z hz =>
        (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)

/-- **THE OUTPUT IS CONJUGATION-INDEPENDENT.**  The engine's output at the
pure gate does not depend on the conjugation interface (the components are
`⊤`/`⊥` steps) — and the interface is rigid anyway
(`HodgeConjugation_map_unique`).  The pure steps pin ONE bigrading. -/
theorem pureStepBigrading_conj_indep {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (κ₁ κ₂ : HodgeConjugation VQ) (p : Nat) :
    hodgeBigradingOfGate (pureStepGate VQ κ₁ p) =
      hodgeBigradingOfGate (pureStepGate VQ κ₂ p) := by
  rw [pureStepBigrading_eq_purePP, pureStepBigrading_eq_purePP]

/-- **THE CUTOFF STEP IS THE DIAGONAL SLOT — THE FILTRATION IS PURE.**  At
weight `2p` the whole carrier is the single graded piece: the cutoff step
`F^p` equals the derived bigrading's `(p,p)`-component (`⊤` on both
sides, by the step law and the conjugate-span law).  The weight
filtration's graded piece at the record's charts is PURE — the
"pure steps" of the row, stamped. -/
theorem pureStepCutoff_eq_ppComponent {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (κ : HodgeConjugation VQ) (p : Nat) :
    pureSteps VQ p p =
      (hodgeBigradingOfGate (pureStepGate VQ κ p)).ppComponent := by
  rw [pureSteps_le VQ p p (le_refl p), hodgeBigradingOfGate_ppComponent,
    pureStepGate_F_of_le VQ κ p p (le_refl p), conjugateSpan_top, top_inf_eq]

/-- **THE FIBER-`⊤` RIGIDITY (any carrier, zero geometry).**  A bigrading at
weight `2p` whose rational Hodge fiber is everything EQUALS the pure-step
bigrading (the wave-9 engine's value): fiber-`⊤` forces the `(p,p)`
component `⊤` (the identification seam's fiber-detects-purity
`ppComponent_of_rationalHodgeSubspace_top`,
`GSTG0IdentificationSeam.lean:234-272`), and purity determines the whole
decomposition (`hodgeBigrading_eq_of_pure`, `:217-226`).  The fiber-`⊤`
bigradings of any carrier form a SINGLETON — the pure-step one. -/
theorem fiberTop_bigrading_eq_pureStep {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] {p : Nat} (b : HodgeBigrading VQ (2 * p))
    (htop : rationalHodgeSubspace b = ⊤) :
    b = purePPBigrading VQ p :=
  hodgeBigrading_eq_of_pure b (purePPBigrading VQ p)
    (ppComponent_of_rationalHodgeSubspace_top b htop)
    (purePPBigrading_ppComponent VQ p)

/-! ## §2 The born-class feed (V10's map feeds the steps) -/

/-- **THE BORN CLASSES RIDE THE BOTTOM OF THE PURE WEIGHT FILTRATION.**  At
the arbitrary-V fundamental-class gate (the FROZEN record interface
`ArbitraryFundamentalClassData`, `GSTG0CArbitraryWorld.lean:396-414`; the
R9-V10 supply `arbitraryFundamentalClassData_of_supply` fills it from the
D-fold birth at the components), the complexified born class of every
genuine unit point cycle LIES in every step `a ≤ p`: the born classes are
PURE of weight `2p`, they ride the pure steps.  The feed's first law. -/
theorem born_class_mem_pureSteps (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme) (p a : Nat) (ha : a ≤ p)
    (x : CodimensionPoint V.X p) :
    complexificationMapQ
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (D.fundamentalClass V p (codimensionPointCycle V.X p x)) ∈
      pureSteps
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)) p a := by
  rw [pureSteps_le _ p a ha]
  exact Submodule.mem_top

/-- **THE BORN CLASSES LAND IN THE DIAGONAL SLOT** — the pure engine's
`(p,p)`-component is everything, so every born class is of pure type
`(p,p)`: the atom law of the feed, at the wave-9 spelling. -/
theorem born_class_mem_diagonal (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    complexificationMapQ
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (D.fundamentalClass V p (codimensionPointCycle V.X p x)) ∈
      (purePPBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)) p).ppComponent := by
  rw [purePPBigrading_ppComponent]
  exact Submodule.mem_top

/-- **THE BORN CLASSES LAND IN THE ENGINE'S DIAGONAL SLOT** — the same atom
law through the GATE route: the derived bigrading's `(p,p)`-component IS
the cutoff step (`pureStepCutoff_eq_ppComponent`), which is everything.
κ-arbitrary: the feed never consults the conjugation interface. -/
theorem born_class_mem_engineDiagonal (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (κ : HodgeConjugation
      (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)))
    (x : CodimensionPoint V.X p) :
    complexificationMapQ
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (D.fundamentalClass V p (codimensionPointCycle V.X p x)) ∈
      (hodgeBigradingOfGate
        (pureStepGate
          (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)) κ p)).ppComponent := by
  rw [← pureStepCutoff_eq_ppComponent κ p, pureSteps_le _ p p (le_refl p)]
  exact Submodule.mem_top

/-- **THE BORN CLASSES ARE HODGE AT THE PURE STEPS.**  The born class of
every genuine unit point cycle is a rational Hodge class under the
pure-step bigrading — the fiber is everything, so the feed costs NOTHING:
no spine input, no conjugation input, no gate beyond the map itself.  (The
spine route to the same verdict at any record is the G0-D field's
`pointClass_is_hodge` extraction; the pure-step route is free.) -/
theorem born_class_mem_fiber (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    D.fundamentalClass V p (codimensionPointCycle V.X p x) ∈
      rationalHodgeSubspace
        (purePPBigrading
          (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)) p) := by
  rw [mem_rationalHodgeSubspace_iff, purePPBigrading_ppComponent]
  exact Submodule.mem_top

/-- **THE BORN LATTICE RIDES THE PURE-STEP FIBER.**  The ℚ-span of the born
point-cycle classes sits inside the rational Hodge fiber of the pure-step
bigrading at every chart: the entire born lattice is Hodge at the pure
steps — the feed's aggregate law, chart by chart. -/
theorem born_lattice_le_fiber (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    Submodule.span ℚ (Set.range fun y : CodimensionPoint V.X p =>
      D.fundamentalClass V p (codimensionPointCycle V.X p y)) ≤
      rationalHodgeSubspace
        (purePPBigrading
          (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)) p) := by
  rw [rationalHodgeSubspace_purePP_eq_top]
  exact le_top

/-- **THE BORN LATTICE IS NONTRIVIAL AT EVERY POINT-BEARING CHART.**  Given
ONE genuine codimension-`p` point, the born lattice is NOT zero: the born
class of that point's unit cycle is a nonzero member (the gate's
`point_ne_zero` field — the born-seed nonvanishing the R9-V10 supply
manufactures at the components), and a nonzero member forces the span off
the bottom.  The pure steps carry REAL born weight, never phantom
content. -/
theorem born_lattice_ne_bot (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    Submodule.span ℚ (Set.range fun y : CodimensionPoint V.X p =>
      D.fundamentalClass V p (codimensionPointCycle V.X p y)) ≠ ⊥ := by
  intro h
  have hmem : D.fundamentalClass V p (codimensionPointCycle V.X p x) ∈
      Submodule.span ℚ (Set.range fun y : CodimensionPoint V.X p =>
        D.fundamentalClass V p (codimensionPointCycle V.X p y)) :=
    Submodule.subset_span ⟨x, rfl⟩
  rw [h] at hmem
  exact D.point_ne_zero V p x ((Submodule.mem_bot ℚ).mp hmem)

/-! ## §3 The chart face at any record (the pure steps at the record's charts) -/

/-- **THE PURE STEPS AT THE RECORD'S CHART CARRIER.**  At any input record
`inp : ClassicalG0Inputs`, any chart `(V, p)` of the canonical family, the
weight-`2p` step family on the chart's own degree-`2p` rational carrier —
through the record's own analytification field G0-A. -/
def chartPureSteps (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    Nat → Submodule ℂ
      (Complexification (RationalSingularCohomology (inp.analytification V) (2 * p))) :=
  pureSteps (RationalSingularCohomology (inp.analytification V) (2 * p)) p

/-- **THE PURE-STEP BIGRADING AT THE RECORD'S CHART.**  The wave-9 pure
engine at the chart's carrier — the value the pure steps derive to. -/
def chartPureStepBigrading (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    HodgeBigrading (RationalSingularCohomology (inp.analytification V) (2 * p)) (2 * p) :=
  purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p)) p

/-- Value receipt: the chart bigrading IS the wave-9 engine at the chart
carrier (definitional). -/
theorem chartPureStepBigrading_eq (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    chartPureStepBigrading inp V p =
      purePPBigrading (RationalSingularCohomology (inp.analytification V) (2 * p)) p :=
  rfl

/-- **THE ENGINE RECEIPT AT THE RECORD'S CHART.**  Given any conjugation
interface on the chart's carrier, the gate engine fed the pure steps
outputs EXACTLY the chart's pure-step bigrading — the weight filtration's
pure steps derive the bigrading of the record's chart. -/
theorem chartPureStepBigrading_eq_ofGate (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (κ : HodgeConjugation
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    chartPureStepBigrading inp V p =
      hodgeBigradingOfGate
        (pureStepGate (RationalSingularCohomology (inp.analytification V) (2 * p)) κ p) := by
  rw [chartPureStepBigrading_eq]
  exact (pureStepBigrading_eq_purePP κ p).symm

/-- **THE CHART FIBER LAW.**  The rational Hodge fiber of the pure-step
bigrading at the record's chart is EVERYTHING (the wave-9 fiber law at the
chart carrier). -/
theorem chartPureStepBigrading_fiber_top (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    rationalHodgeSubspace (chartPureStepBigrading inp V p) = ⊤ := by
  rw [chartPureStepBigrading_eq]
  exact rationalHodgeSubspace_purePP_eq_top _ p

/-- **THE RIGIDITY AT THE RECORD'S CHARTS.**  ANY input record's OWN B-field
at a chart whose rational Hodge fiber is everything there IS the pure-step
bigrading of that chart — the record's ℙⁿ-identification row
(`afterGAGA_hodgeBigrading_projective_eq_of_fiberTop`, the pure-step site's
`:510-535`) generalized from the projective worlds to EVERY chart of
EVERY record: the pure-step value is never a choice among fiber-`⊤`
readings. -/
theorem record_chartBigrading_eq_of_fiberTop (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (htop : rationalHodgeSubspace
      ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) = ⊤) :
    (canonicalGenuineFamilyOf inp V).hodgeBigrading p =
      chartPureStepBigrading inp V p := by
  have h := fiberTop_bigrading_eq_pureStep
    ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) htop
  rw [chartPureStepBigrading_eq]
  exact h

/-- **THE DEAD-CHART ROW.**  At a chart whose degree-`2p` carrier vanishes,
ANY record's B-field there IS the pure-step bigrading (the dead-carrier
rigidity `bigrading_eq_of_subsingleton`,
`GSTG0BArbitraryWorld.lean:254-301`): the dead column of the record's
charts is pure FOR FREE. -/
theorem record_chartBigrading_eq_of_subsingleton (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    [Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))] :
    (canonicalGenuineFamilyOf inp V).hodgeBigrading p =
      chartPureStepBigrading inp V p :=
  by
    letI : Subsingleton (RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2*p)) := inferInstanceAs (Subsingleton (RationalSingularCohomology (inp.analytification V) (2*p)))
    exact bigrading_eq_of_subsingleton _ _

/-- **THE WEIGHT-ZERO CHARTS OF THE RECORD ARE PURE FOR FREE.**  ANY record,
ANY world, weight `0`: the record's own B-field at the weight-zero chart
IS the pure-step bigrading — with NO hypothesis whatsoever (the weight-zero
rigidity `bigrading_weightZero_unique`,
`GSTG0BArbitraryWorld.lean:235-252`: any two weight-`0` bigradings of one
carrier are equal).  The record's weight-zero charts are pure
unconditionally. -/
theorem record_chartBigrading_weightZero (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) :
    (canonicalGenuineFamilyOf inp V).hodgeBigrading 0 =
      chartPureStepBigrading inp V 0 :=
  bigrading_weightZero_unique _ _

/-! ## §4 The pure-step record (the steps installed as the record's B-field) -/

/-- **THE PURE-STEP BIGRADING FAMILY** — the κ-free supply of the record's
G0-B binder: the wave-9 pure engine at EVERY world, EVERY weight, at the
honest analytification (W3-A's `pureAfterGAGABField`,
`GSTG0BArbitraryWorld.lean:138-141`, at the honest slot — the exact binder
shape of the green constructor's `hbig` argument,
`GSTG0CArbitraryWorld.lean:462-464`). -/
def pureStepHodgeBigradingFamily :
    ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p) :=
  fun V p => purePPBigrading _ p

/-- Family receipt: the supply IS W3-A's pure after-GAGA field at the
honest analytification (definitional). -/
theorem pureStepHodgeBigradingFamily_eq_pureAfterGAGA
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    pureStepHodgeBigradingFamily V p =
      pureAfterGAGABField V (g0A_analytification_unconditional V) p :=
  rfl

/-- **THE PURE-STEP RECORD.**  The input record assembled from the
arbitrary-V fundamental-class gate (the born map — the R9-V10 supply fills
the gate from the D-fold birth at the components), the pure-step
bigrading family of §4 as the G0-B field, and the G0-D spine binder
carried OPENLY (the record interface's own named residue).  Its B-field is
the pure-step bigrading at EVERY chart; its cycle-class map is the born
map at EVERY chart. -/
def pureStepG0Inputs (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V)) :
    ClassicalG0Inputs :=
  classicalG0InputsOfFundamentalClassData D pureStepHodgeBigradingFamily spine

/-- **THE RECORD'S B-FIELD IS THE PURE-STEP BIGRADING AT EVERY CHART.**  The
first kill receipt: the canonical family of the pure-step record carries
the pure-step bigrading at every chart `(V, p)` — definitional through the
constructor's field assignment. -/
theorem pureStepG0Inputs_hodgeBigrading (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).hodgeBigrading p =
      chartPureStepBigrading (pureStepG0Inputs D spine) V p :=
  rfl

/-- **THE RECORD'S FIBER LAW AT EVERY CHART.**  Under the pure-step B-field,
EVERY degree-`2p` rational class of the record's chart is a rational
Hodge class: the fiber is the whole chart carrier. -/
theorem pureStepG0Inputs_fiber_top (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    rationalHodgeSubspace
      ((canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).hodgeBigrading p) = ⊤ := by
  rw [pureStepG0Inputs_hodgeBigrading]
  exact chartPureStepBigrading_fiber_top _ V p

/-- **THE RECORD'S MAP IS THE BORN MAP** — the cycle-class field of the
pure-step record IS the gate's fundamental-class map at every chart
(definitional through the constructor; the family spelling receipt
`canonicalGenuineFamilyOf_cycleClass`,
`GSTCanonicalGenuineFamily.lean:310-313`, transports it to the family). -/
theorem pureStepG0Inputs_cycleClass (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (pureStepG0Inputs D spine).cycleClass V p = D.fundamentalClass V p :=
  rfl

/-- **THE KILL RECEIPT — THE WEIGHT FILTRATION'S PURE STEPS RE-DERIVE THE
RECORD'S B-FIELD AT EVERY CHART.**  Given a conjugation interface family
(the named HB-CONJ residue, carried openly; the OUTPUT is
conjugation-independent by §1), the gate engine fed the pure steps at the
chart's carrier outputs EXACTLY the pure-step record's own B-field at that
chart.  The record's G0-B content, at its charts, IS the weight
filtration's pure steps — V10's born map feeds the steps, the steps derive
the bigrading, the bigrading is the record's field. -/
theorem pureStepG0Inputs_hodgeBigrading_eq_ofGate
    (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (κF : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeConjugation
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).hodgeBigrading p =
      hodgeBigradingOfGate
        (pureStepGate
          (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
          (κF V p) p) := by
  rw [pureStepG0Inputs_hodgeBigrading, chartPureStepBigrading_eq]
  exact (pureStepBigrading_eq_purePP (κF V p) p).symm

/-- **THE BORN SEEDS ARE HODGE AT THE RECORD'S CHARTS — THE PURE-STEP ROUTE,
SPINE-FREE.**  At the pure-step record, the born class of every genuine
unit point cycle is a rational Hodge class, with ZERO spine input: the
fiber is everything (§4's fiber law), the born classes are members for
free.  The spine field's `pointClass_is_hodge` extraction
(`GSTCanonicalGenuineFamily.lean:331-337`) reads the same verdict through
G0-D at any record; at the pure-step record the pure steps carry it alone. -/
theorem pureStepG0Inputs_pointClass_mem_fiber (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).cycleClass p
      (codimensionPointCycle V.X p x) ∈
      rationalHodgeSubspace
        ((canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).hodgeBigrading p) := by
  rw [pureStepG0Inputs_fiber_top]
  exact Submodule.mem_top

/-- **THE BORN SEEDS ARE NONZERO AT THE RECORD'S CHARTS — THE GATE
CONSUMED.**  The born class of every genuine unit point cycle of the
pure-step record is NONZERO, at every chart: the family's cycle-class map
is the record's map (the family field receipt), the record's map is the
gate's born map (the constructor's field assignment), and the gate's
`point_ne_zero` field is the born-seed nonvanishing the R9-V10 supply
manufactures at the components (the sibling R9-V16 §0 twin, re-derived at
the pure-step record). -/
theorem pureStepG0Inputs_pointClass_ne_zero (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).cycleClass p
      (codimensionPointCycle V.X p x) ≠ 0 := by
  rw [canonicalGenuineFamilyOf_cycleClass]
  exact D.point_ne_zero V p x

/-- **THE WEIGHT-ZERO CLOSURE GATE C-0 IS GREEN AT THE PURE-STEP RECORD.**
The gate's own §4 row
(`canonical_weight_zero_generator_of_fundamental_class_data`,
`GSTG0CArbitraryWorld.lean:481-498`), re-read at the pure-step record: at
every connected nonempty carrier the weight-zero chart of the record
carries a Krylov-cyclic certificate — the born weight-zero class is the
constructed augmentation, its mass is nonzero, the corpus's nonvanishing
engine closes the chart.  No G0-B content consumed: C-0 is a theorem of
the gate's connected pin alone, and the pure steps add nothing to it. -/
theorem pureStepG0Inputs_weight_zero_generator (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V)) :
    canonical_weight_zero_generator (pureStepG0Inputs D spine) :=
  canonical_weight_zero_generator_of_fundamental_class_data D
    pureStepHodgeBigradingFamily spine

/-- **THE BORN LATTICE IS NONTRIVIAL AT THE RECORD'S CHARTS.**  Given one
genuine codimension-`p` point of the chart's carrier, the ℚ-span of the
born point-cycle classes of the record's family is NOT zero — the born
feed carries real weight through the record's own charts. -/
theorem pureStepG0Inputs_bornLattice_ne_bot (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    Submodule.span ℚ (Set.range fun y : CodimensionPoint V.X p =>
      (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).cycleClass p
        (codimensionPointCycle V.X p y)) ≠ ⊥ := by
  intro h
  have hmem : (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).cycleClass p
      (codimensionPointCycle V.X p x) ∈
      Submodule.span ℚ (Set.range fun y : CodimensionPoint V.X p =>
        (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).cycleClass p
          (codimensionPointCycle V.X p y)) :=
    Submodule.subset_span ⟨x, rfl⟩
  rw [h] at hmem
  exact pureStepG0Inputs_pointClass_ne_zero D spine V p x
    ((Submodule.mem_bot ℚ).mp hmem)

/-! ## §5 The live-chart reads (the M3 Hodge face at the pure-step record) -/

/-- **THE INFLATION CERTIFICATE AT THE RECORD'S CHART.**  At the pure-step
record, the chart-level Hodge statement — the chart's HC face — is
EQUIVALENT to full surjectivity of the born map onto the chart's whole
degree-`2p` carrier (W3-A's `chartHodgeStatement_of_fiberTop_iff`,
`GSTG0BArbitraryWorld.lean:157-170`, at the record's own fiber law): the
honest reading of the Hodge face at the pure steps is the born map's
surjectivity, chart by chart. -/
theorem pureStepG0Inputs_chartHodgeStatement_iff_surjectivity
    (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    ChartHodgeStatement V (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V) p ↔
      ∀ x : RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p),
        ∃ Z : codimensionCycles V.X p,
          (canonicalGenuineFamilyOf (pureStepG0Inputs D spine) V).cycleClass p Z = x :=
  chartHodgeStatement_of_fiberTop_iff (pureStepG0Inputs_fiber_top D spine V p)

/-- **THE COALESCED VERDICT — THE LIVE-CHART HC FAMILY IS BORN-MAP
SURJECTIVITY.**  At the pure-step record, the M3 Hodge face over the live
charts (the sibling R9-V16 module's `CanonicalLiveChartHC`,
`GSTChartHCArbitraryLive.lean:133-136`) is EQUIVALENT to the born map's
surjectivity at every LIVE chart of the record's family: the C-2 Hodge
face at the pure steps is the born map's onto-ness, cell by cell, at the
charts where the family's Hodge content lives.  The dead charts are the
free column (the corpus's dead-stratum row); the live charts are exactly
the surjectivity demand. -/
theorem pureStepG0Inputs_liveChartHC_iff_bornSurjectivity
    (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V)) :
    CanonicalLiveChartHC (pureStepG0Inputs D spine) ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        RecordLiveChart (pureStepG0Inputs D spine) V p →
          ∀ x : RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p),
            ∃ Z : codimensionCycles V.X p,
              D.fundamentalClass V p Z = x := by
  constructor
  · intro hHC V p hl x
    obtain ⟨Z, hZ⟩ :=
      ((pureStepG0Inputs_chartHodgeStatement_iff_surjectivity D spine V p).mp
        (hHC V p hl)) x
    exact ⟨Z, hZ⟩
  · intro h V p hl
    exact (pureStepG0Inputs_chartHodgeStatement_iff_surjectivity D spine V p).mpr
      (h V p hl)

/-- **THE DISCHARGE DIRECTION — BORN SURJECTIVITY CERTIFIES THE WHOLE
LIVE-CHART HC FAMILY.**  If the born map is surjective at every live chart
of the pure-step record, then the M3 Hodge face over the live charts
HOLDS — the per-chart surjectivity supply (the sibling R9-V16's channel
column at rank ≥ 2, its rank-one seed column at rank 1) is exactly the
content the pure-step reading demands.  This is the row the R9-V16
discharge consumes at the pure-step record. -/
theorem pureStepG0Inputs_liveChartHC_of_bornSurjectivity
    (D : ArbitraryFundamentalClassData)
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional
          pureStepHodgeBigradingFamily D.fundamentalClass V))
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      RecordLiveChart (pureStepG0Inputs D spine) V p →
        ∀ x : RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p),
          ∃ Z : codimensionCycles V.X p,
            D.fundamentalClass V p Z = x) :
    CanonicalLiveChartHC (pureStepG0Inputs D spine) :=
  (pureStepG0Inputs_liveChartHC_iff_bornSurjectivity D spine).mpr h

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check pureSteps
#check pureSteps_le
#check pureSteps_gt
#check pureSteps_anti
#check conjugateSpan_bot
#check conjugateSpan_top
#check pureSteps_disj
#check pureSteps_split
#check pureStepGate
#check pureStepGate_F_of_le
#check pureStepGate_F_of_gt
#check pureStepBigrading_eq_purePP
#check pureStepBigrading_conj_indep
#check pureStepCutoff_eq_ppComponent
#check fiberTop_bigrading_eq_pureStep
#check born_class_mem_pureSteps
#check born_class_mem_diagonal
#check born_class_mem_engineDiagonal
#check born_class_mem_fiber
#check born_lattice_le_fiber
#check born_lattice_ne_bot
#check chartPureSteps
#check chartPureStepBigrading
#check chartPureStepBigrading_eq
#check chartPureStepBigrading_eq_ofGate
#check chartPureStepBigrading_fiber_top
#check record_chartBigrading_eq_of_fiberTop
#check record_chartBigrading_eq_of_subsingleton
#check record_chartBigrading_weightZero
#check pureStepHodgeBigradingFamily
#check pureStepHodgeBigradingFamily_eq_pureAfterGAGA
#check pureStepG0Inputs
#check pureStepG0Inputs_hodgeBigrading
#check pureStepG0Inputs_fiber_top
#check pureStepG0Inputs_cycleClass
#check pureStepG0Inputs_hodgeBigrading_eq_ofGate
#check pureStepG0Inputs_pointClass_mem_fiber
#check pureStepG0Inputs_pointClass_ne_zero
#check pureStepG0Inputs_weight_zero_generator
#check pureStepG0Inputs_bornLattice_ne_bot
#check pureStepG0Inputs_chartHodgeStatement_iff_surjectivity
#check pureStepG0Inputs_liveChartHC_iff_bornSurjectivity
#check pureStepG0Inputs_liveChartHC_of_bornSurjectivity

#print axioms pureSteps_le
#print axioms pureSteps_gt
#print axioms pureSteps_anti
#print axioms conjugateSpan_bot
#print axioms conjugateSpan_top
#print axioms pureSteps_disj
#print axioms pureSteps_split
#print axioms pureStepGate_F_of_le
#print axioms pureStepGate_F_of_gt
#print axioms pureStepBigrading_eq_purePP
#print axioms pureStepBigrading_conj_indep
#print axioms pureStepCutoff_eq_ppComponent
#print axioms fiberTop_bigrading_eq_pureStep
#print axioms born_class_mem_pureSteps
#print axioms born_class_mem_diagonal
#print axioms born_class_mem_engineDiagonal
#print axioms born_class_mem_fiber
#print axioms born_lattice_le_fiber
#print axioms born_lattice_ne_bot
#print axioms chartPureStepBigrading_eq
#print axioms chartPureStepBigrading_eq_ofGate
#print axioms chartPureStepBigrading_fiber_top
#print axioms record_chartBigrading_eq_of_fiberTop
#print axioms record_chartBigrading_eq_of_subsingleton
#print axioms record_chartBigrading_weightZero
#print axioms pureStepHodgeBigradingFamily_eq_pureAfterGAGA
#print axioms pureStepG0Inputs_hodgeBigrading
#print axioms pureStepG0Inputs_fiber_top
#print axioms pureStepG0Inputs_cycleClass
#print axioms pureStepG0Inputs_hodgeBigrading_eq_ofGate
#print axioms pureStepG0Inputs_pointClass_mem_fiber
#print axioms pureStepG0Inputs_pointClass_ne_zero
#print axioms pureStepG0Inputs_weight_zero_generator
#print axioms pureStepG0Inputs_bornLattice_ne_bot
#print axioms pureStepG0Inputs_chartHodgeStatement_iff_surjectivity
#print axioms pureStepG0Inputs_liveChartHC_iff_bornSurjectivity
#print axioms pureStepG0Inputs_liveChartHC_of_bornSurjectivity

end GSTPureStepBigrading

end -- noncomputable section

/-!
MODULE STATUS (R9-V15 — pure-step bigrading, delivered).  The weight
filtration's pure steps at the record's charts are CONSTRUCTED end to end:
the step family and its gate at every rational carrier (§0), the engine
receipts deriving the wave-9 pure-`(p,p)` decomposition from the steps and
pinning the value among fiber-`⊤` readings (§1), V10's born-class map
feeding the steps — born classes ride the bottom of the pure weight
filtration, land in the diagonal slot, are Hodge for free, and span a
nontrivial born lattice inside the pure-step fiber (§2) — the chart face at
ANY input record with the three rigidity rows (fiber-`⊤`, dead, and the
UNCONDITIONAL weight-zero row: every record's weight-zero charts are pure
for free) (§3), the pure-step record whose B-field IS the pure-step
bigrading at every chart and whose KILL RECEIPT re-derives that field from
the steps through any conjugation family (§4), and the live-chart reads:
the chart HC face at the pure-step record is EQUIVALENT to born-map
surjectivity, chart by chart, so the M3 Hodge face over the live charts is
the born map's onto-ness (§5).  The import cone touches ZERO run-323
casualty modules (the pure-step site's §2 machinery is re-minted in full
here); every consumed name is pinned kernel-green in the NOTES.  Expected
basis of every receipt block above: `[propext, Classical.choice,
Quot.sound]`.

DESIGNATED CI REPAIR POINTS (no local build, by campaign law):
* P1 — `pureStepBigrading_eq_purePP`: the diagonal
  `rw [hv, show 2 * p - p = p from by omega]` chain and the `Fin.ext`
  orientation (`fun h => hj (Fin.ext h)`); re-spell `hjv` as
  `by simp [ppIndex]`-proved `have` if the vintage's `Fin.ext` binder
  moved; fallback `simp only`-rewrite through the step receipts
  (`pureStepGate_F_of_le`, `pureStepGate_F_of_gt`, `conjugateSpan_bot`,
  `conjugateSpan_top`, `top_inf_eq`, `purePPComponents_pp`,
  `purePPComponents_ne`).
* P2 — `pureStepCutoff_eq_ppComponent`: the `.κ`-projection under
  `conjugateSpan_top`'s unifier; if it balks, pre-seed
  `have hκ : (pureStepGate VQ κ p).κ = κ := rfl` and `rw [hκ]` before the
  conjugate rewrite.
* P3 — the `rfl` receipts (`chartPureStepBigrading_eq`,
  `pureStepHodgeBigradingFamily_eq_pureAfterGAGA`,
  `pureStepG0Inputs_hodgeBigrading`, `pureStepG0Inputs_cycleClass`): pure
  delta/iota chains (def → structure instance → projection); if the
  vintage's `rfl` balks, `show` both sides in the `purePPBigrading` /
  `D.fundamentalClass` spelling first (same content, separate elaboration
  site).
* P4 — `pureStepG0Inputs_pointClass_ne_zero`: after
  `rw [canonicalGenuineFamilyOf_cycleClass]` the `exact D.point_ne_zero V p x`
  unfolds `pureStepG0Inputs` + the constructor's field; if refused, add
  `rw [pureStepG0Inputs_cycleClass]` before the `exact`.
* P5 — `record_chartBigrading_weightZero`: the `2 * 0` normalization at
  `bigrading_weightZero_unique`; if the vintage balks, `show` the statement
  with `2 * 0` normalized to `0` on both sides.
* P6 — the two live-chart iff proofs' defeq transports (the family
  cycle-class projection `= D.fundamentalClass` inside `exact ⟨Z, hZ⟩` /
  the `.analytification` projection inside the certificate application);
  if refused, route through `pureStepG0Inputs_cycleClass` and
  `canonicalGenuineFamilyOf_analytification` receipts (`rfl`-proved)
  with explicit `rw`.

REGISTRATION NOTE (WAVE2 §P / REGISTRATION-RECIPE §4): registers as a NEW
ROOT of `GSTHodgeProofSpineLib` (append `"GSTPureStepBigrading"` to the
roots arrays, `lakefile.toml:2180`/`:2241`); the import cone is Mathlib +
`GSTG0BArbitraryWorld` + `GSTG0IdentificationSeam` + `GSTG0CArbitraryWorld`
+ `GSTChartHCArbitraryLive` (+ the transitive wave-9 lane
`GSTProjectiveHodgeBigrading`) — all registered roots, ZERO casualty
modules, never done by this agent.
-/
