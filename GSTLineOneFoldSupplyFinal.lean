/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R6-B22 — hT1, THE lineOne_fold_supply STRIKE: THE COMPOSED-CORRECTION ROUTE

THE TARGET (GSTFiniteLineCapacityChart.lean:374-381, FROZEN, verbatim):

    theorem lineOne_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
        successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
                (lineDatum M ω) 1 // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))

THE KILL (this module, the composition-strike route, BOSS wave-26 order):

  fold = shift-letter sum + the composed correction.
  `fold_eq_sum_shiftLetter` (GSTFiniteLineShiftSupply.lean:184 — the landed
  weight-0 twin's own decomposition, weight-agnostic, riding verbatim at
  weight 1) splits the fold into the matrix units `E_{j+1,j}`, and EACH
  shift letter is the COMPOSED CORRECTION

      E_{j+1,j}  =  E_{j+1,j+1} ∘ ρ^{M-1}

  (§4.3 of GSTFiniteLineShiftSupply.lean:620-636 — "ONE diagonal block-pair
  letter per index plus the already-certified rotation letters would put
  the fold in the composed supply span"), here realized at ALL depths
  through W5-I's word machinery: the diagonal block-pair letter `E_{c,c}`
  (the landed W1-C `blockPairLetter` at the legs `(c, c)`, with the
  diagonal twin `blockPairDiagLetter_hodgeOperator_eq` of the CI-green
  off-diagonal equation `blockPairLetter_hodgeOperator_eq`
  (GSTBlockPairLetterOperator.lean:208-262) proved here) composed with the
  word of `M-1` copies of the CERTIFIED rotation letter
  `finiteLineCycleLetterOne M (finiteLinePointsGate M) ω`
  (GSTFiniteLineCycleCorrespondence.lean:87 — gate discharged at
  `finiteLinePointsGate M`, GSTFiniteLinePointsGateDischarge.lean:172), so

      shiftLetter (lineOneBasis M ω hω) j
        = hodgeLetterWord [D_{j+1}, ρ, …, ρ]   (M-1 rotation letters)

  sits in W5-I's `WordSupplySpan`
  (GSTCompositionDFoldGeneralization.lean:468), the all-depth composition
  span — the fiber trace of the realized composed operator (the
  `CycleClassOperatorPair` words of W5-I §2: `hodgeLetterWord` IS the
  Hodge-fiber read of `composedWord`; the pairing-level receipt
  `diagLetterWord_pair_cohomologyOperator` and the ambient iterate
  `lineRotationLetter_cohomologyOperator_rotPow_lineOneClass` land the
  cohomological face).

THE ROTATION AT THE CHART: the certified letter is carried to the chart
datum `lineDatum M ω` (the wave-17 reducible-datum law: `lineDatum`
inlines the honest data's own structure instance at the unconditional
analytification, and `finiteLineAnalytificationUnconditional M =
finiteLineAnalytificationOfGate M (finiteLinePointsGate M)` by its own
definition — delta + structure eta + proof irrelevance; the kill-shot
`show … from` idiom of GSTFiniteLinePointsGateDischarge.lean:206-217), and
its Hodge compatibility at the chart is PROVED here from the weight-one
span receipt `lineOneFiber_eq_span` (GSTFiniteLineChartBasis.lean:208)
plus the rotation receipt `finiteLineCycleLetterOne_rotate`: the operator
permutes the spanning point-class family, so it preserves the span.

THE CONVERSION (the seam, CHECKED and carried OPENLY): the word-span
membership crosses into the weapon's single supply span under W5-I's
named S1 input `PairwiseCompositeRealized` (GSTCorrespondenceComp.lean:284)
through `wordSupplySpan_le_supplySpan`
(GSTCompositionDFoldGeneralization.lean:516).  R6-B16's ledger
(GSTPairwiseCompositeAtModelWorlds, honesty ledger) REFUTES the input at
the point/twelve worlds' weight 0 and LEAVES IT OPEN at the line world's
LIVE WEIGHTS 0 AND 1 — B16 did NOT close it here; this module lands the
DECOMPOSITION + the CONDITIONAL CONVERSION with the seam as an open named
hypothesis, exactly per the order.  The DIRECT route (the off-diagonal
block-pair letters of the landed twin W2-B
`GSTBlockPairLetterOperator.blockPairLetter_fold_supply`) is restated
beside it: EITHER route discharges hT1.

THE ECS ESCAPE LEDGER: the certified letters at this chart are ECS
(equal-column-sum; the rotation is a permutation, `isEcs_of_rotate`), ECS
is a subalgebra (`isEcs_comp`), the fold is not ECS (`fold_not_isEcs`) —
the linear/composed span of certified letters is DEAD at this chart.  The
escape enters through the diagonal unit: `diagUnit_not_isEcs` (here) —
the diagonal block-pair letters are the non-ECS letters, the rotation word
stays ECS (`rotPow_isEcs`, here), and the composed correction crosses the
obstruction.  A linear-span obstruction is not an operator-algebra
obstruction (GSTCompositionStrike; the quadric twin
`GSTRulingProjectorsRealized`).

## What this module contains (file order)

* §1 THE ABSTRACT COMPOSED CORRECTION (all `M`, pure linear algebra):
  `diagUnit` (the general-arity twin of the corpus's Fin-2 `diagLetter`,
  GSTQuadricSupplyDischarge.lean:77), `diagUnit_apply`, `rotPow` (the
  self-contained iterate — no `pow` bookkeeping), the two iterate engines
  `rotPow_cyclic` (family form — the ambient class-family face) and
  `rotPow_basis_cyclic` (basis form — the fold's face), `rotPow_succ_top`
  (the top iterate is the cyclic successor), THE CORRECTION
  `shiftLetter_eq_diagUnit_comp_rotPow` (`E_{j+1,j} = E_{j+1,j+1} ∘
  rotPow ρ (M-1)` at the basis), plus the ECS receipts
  `diagUnit_not_isEcs` / `rotPow_isEcs`.
* §2 THE ROTATION LETTER AT THE CHART DATUM: `lineRotationLetter` (the
  certified M-cycle letter retyped from the gate-spelled honest datum to
  `lineDatum M ω`), `lineRotationLetter_cohomologyOperator_lineOneClass`
  (the rotation receipt at the chart class family),
  `lineRotationLetter_cohomologyOperator_rotPow_lineOneClass` (the
  ambient iterate at the class family — the cohomological face of the
  composed correction),
  `lineRotationLetter_hodgeOperator_basis` (the basis-action receipt, the
  `hstep` the correction consumes),
  `lineRotationLetter_hodgeCompatible` (compatibility from the span
  receipt — the `Submodule.span_induction` idiom,
  GSTFiniteLineShiftSupply.lean:331-335).
* §3 THE DIAGONAL BLOCK-PAIR LETTER RECEIPT:
  `blockPairDiagLetter_hodgeOperator_eq` — the landed W1-C letter at the
  legs `(c, c)` has Hodge operator EXACTLY the diagonal matrix unit; the
  tactic-for-tactic twin of the CI-green
  `GSTBlockPairLetterOperator.blockPairLetter_hodgeOperator_eq` at
  `c' = c`.
* §4 THE WORD-FORM CORRECTION: `rotLetterList` / `diagLetterList`,
  `hodgeLetterWord_cons` / `hodgeLetterWord_rotLetterList` /
  `hodgeLetterWord_diagLetterList`, the pairing-level receipt
  `diagLetterWord_pair_cohomologyOperator` (W5-I's
  `composedWord_cohomologyOperator` at the letters' own `operatorPair`s),
  and the chart correction `shiftLetter_eq_hodgeLetterWord_diagRotWord`.
* §5 THE WORD-SPAN SUPPLY: `fold_mem_wordSupplySpan_of_diagLetters` — the
  fold in `WordSupplySpan` from the diagonal letter interface + the
  rotation (all `M`; the `M = 1` boundary is the empty sum).
* §6 THE CONDITIONAL CONVERSION + THE FROZEN TARGET:
  `lineOne_fold_supply_of_diagLetters` — the VERBATIM target conclusion
  under the interface + the open seam `PairwiseCompositeRealized`;
  `lineOne_fold_supply_of_diagGeometry_wordRoute` — the same at the B21
  diagonal geometry family (the block-pair legs `(c, c)`, the diagonal
  variant of W2-B's binder interface);
  `lineOne_liveCapacityChart_of_wordRoute` — the ternary
  `LiveCapacityChart` capstone.  The direct-route restatements
  `lineOne_fold_supply_of_blockPairGeometry` /
  `lineOne_liveCapacityChart_of_blockPairGeometry` (the landed twin W2-B,
  verbatim) and the `M = 1` boundary row
  `lineOne_fold_supply_M_one_boundary` (the landed W1-E row, verbatim).

REGISTRATION NOTE (on CI integration, per the wave-23 registration
recipe): register as a NEW ROOT of `GSTHodgeProofSpineLib` — append
`, "GSTLineOneFoldSupplyFinal"` after `"GSTLineOneFoldSupply"` at
lakefile.toml — and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit.  The import cone
adds only existing registered spine roots (GSTFiniteLineShiftSupply,
GSTFiniteLineChartBasis, GSTFiniteLineHonestHodgeData,
GSTFiniteLineCycleCorrespondence, GSTFiniteLinePointsGateDischarge,
GSTBlockPairLetter, GSTBlockPairLetterOperator, GSTLineOneFoldSupply,
GSTCompositionDFoldGeneralization, GSTCorrespondenceComp,
GSTFiniteLineCapacityChart) — root-to-root imports, the corpus's own
green pattern; no banned module, no cycle.  STRIKE LAW: this module is a
ROOT; no lane entry imports it.

Every theorem is a composition of CI-green corpus pieces and
corpus-idiom linear algebra.  No `sorry`, no `admit`, no new axioms, no
`native_decide`, no assumed-away content: the two named interfaces (the
B21 diagonal geometry family; the `PairwiseCompositeRealized` seam) enter
as HYPOTHESES, never as facts.  The kernel verdict at CI is the arbiter.
-/

import Mathlib
import GSTFiniteLineShiftSupply
import GSTFiniteLineChartBasis
import GSTFiniteLineHonestHodgeData
import GSTFiniteLineCycleCorrespondence
import GSTFiniteLinePointsGateDischarge
import GSTBlockPairLetter
import GSTBlockPairLetterOperator
import GSTLineOneFoldSupply
import GSTCompositionDFoldGeneralization
import GSTCorrespondenceComp
import GSTFiniteLineCapacityChart

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTNativeCodimensionCyclePresentation
open GSTSphereUnionComponents
open GSTSphereCycleLegs
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLinePrimitiveXSource
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineAnalytification
open GSTPositiveDimensionalLawLanding
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTBlockPairNativeImage
open GSTBlockPairLetter
open GSTBlockPairLetterOperator
open GSTFiniteLineShiftSupply
open GSTFiniteLineCycleCorrespondence
open GSTLineOneFoldSupply
open GSTCompositionDFoldGeneralization
open GSTCorrespondenceComp
open GSTQuadricSupplyDischarge
open GSTQuadricCompositionSupply
open GSTFiniteLineCapacityChart
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure

/-! ## §0 The instance bridges (the wave-57 discipline, verbatim from
`GSTFiniteLineChartBasis.lean:120-129` / `GSTBlockPairLetter.lean:121-130`) -/

namespace GSTLineOneFoldSupplyFinal

/-- The Module-structure bridge: the analytification's degree-n rational
singular cohomology's Module structure, provided locally at high priority
through the raw-space family (the two families are definitionally
identical, `GSTSingularCohomologyMaps.singularCohomologyOf_eq`). -/
local instance (priority := high) instB22Module
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

/-- The AddCommGroup-structure bridge, same discipline. -/
local instance (priority := high) instB22AddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-! ## §1 The abstract composed correction (all `M`, pure linear algebra) -/

section Abstract

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE DIAGONAL MATRIX UNIT `E_{i,i}`** — read coordinate `i`, write
vector `i`: the general-arity twin of the corpus's Fin-2 `diagLetter`
(GSTQuadricSupplyDischarge.lean:77) at the `smulRight` idiom of
`shiftLetter` (GSTFiniteLineShiftSupply.lean:124). -/
def diagUnit {M : ℕ} (b : Module.Basis (Fin (M - 1 + 1)) ℚ B)
    (i : Fin (M - 1 + 1)) : Module.End ℚ B :=
  (b.coord i).smulRight (b i)

/-- **THE DIAGONAL UNIT'S VALUE FORMULA** — `E_{i,i} (b k) = [i = k] • b i`;
the twin of `shiftLetter_apply` (GSTFiniteLineShiftSupply.lean:132-146),
the two `show`s closing at default transparency. -/
theorem diagUnit_apply {M : ℕ} (b : Module.Basis (Fin (M - 1 + 1)) ℚ B)
    (i k : Fin (M - 1 + 1)) :
    diagUnit b i (b k) = if i = k then b i else 0 := by
  by_cases h : i = k
  · rw [if_pos h]
    show b.coord i (b k) • b i = b i
    rw [basis_coord_dual b i k, if_pos h, one_smul]
  · rw [if_neg h]
    show b.coord i (b k) • b i = (0 : B)
    rw [basis_coord_dual b i k, if_neg h, zero_smul]

/-- **THE SELF-CONTAINED ITERATE** — `rotPow T m` is `T` composed with
itself `m` times (the empty iterate is the identity).  Self-contained on
purpose: no `pow` bookkeeping, the word machinery of W5-I
(`GSTCompositionDFoldGeneralization.word`) eats it directly. -/
def rotPow (T : Module.End ℚ B) : ℕ → Module.End ℚ B
  | 0 => LinearMap.id
  | (m + 1) => T.comp (rotPow T m)

/-- **THE FAMILY ITERATE ENGINE** — a linear map rotating a `Fin M`-family
by the cyclic predecessor (`cyclicPred M k = ⟨(k.val + (M - 1)) % M⟩`,
GSTSphereCycleLegs.lean:37-40) iterates as the index shift
`k ↦ k - m (mod M)`; the arithmetic spine of the corpus's own roundtrip
lemmas (`cyclicSucc_cyclicPred`, :43-54, the same
`Nat.mod_add_mod`/`Nat.add_mod_right`/`Nat.mod_eq_of_lt` chain). -/
theorem rotPow_cyclic (M : ℕ) [NeZero M]
    (T : Module.End ℚ B) (fam : Fin M → B)
    (hstep : ∀ k : Fin M, T (fam k) =
      fam ⟨(k.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩)
    (m : ℕ) : m ≤ M → ∀ k : Fin M,
    rotPow T m (fam k) =
      fam ⟨(k.val + (M - m)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩ := by
  induction m with
  | zero =>
      intro _ k
      show fam k = fam ⟨(k.val + (M - 0)) % M,
        Nat.mod_lt _ (Nat.pos_of_neZero M)⟩
      have hM0 : M - 0 = M := by omega
      have hmod : (k.val + (M - 0)) % M = k.val := by
        rw [hM0, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      exact congrArg fam (Fin.ext hmod.symm)
  | succ m ih =>
      intro hm k
      have hm' : m ≤ M := by omega
      have hprev := ih hm' k
      have hstep' := hstep ⟨(k.val + (M - m)) % M,
        Nat.mod_lt _ (Nat.pos_of_neZero M)⟩
      show T (rotPow T m (fam k)) = fam ⟨(k.val + (M - (m + 1))) % M,
        Nat.mod_lt _ (Nat.pos_of_neZero M)⟩
      rw [hprev, hstep']
      have hmod1 : (((k.val + (M - m)) % M) + (M - 1)) % M =
          (k.val + (M - (m + 1))) % M := by
        rw [Nat.mod_add_mod]
        have hlin : k.val + (M - m) + (M - 1) =
            (k.val + (M - (m + 1))) + M := by omega
        rw [hlin, Nat.add_mod_right]
      exact congrArg fam (Fin.ext hmod1)

/-- **THE BASIS ITERATE ENGINE** — the same iterate law at the chart's
`Fin (M - 1 + 1)`-basis, with the down-cast index spelling the fold's
face consumes (`lineCastDown_val_lt`, GSTFiniteLineChartBasis.lean:142).
A direct induction, twin of the family engine above. -/
theorem rotPow_basis_cyclic (M : ℕ) [NeZero M]
    (b : Module.Basis (Fin (M - 1 + 1)) ℚ B) (T : Module.End ℚ B)
    (hstep : ∀ k : Fin (M - 1 + 1), T (b k) =
      b ⟨(k.val + (M - 1)) % M, lineCastDown_val_lt M
          ⟨(k.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩)
    (m : ℕ) : m ≤ M → ∀ k : Fin (M - 1 + 1),
    rotPow T m (b k) =
      b ⟨(k.val + (M - m)) % M, lineCastDown_val_lt M
          ⟨(k.val + (M - m)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩ := by
  induction m with
  | zero =>
      intro _ k
      show b k = b ⟨(k.val + (M - 0)) % M, lineCastDown_val_lt M
        ⟨(k.val + (M - 0)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩
      have hM0 : M - 0 = M := by omega
      have hmod : (k.val + (M - 0)) % M = k.val := by
        rw [hM0, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      exact congrArg b (Fin.ext hmod.symm)
  | succ m ih =>
      intro hm k
      have hm' : m ≤ M := by omega
      have hprev := ih hm' k
      have hstep' := hstep ⟨(k.val + (M - m)) % M,
        lineCastDown_val_lt M ⟨(k.val + (M - m)) % M,
          Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩
      show T (rotPow T m (b k)) = b ⟨(k.val + (M - (m + 1))) % M,
        lineCastDown_val_lt M ⟨(k.val + (M - (m + 1))) % M,
          Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩
      rw [hprev, hstep']
      have hmod1 : (((k.val + (M - m)) % M) + (M - 1)) % M =
          (k.val + (M - (m + 1))) % M := by
        rw [Nat.mod_add_mod]
        have hlin : k.val + (M - m) + (M - 1) =
            (k.val + (M - (m + 1))) + M := by omega
        rw [hlin, Nat.add_mod_right]
      exact congrArg (fun i : Fin (M - 1 + 1) => b i) (Fin.ext hmod1)

/-- **THE TOP ITERATE IS THE CYCLIC SUCCESSOR** — at `m := M - 1` the
iterate of a predecessor-rotation sends each basis vector to the
SUCCESSOR vector (`k ↦ k + 1 (mod M)`): the correction's rotation word is
the successor shift on the whole basis. -/
theorem rotPow_succ_top (M : ℕ) [NeZero M]
    (b : Module.Basis (Fin (M - 1 + 1)) ℚ B) (T : Module.End ℚ B)
    (hstep : ∀ k : Fin (M - 1 + 1), T (b k) =
      b ⟨(k.val + (M - 1)) % M, lineCastDown_val_lt M
          ⟨(k.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩)
    (k : Fin (M - 1 + 1)) :
    rotPow T (M - 1) (b k) =
      b ⟨(k.val + 1) % M, lineCastDown_val_lt M
          ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩ := by
  have hM : 0 < M := Nat.pos_of_neZero M
  have hbase := rotPow_basis_cyclic M b T hstep (M - 1) (by omega) k
  have hmod : (k.val + (M - (M - 1))) % M = (k.val + 1) % M := by
    have hlin : k.val + (M - (M - 1)) = k.val + 1 := by omega
    rw [hlin]
  have hrhs : b ⟨(k.val + (M - (M - 1))) % M,
      lineCastDown_val_lt M ⟨(k.val + (M - (M - 1))) % M,
        Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩ =
    b ⟨(k.val + 1) % M, lineCastDown_val_lt M
        ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩ :=
    congrArg (fun i : Fin (M - 1 + 1) => b i) (Fin.ext hmod)
  exact hbase.trans hrhs

/-- **THE COMPOSED CORRECTION (ABSTRACT)** — the shift letter is the
diagonal unit at the WRITE index composed with the top iterate of the
rotation: `E_{j+1,j} = E_{j+1,j+1} ∘ ρ^{M-1}`, the §4.3 design of
GSTFiniteLineShiftSupply.lean:620-636 landed as an all-`M` identity at
the basis.  The ECS escape enters EXACTLY here: the diagonal unit is
non-ECS (below), the rotation word is ECS (below), and the composition
carries the fold's matrix units past the equal-column-sum subalgebra. -/
theorem shiftLetter_eq_diagUnit_comp_rotPow (M : ℕ) [NeZero M]
    (b : Module.Basis (Fin (M - 1 + 1)) ℚ B) (T : Module.End ℚ B)
    (hstep : ∀ k : Fin (M - 1 + 1), T (b k) =
      b ⟨(k.val + (M - 1)) % M, lineCastDown_val_lt M
          ⟨(k.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩)
    (j : Fin (M - 1)) :
    shiftLetter b j =
      (diagUnit b ⟨(lineShiftWrite M j).val,
        lineCastDown_val_lt M (lineShiftWrite M j)⟩).comp (rotPow T (M - 1)) := by
  have hrot := rotPow_succ_top M b T hstep
  have hM : 0 < M := Nat.pos_of_neZero M
  apply Module.Basis.ext b
  intro k
  rw [shiftLetter_apply b j k, LinearMap.comp_apply, hrot k, diagUnit_apply]
  have hjlt : j.val + 1 < M := by have := j.isLt; omega
  by_cases hk : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (M - 1 + 1)) = k
  · rw [if_pos hk]
    have hkval : k.val = j.val :=
      (congrArg (fun i : Fin (M - 1 + 1) => i.val) hk).symm
    have hmodk : (k.val + 1) % M = j.val + 1 := by
      rw [hkval, Nat.mod_eq_of_lt hjlt]
    have hif : (⟨(lineShiftWrite M j).val,
          lineCastDown_val_lt M (lineShiftWrite M j)⟩ : Fin (M - 1 + 1)) =
        ⟨(k.val + 1) % M, lineCastDown_val_lt M
          ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩ := by
      apply Fin.ext
      show (lineShiftWrite M j).val = (k.val + 1) % M
      rw [lineShiftWrite_val M j, hmodk]
    rw [if_pos hif]
    exact congrArg b (Fin.ext (by rw [lineShiftWrite_val M j]))
  · rw [if_neg hk]
    have hkval : k.val ≠ j.val := by
      intro hval
      exact hk (Fin.ext hval.symm)
    have hif : ¬ ((⟨(lineShiftWrite M j).val,
          lineCastDown_val_lt M (lineShiftWrite M j)⟩ : Fin (M - 1 + 1)) =
        ⟨(k.val + 1) % M, lineCastDown_val_lt M
          ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩) := by
      intro hcon
      have hval : (lineShiftWrite M j).val = (k.val + 1) % M :=
        congrArg (fun i : Fin (M - 1 + 1) => i.val) hcon
      rw [lineShiftWrite_val M j] at hval
      rcases Nat.lt_or_ge (k.val + 1) M with h | h
      · rw [Nat.mod_eq_of_lt h] at hval
        exact hkval (by omega)
      · have hkM : k.val + 1 = M := by have hk' := k.isLt; omega
        rw [hkM, Nat.mod_self] at hval
        omega
    rw [if_neg hif]
    exact rfl

/-- **THE ESCAPE VERDICT (non-ECS)** — at the non-monogenic range
(`2 ≤ M`, the basis carrying at least two vectors) the diagonal matrix
unit is NOT equal-column-sum: its column sums are `1` at `i` and `0`
elsewhere (the per-letter sibling of `fold_not_isEcs`,
GSTFiniteLineShiftSupply.lean:377-392).  The certified
rotation/diagonal-graph/constant-graph families are all ECS
(`isEcs_of_rotate`, :412), so the ONLY escape into the fold's matrix
units is through letters of THIS shape — the block-pair diagonal letters
of §3. -/
theorem diagUnit_not_isEcs (M : ℕ) [NeZero M]
    (b : Module.Basis (Fin (M - 1 + 1)) ℚ B) (hn : 2 ≤ M)
    (i : Fin (M - 1 + 1)) :
    ¬ GSTFiniteLineShiftSupply.IsECS b (diagUnit b i) := by
  have hM : 0 < M := Nat.pos_of_neZero M
  rintro ⟨c, hc⟩
  have e1 := hc (b i)
  rw [diagUnit_apply b i i, if_pos rfl,
    GSTFiniteLineShiftSupply.coUnit_basis b i, mul_one] at e1
  have hk₀ : ¬ (i = (⟨(i.val + 1) % M, lineCastDown_val_lt M
        ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩⟩ : Fin (M - 1 + 1))) := by
    intro hcon
    have hval : (i.val + 1) % M = i.val :=
      (congrArg (fun t : Fin (M - 1 + 1) => t.val) hcon).symm
    rcases Nat.lt_or_ge i.val (M - 1) with h | h
    · have hlt : i.val + 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have hmax : i.val = M - 1 := by have := i.isLt; omega
      have hM' : M - 1 + 1 = M := by omega
      have hmod : (i.val + 1) % M = 0 := by
        rw [hmax, hM', Nat.mod_self]
      rw [hmod] at hval
      omega
  have e2 := hc (b ⟨(i.val + 1) % M, lineCastDown_val_lt M
    ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩⟩)
  rw [diagUnit_apply b i ⟨(i.val + 1) % M, lineCastDown_val_lt M
      ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩⟩, if_neg hk₀,
    map_zero, GSTFiniteLineShiftSupply.coUnit_basis b
      ⟨(i.val + 1) % M, lineCastDown_val_lt M
        ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩⟩, mul_one] at e2
  exact zero_ne_one (e2.trans e1.symm)

/-- **THE ROTATION WORD STAYS ECS** — every iterate of an ECS operator is
ECS (the subalgebra closure `isEcs_comp` along the self-contained
iterate; the empty iterate is the identity, `isEcs_id`,
GSTCompositionDFoldGeneralization.lean:540).  The escape of the composed
correction is therefore carried ENTIRELY by the diagonal unit. -/
theorem rotPow_isEcs {M : ℕ} (b : Module.Basis (Fin M) ℚ B)
    {T : Module.End ℚ B} (hT : GSTFiniteLineShiftSupply.IsECS b T) (m : ℕ) :
    GSTFiniteLineShiftSupply.IsECS b (rotPow T m) := by
  induction m with
  | zero => exact GSTCompositionDFoldGeneralization.isEcs_id b
  | succ m ih =>
      exact GSTFiniteLineShiftSupply.isEcs_comp b hT ih

end Abstract

/-! ## §2 The rotation letter at the chart datum

The certified M-cycle letter (GATE-L, GSTFiniteLineCycleCorrespondence)
at the CONSTRUCTED gate (`finiteLinePointsGate M`, the wave-8 discharge)
IS a letter of the chart datum `lineDatum M ω`: the wave-17
reducible-datum law inlines the honest data's own structure instance at
the unconditional analytification, and `finiteLineAnalytificationUnconditional
M = finiteLineAnalytificationOfGate M (finiteLinePointsGate M)` by its
own definition — the retype is delta + structure eta + proof
irrelevance, the kill-shot idiom of
GSTFiniteLinePointsGateDischarge.lean:206-217. -/

/-- **THE ROTATION LETTER AT THE CHART** — the certified weight-one M-cycle
letter retyped from the gate-spelled honest datum to the chart datum
`lineDatum M ω` (definitional: delta of
`finiteLineAnalytificationUnconditional`, structure eta of the inlined
honest data, proof irrelevance of the space receipts).  The geometry, the
operator, and the realization are UNTOUCHED — a transport, not new
geometry. -/
noncomputable def lineRotationLetter (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1 :=
  show RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (finiteLineHodgeDataHonest M
        (finiteLineAnalytificationOfGate M (finiteLinePointsGate M))
        (finiteLineAnalytificationOfGate_space M (finiteLinePointsGate M)) ω) 1 from
    finiteLineCycleLetterOne M (finiteLinePointsGate M) ω

/-- **THE ROTATION RECEIPT AT THE CHART CLASS FAMILY** — the rotation
letter's cohomological operator rotates the honest chart class family
`lineOneClass M ω` by the cyclic predecessor: the corpus receipt
`finiteLineCycleLetterOne_rotate`
(GSTFiniteLineCycleCorrespondence.lean:233-245) through the class bridges
`lineOneClass_eq_pointClass` (GSTBlockPairLetterOperator.lean:171-178) and
`honest_pointClass_eq_world` (GSTFiniteLineHonestHodgeData.lean:255-265),
stated once at the unconditional spelling (the `have … :=` retype of the
gate-spelled receipt — the same delta/proof-irrelevance transport). -/
theorem lineRotationLetter_cohomologyOperator_lineOneClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (i : Fin M) :
    (lineRotationLetter M ω hω).cohomologyOperator (lineOneClass M ω i) =
      lineOneClass M ω (cyclicPred M i) := by
  have hrot' : (finiteLineCycleLetterOne M (finiteLinePointsGate M) ω).cohomologyOperator
      (spherePointClassWorld (V := finiteLineWorld M)
        (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        M (finiteLineAnalytificationUnconditional_space M) ω i) =
      spherePointClassWorld (V := finiteLineWorld M)
        (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        M (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M i) :=
    finiteLineCycleLetterOne_rotate M (finiteLinePointsGate M) ω i
  show (finiteLineCycleLetterOne M (finiteLinePointsGate M) ω).cohomologyOperator
      (lineOneClass M ω i) = lineOneClass M ω (cyclicPred M i)
  rw [lineOneClass_eq_pointClass M ω i,
      honest_pointClass_eq_world M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω i,
      hrot',
      ← honest_pointClass_eq_world M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M i),
      ← lineOneClass_eq_pointClass M ω (cyclicPred M i)]

/-- **THE AMBIENT ITERATE AT THE CLASS FAMILY** — the rotation letter's
cohomological operator iterated `m ≤ M` times shifts the chart class
family by `m` steps down the cycle (the family engine §1 applied at
`fam := lineOneClass`): the cohomological face of the composed
correction's rotation word, the line-chart twin of
`GSTRulingProjectorsRealized.rulingCompositePair_cohomologyOperator`'s
ambient reading. -/
theorem lineRotationLetter_cohomologyOperator_rotPow_lineOneClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (m : ℕ) (hm : m ≤ M) (i : Fin M) :
    rotPow (lineRotationLetter M ω hω).cohomologyOperator m
        (lineOneClass M ω i) =
      lineOneClass M ω ⟨(i.val + (M - m)) % M,
        Nat.mod_lt _ (Nat.pos_of_neZero M)⟩ := by
  have hstep : ∀ k : Fin M,
      (lineRotationLetter M ω hω).cohomologyOperator (lineOneClass M ω k) =
        lineOneClass M ω ⟨(k.val + (M - 1)) % M,
          Nat.mod_lt _ (Nat.pos_of_neZero M)⟩ := by
    intro k
    rw [lineRotationLetter_cohomologyOperator_lineOneClass M ω hω k]
    exact congrArg (lineOneClass M ω) (Fin.ext rfl)
  exact rotPow_cyclic M _ (lineOneClass M ω) hstep m hm i

/-- **THE ROTATION IS HODGE-COMPATIBLE AT THE CHART** — the weight-one
fiber is the span of the chart class family
(`lineOneFiber_eq_span`, GSTFiniteLineChartBasis.lean:208) and the
operator permutes that family, so it preserves the span: the
`Submodule.span_induction` idiom of
GSTFiniteLineShiftSupply.lean:331-335.  The rotation letter is therefore a
genuine supply letter (`HodgeLetter`) of the chart. -/
theorem lineRotationLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    (lineRotationLetter M ω hω).HodgeCompatible := by
  intro alpha
  have halpha : alpha.1 ∈ Submodule.span ℚ
      (Set.range (fun i : Fin M => lineOneClass M ω i)) := by
    rw [show Submodule.span ℚ (Set.range (fun i : Fin M => lineOneClass M ω i)) =
        rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1) from
      (lineOneFiber_eq_span M ω).symm]
    exact alpha.2
  have hmem : ∀ y ∈ Submodule.span ℚ
      (Set.range (fun i : Fin M => lineOneClass M ω i)),
      (lineRotationLetter M ω hω).cohomologyOperator y ∈
        Submodule.span ℚ (Set.range (fun i : Fin M => lineOneClass M ω i)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [lineRotationLetter_cohomologyOperator_lineOneClass M ω hω i]
        exact Submodule.subset_span (Set.mem_range_self (cyclicPred M i))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul q x _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx
  rw [show rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1) =
      Submodule.span ℚ (Set.range (fun i : Fin M => lineOneClass M ω i)) from
    lineOneFiber_eq_span M ω]
  exact hmem alpha.1 halpha

/-- **THE BASIS-ACTION RECEIPT** — the rotation letter's Hodge operator
sends each chart basis vector to its predecessor vector (the `hstep` the
abstract correction consumes; the twin of
`GSTBlockPairLetterOperator.blockPairLetter_hodgeOperator_eq`'s
Kronecker reading, and the fiber shadow of
`finiteLineCycleLetterOpOne_rotate`). -/
theorem lineRotationLetter_hodgeOperator_basis (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (k : Fin (M - 1 + 1)) :
    (lineRotationLetter M ω hω).hodgeOperator
        (lineRotationLetter_hodgeCompatible M ω hω) (lineOneBasis M ω hω k) =
      lineOneBasis M ω hω ⟨(k.val + (M - 1)) % M,
        lineCastDown_val_lt M
          ⟨(k.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩ := by
  rw [lineOneBasis_apply M ω hω k,
      lineOneBasis_apply M ω hω ⟨(k.val + (M - 1)) % M,
        lineCastDown_val_lt M
          ⟨(k.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩⟩]
  apply Subtype.ext
  show (lineRotationLetter M ω hω).cohomologyOperator
      (lineOneClass M ω ⟨k.val, lineCastUp_val_lt M k⟩) = _
  rw [lineRotationLetter_cohomologyOperator_lineOneClass M ω hω
      ⟨k.val, lineCastUp_val_lt M k⟩]
  exact congrArg (lineOneClass M ω) (Fin.ext rfl)

/-! ## §3 The diagonal block-pair letter receipt (the W2-B twin at `c' = c`)

The landed W1-C letter (GAP-E part 1, `GSTBlockPairLetter.blockPairLetter`)
at the legs `(c, c)` — the DIAGONAL variant of the designed construction
(GSTFiniteLineShiftSupply.lean:620-624: "the SAME construction at
`c' = c` realizes the diagonal matrix unit `E_{c,c}`") — with the
tactic-for-tactic twin of the CI-green operator equation
`GSTBlockPairLetterOperator.blockPairLetter_hodgeOperator_eq`
(GSTBlockPairLetterOperator.lean:208-262): on the chart basis both sides
keep `b c` and kill the other vectors. -/

/-- **THE DIAGONAL BLOCK-PAIR LETTER'S HODGE OPERATOR IS THE DIAGONAL
UNIT.**  The letter at the legs `(c, c)` (the B21 diagonal geometry
interface: the pair correspondence `K`, the fiber section `s`, the four
laws — binder-for-binder the W2-B interface at `c' = c`) has
`hodgeOperator` EXACTLY the diagonal matrix unit `E_{c,c}` of the chart
basis.  This is the non-ECS letter of the composed-correction route. -/
theorem blockPairDiagLetter_hodgeOperator_eq (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then {s ξ} else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c) :
    (blockPairLetter M ω hω c c K s hfiber hcoheight hweight hline).hodgeOperator
      (blockPairLetter_hodgeCompatible M ω hω c c K s hfiber hcoheight hweight
        hline) =
    diagUnit (lineOneBasis M ω hω) ⟨c.val, lineCastDown_val_lt M c⟩ := by
  apply Module.Basis.ext (lineOneBasis M ω hω)
  intro k
  rw [diagUnit_apply]
  by_cases hk : (⟨c.val, lineCastDown_val_lt M c⟩ : Fin (M - 1 + 1)) = k
  · rw [if_pos hk]
    have hkc : (⟨k.val, lineCastUp_val_lt M k⟩ : Fin M) = c :=
      Fin.ext ((congrArg (fun i : Fin (M - 1 + 1) => i.val) hk).symm)
    apply Subtype.ext
    show blockPairShiftOperator M ω hω c c (lineOneBasis M ω hω k).1 = _
    rw [lineOneBasis_coe_pointClass M ω hω k,
        blockPairShiftOperator_pointClass M ω hω c c
          ⟨k.val, lineCastUp_val_lt M k⟩,
        if_pos hkc,
        lineOneBasis_coe_pointClass M ω hω ⟨c.val, lineCastDown_val_lt M c⟩]
    exact congrArg (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω)
      (Fin.ext rfl)
  · rw [if_neg hk]
    have hkc : ¬ ((⟨k.val, lineCastUp_val_lt M k⟩ : Fin M) = c) := by
      intro hcon
      exact hk (Fin.ext ((congrArg Fin.val hcon).symm))
    apply Subtype.ext
    show blockPairShiftOperator M ω hω c c (lineOneBasis M ω hω k).1 = _
    rw [lineOneBasis_coe_pointClass M ω hω k,
        blockPairShiftOperator_pointClass M ω hω c c
          ⟨k.val, lineCastUp_val_lt M k⟩,
        if_neg hkc, Submodule.coe_zero]

/-! ## §4 The word-form composed correction (W5-I's machinery) -/

/-- **THE ROTATION-LETTER LIST** — `m` copies of one supply letter,
self-contained (the `List.replicate` of the green corpus usage
GSTGraphV2IntegratedWaveCMGate.lean:149, here by `Nat` recursion so no
list-arithmetic name is spent). -/
def rotLetterList {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (rR : HodgeLetter V H p) : ℕ → List (HodgeLetter V H p)
  | 0 => []
  | (m + 1) => rR :: rotLetterList rR m

/-- **THE DIAGONAL-CORRECTION LIST** — one diagonal letter in front of `m`
rotation letters: the word `[D, ρ, …, ρ]` whose Hodge operator is the
composed correction. -/
def diagLetterList {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (rD rR : HodgeLetter V H p) (m : ℕ) : List (HodgeLetter V H p) :=
  rD :: rotLetterList rR m

/-- The cons receipt of the word machinery at the corpus's own
`hodgeLetterWord` (the `word_cons` idiom, GSTCompositionDFoldGeneralization
.lean:143-144). -/
theorem hodgeLetterWord_cons {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (rD : HodgeLetter V H p) (W : List (HodgeLetter V H p)) :
    hodgeLetterWord V H p (rD :: W) =
      (rD.1.hodgeOperator rD.2).comp (hodgeLetterWord V H p W) :=
  word_cons _ rD W

/-- **THE ROTATION WORD IS THE ITERATE** — the Hodge-operator word of the
rotation-letter list is the self-contained iterate of the rotation's
Hodge operator. -/
theorem hodgeLetterWord_rotLetterList {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (rR : HodgeLetter V H p) (m : ℕ) :
    hodgeLetterWord V H p (rotLetterList rR m) =
      rotPow (rR.1.hodgeOperator rR.2) m := by
  induction m with
  | zero => exact word_nil _
  | succ m ih =>
      rw [show rotLetterList rR (m + 1) = rR :: rotLetterList rR m from rfl,
        hodgeLetterWord_cons, ih]
      rfl

/-- **THE CORRECTION WORD'S OPERATOR** — the Hodge-operator word of the
diagonal-correction list is the diagonal letter's operator composed with
the rotation iterate: `hodgeLetterWord [D, ρ, …, ρ] =
D op ∘ ρ op ^ m`. -/
theorem hodgeLetterWord_diagLetterList {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (rD rR : HodgeLetter V H p) (m : ℕ) :
    hodgeLetterWord V H p (diagLetterList rD rR m) =
      (rD.1.hodgeOperator rD.2).comp (rotPow (rR.1.hodgeOperator rR.2) m) := by
  show hodgeLetterWord V H p (rD :: rotLetterList rR m) = _
  rw [hodgeLetterWord_cons, hodgeLetterWord_rotLetterList]

/-- **THE PAIRING-LEVEL RECEIPT (W5-I's composed operator)** — the
`CycleClassOperatorPair` word over the correction list (each letter's own
`operatorPair`) has cohomological operator EXACTLY the word of the
letters' cohomological operators: the realized composed operator's
cohomological face, the line-chart twin of
`GSTRulingProjectorsRealized.pairComp_cohomologyOperator`. -/
theorem diagLetterWord_pair_cohomologyOperator {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (rD rR : HodgeLetter V H p) (m : ℕ) :
    (composedWord (fun r : HodgeLetter V H p => r.1.operatorPair)
        (diagLetterList rD rR m)).cohomologyOperator =
      word (fun r : HodgeLetter V H p => r.1.cohomologyOperator)
        (diagLetterList rD rR m) :=
  composedWord_cohomologyOperator _ _

/-- **THE CHART CORRECTION, WORD FORM** — at the chart, each shift letter
`E_{j+1,j}` of the point-class basis is the Hodge-operator word of the
correction list: the diagonal letter at the WRITE index `j+1`
(`lineShiftWrite M j`, the R4 leg-order pin of W2-B §1) in front of `M-1`
copies of the rotation letter.  THE COMPOSED CORRECTION, REALIZED: the
line-chart landing of the composition strike (`P₁ ∘ S ∘ P₀ = E₁₀`'s
all-depth word form; the quadric twin is
`GSTRulingProjectorsRealized.rulingCompositePair_fiber`). -/
theorem shiftLetter_eq_hodgeLetterWord_diagRotWord (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (D : Fin M → RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (lineDatum M ω) 1)
    (hD : ∀ c : Fin M, (D c).HodgeCompatible)
    (hDop : ∀ c : Fin M, (D c).hodgeOperator (hD c) =
      diagUnit (lineOneBasis M ω hω) ⟨c.val, lineCastDown_val_lt M c⟩)
    (j : Fin (M - 1)) :
    shiftLetter (lineOneBasis M ω hω) j =
      hodgeLetterWord (finiteLineWorld M) (lineDatum M ω) 1
        (diagLetterList
          (⟨D (lineShiftWrite M j), hD (lineShiftWrite M j)⟩ :
            HodgeLetter (finiteLineWorld M) (lineDatum M ω) 1)
          (⟨lineRotationLetter M ω hω, lineRotationLetter_hodgeCompatible M ω hω⟩ :
            HodgeLetter (finiteLineWorld M) (lineDatum M ω) 1) (M - 1)) := by
  rw [hodgeLetterWord_diagLetterList]
  have hDeq : (⟨D (lineShiftWrite M j), hD (lineShiftWrite M j)⟩ :
      HodgeLetter (finiteLineWorld M) (lineDatum M ω) 1).1.hodgeOperator
      (⟨D (lineShiftWrite M j), hD (lineShiftWrite M j)⟩ :
        HodgeLetter (finiteLineWorld M) (lineDatum M ω) 1).2 =
    diagUnit (lineOneBasis M ω hω) ⟨(lineShiftWrite M j).val,
      lineCastDown_val_lt M (lineShiftWrite M j)⟩ :=
    hDop (lineShiftWrite M j)
  rw [hDeq]
  exact shiftLetter_eq_diagUnit_comp_rotPow M (lineOneBasis M ω hω)
    ((lineRotationLetter M ω hω).hodgeOperator
      (lineRotationLetter_hodgeCompatible M ω hω))
    (lineRotationLetter_hodgeOperator_basis M ω hω) j

/-! ## §5 The word-span supply (the fold in `WordSupplySpan`) -/

/-- **THE FOLD IN THE WORD SPAN, ALL `M`.**  From the diagonal letter
interface (every diagonal unit `E_{c,c}` is the Hodge operator of a
Hodge-compatible realized letter of the chart) and the CERTIFIED rotation
letter, the successor fold of the point-class basis lies in W5-I's
all-depth `WordSupplySpan`: the fold is the shift-letter sum
(`fold_eq_sum_shiftLetter`, riding verbatim at weight 1 — the landed
weight-0 twin's own decomposition), each shift letter is the composed
correction word (§4), and the span absorbs the sum
(`Submodule.sum_mem`, the `fold_mem_of_shift_letters` idiom).  At
`M = 1` the sum is empty and the boundary costs nothing. -/
theorem fold_mem_wordSupplySpan_of_diagLetters (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (D : Fin M → RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (lineDatum M ω) 1)
    (hD : ∀ c : Fin M, (D c).HodgeCompatible)
    (hDop : ∀ c : Fin M, (D c).hodgeOperator (hD c) =
      diagUnit (lineOneBasis M ω hω) ⟨c.val, lineCastDown_val_lt M c⟩) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      WordSupplySpan (finiteLineWorld M) (lineDatum M ω) 1 := by
  have hmem : ∀ j : Fin (M - 1), shiftLetter (lineOneBasis M ω hω) j ∈
      WordSupplySpan (finiteLineWorld M) (lineDatum M ω) 1 := by
    intro j
    rw [shiftLetter_eq_hodgeLetterWord_diagRotWord M ω hω D hD hDop j]
    exact Submodule.subset_span (Set.mem_range_self
      (diagLetterList
        (⟨D (lineShiftWrite M j), hD (lineShiftWrite M j)⟩ :
          HodgeLetter (finiteLineWorld M) (lineDatum M ω) 1)
        (⟨lineRotationLetter M ω hω, lineRotationLetter_hodgeCompatible M ω hω⟩ :
          HodgeLetter (finiteLineWorld M) (lineDatum M ω) 1) (M - 1)))
  rw [fold_eq_sum_shiftLetter (lineOneBasis M ω hω)]
  exact Submodule.sum_mem _ fun j _ => hmem j

/-! ## §6 The conditional conversion and the frozen target -/

/-- **THE FROZEN TARGET, COMPOSED ROUTE — THE SEAM CARRIED OPENLY.**
Under the diagonal letter interface and W5-I's named S1 input
`PairwiseCompositeRealized` at the chart (OPEN at the line world's live
weights per R6-B16's ledger — the multiplicity-absorption seam, the
W1-D/B17 letter war), the word-span supply crosses into the terminal
weapon's SINGLE supply span
(`wordSupplySpan_le_supplySpan`, GSTCompositionDFoldGeneralization.lean:
516-523), which is definitionally the target's span
(`SupplySpan`, GSTQuadricSupplyDischarge.lean:44-48).  The verbatim
`hT1` conclusion of GSTFiniteLineCapacityChart.lean:374-381 fires from
the composed route. -/
theorem lineOne_fold_supply_of_diagLetters (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (D : Fin M → RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (lineDatum M ω) 1)
    (hD : ∀ c : Fin M, (D c).HodgeCompatible)
    (hDop : ∀ c : Fin M, (D c).hodgeOperator (hD c) =
      diagUnit (lineOneBasis M ω hω) ⟨c.val, lineCastDown_val_lt M c⟩)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  wordSupplySpan_le_supplySpan (finiteLineWorld M) (lineDatum M ω) 1 hpair
    (fold_mem_wordSupplySpan_of_diagLetters M ω hω D hD hDop)

/-- **THE FROZEN TARGET AT THE B21 DIAGONAL GEOMETRY FAMILY.**  The same
row, packaged at the block-pair diagonal geometry interface — per index
`c : Fin M` the pair correspondence `K c` at the legs `(c, c)`, the fiber
section `s c`, and the four laws (binder-for-binder the W2-B
`blockPairLetter_fold_supply` interface at `c' = c`): §3 turns the
geometry into the diagonal letter interface, and §6's conversion fires.
Feed B21's S1-B2 rows at the diagonal legs and the seam, and `hT1` dies
by the composed route. -/
theorem lineOne_fold_supply_of_diagGeometry_wordRoute (M : ℕ) [NeZero M]
    (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin M → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (c : Fin M) → CodimensionPoint (finiteLineWorld M).X 1 → (K c).carrier)
    (hfiber : ∀ (c : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K c).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then {s c ξ} else ∅)
    (hcoheight : ∀ (c : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K c).right (s c ξ)) = 1)
    (hweight : ∀ (c : Fin M) (z : (K c).carrier),
      pointResidueWeight (K c).right z = 1)
    (hline : ∀ (c : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K c).right (s c ξ), hcoheight c ξ⟩) = c)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  lineOne_fold_supply_of_diagLetters M hM ω hω
    (fun c => blockPairLetter M ω hω c c (K c) (s c) (hfiber c) (hcoheight c)
      (hweight c) (hline c))
    (fun c => blockPairLetter_hodgeCompatible M ω hω c c (K c) (s c)
      (hfiber c) (hcoheight c) (hweight c) (hline c))
    (fun c => blockPairDiagLetter_hodgeOperator_eq M ω hω c (K c) (s c)
      (hfiber c) (hcoheight c) (hweight c) (hline c))
    hpair

/-- **THE FROZEN TARGET, DIRECT ROUTE — THE LANDED TWIN, VERBATIM.**  The
off-diagonal block-pair letters at the R4 leg order `(j, j+1)`: W2-B's
landed `blockPairLetter_fold_supply` restated under this module's roof —
the shift letters themselves realized directly (GAP-A/B/C/D geometry),
no composition, no seam.  Feed B21's rows at the off-diagonal legs and
`hT1` dies outright. -/
theorem lineOne_fold_supply_of_blockPairGeometry (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          {s j ξ} else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTBlockPairLetterOperator.blockPairLetter_fold_supply M hM ω hω K s hfiber
    hcoheight hweight hline

/-- **THE `M = 1` BOUNDARY ROW — THE LANDED TWIN, VERBATIM.**  At the
monogenic boundary the fold is the zero operator (the empty letter sum)
and every span contains zero: W1-E's landed
`lineOne_fold_supply_M_one` (GSTLineOneFoldSupply.lean:290-301)
restated under this module's roof. -/
theorem lineOne_fold_supply_M_one_boundary
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (1 - 1) (lineOneBasis 1 ω hω) (lineOneBasis 1 ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

/-- **THE LIVE-CAPACITY-CHART CAPSTONE, COMPOSED ROUTE.**  The ternary
`LiveCapacityChart` row at `(finiteLineWorld M, lineDatum M ω, 1)` from
the composed route: §6's membership into the corpus's own packaging
consumer (`lineOne_liveCapacityChart_of_supply`,
GSTFiniteLineCapacityChart.lean:438-449). -/
theorem lineOne_liveCapacityChart_of_wordRoute (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (D : Fin M → RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (lineDatum M ω) 1)
    (hD : ∀ c : Fin M, (D c).HodgeCompatible)
    (hDop : ∀ c : Fin M, (D c).hodgeOperator (hD c) =
      diagUnit (lineOneBasis M ω hω) ⟨c.val, lineCastDown_val_lt M c⟩)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω
    (lineOne_fold_supply_of_diagLetters M hM ω hω D hD hDop hpair)

/-- **THE LIVE-CAPACITY-CHART CAPSTONE, DIRECT ROUTE** — the landed twin
W2-B's `blockPairLetter_liveCapacityChart` verbatim under this module's
roof. -/
theorem lineOne_liveCapacityChart_of_blockPairGeometry (M : ℕ) [NeZero M]
    (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          {s j ξ} else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTBlockPairLetterOperator.blockPairLetter_liveCapacityChart M hM ω hω K s
    hfiber hcoheight hweight hline

/-! ## §7 Receipts (the audit law: `#check` + `#print axioms` everywhere) -/

#check @GSTLineOneFoldSupplyFinal.diagUnit
#check @GSTLineOneFoldSupplyFinal.diagUnit_apply
#check @GSTLineOneFoldSupplyFinal.rotPow
#check @GSTLineOneFoldSupplyFinal.rotPow_cyclic
#check @GSTLineOneFoldSupplyFinal.rotPow_basis_cyclic
#check @GSTLineOneFoldSupplyFinal.rotPow_succ_top
#check @GSTLineOneFoldSupplyFinal.shiftLetter_eq_diagUnit_comp_rotPow
#check @GSTLineOneFoldSupplyFinal.diagUnit_not_isEcs
#check @GSTLineOneFoldSupplyFinal.rotPow_isEcs
#check @GSTLineOneFoldSupplyFinal.lineRotationLetter
#check @GSTLineOneFoldSupplyFinal.lineRotationLetter_cohomologyOperator_lineOneClass
#check @GSTLineOneFoldSupplyFinal.lineRotationLetter_cohomologyOperator_rotPow_lineOneClass
#check @GSTLineOneFoldSupplyFinal.lineRotationLetter_hodgeCompatible
#check @GSTLineOneFoldSupplyFinal.lineRotationLetter_hodgeOperator_basis
#check @GSTLineOneFoldSupplyFinal.blockPairDiagLetter_hodgeOperator_eq
#check @GSTLineOneFoldSupplyFinal.rotLetterList
#check @GSTLineOneFoldSupplyFinal.diagLetterList
#check @GSTLineOneFoldSupplyFinal.hodgeLetterWord_cons
#check @GSTLineOneFoldSupplyFinal.hodgeLetterWord_rotLetterList
#check @GSTLineOneFoldSupplyFinal.hodgeLetterWord_diagLetterList
#check @GSTLineOneFoldSupplyFinal.diagLetterWord_pair_cohomologyOperator
#check @GSTLineOneFoldSupplyFinal.shiftLetter_eq_hodgeLetterWord_diagRotWord
#check @GSTLineOneFoldSupplyFinal.fold_mem_wordSupplySpan_of_diagLetters
#check @GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_diagLetters
#check @GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_diagGeometry_wordRoute
#check @GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_blockPairGeometry
#check @GSTLineOneFoldSupplyFinal.lineOne_fold_supply_M_one_boundary
#check @GSTLineOneFoldSupplyFinal.lineOne_liveCapacityChart_of_wordRoute
#check @GSTLineOneFoldSupplyFinal.lineOne_liveCapacityChart_of_blockPairGeometry

#print axioms GSTLineOneFoldSupplyFinal.diagUnit_apply
#print axioms GSTLineOneFoldSupplyFinal.rotPow_cyclic
#print axioms GSTLineOneFoldSupplyFinal.rotPow_basis_cyclic
#print axioms GSTLineOneFoldSupplyFinal.rotPow_succ_top
#print axioms GSTLineOneFoldSupplyFinal.shiftLetter_eq_diagUnit_comp_rotPow
#print axioms GSTLineOneFoldSupplyFinal.diagUnit_not_isEcs
#print axioms GSTLineOneFoldSupplyFinal.rotPow_isEcs
#print axioms GSTLineOneFoldSupplyFinal.lineRotationLetter
#print axioms GSTLineOneFoldSupplyFinal.lineRotationLetter_cohomologyOperator_lineOneClass
#print axioms GSTLineOneFoldSupplyFinal.lineRotationLetter_cohomologyOperator_rotPow_lineOneClass
#print axioms GSTLineOneFoldSupplyFinal.lineRotationLetter_hodgeCompatible
#print axioms GSTLineOneFoldSupplyFinal.lineRotationLetter_hodgeOperator_basis
#print axioms GSTLineOneFoldSupplyFinal.blockPairDiagLetter_hodgeOperator_eq
#print axioms GSTLineOneFoldSupplyFinal.hodgeLetterWord_cons
#print axioms GSTLineOneFoldSupplyFinal.hodgeLetterWord_rotLetterList
#print axioms GSTLineOneFoldSupplyFinal.hodgeLetterWord_diagLetterList
#print axioms GSTLineOneFoldSupplyFinal.diagLetterWord_pair_cohomologyOperator
#print axioms GSTLineOneFoldSupplyFinal.shiftLetter_eq_hodgeLetterWord_diagRotWord
#print axioms GSTLineOneFoldSupplyFinal.fold_mem_wordSupplySpan_of_diagLetters
#print axioms GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_diagLetters
#print axioms GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_diagGeometry_wordRoute
#print axioms GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_blockPairGeometry
#print axioms GSTLineOneFoldSupplyFinal.lineOne_fold_supply_M_one_boundary
#print axioms GSTLineOneFoldSupplyFinal.lineOne_liveCapacityChart_of_wordRoute
#print axioms GSTLineOneFoldSupplyFinal.lineOne_liveCapacityChart_of_blockPairGeometry

end GSTLineOneFoldSupplyFinal

end -- noncomputable section

/-!
## STRIKE STATUS (R6-B22, hT1 via the composition-strike route)

LANDED HERE: the composed-correction route to the campaign's named
missing lemma — the abstract identity `E_{j+1,j} = E_{j+1,j+1} ∘ ρ^{M-1}`
(§1), the certified rotation letter carried to the chart datum with its
compatibility PROVED (§2), the diagonal block-pair letter receipt
`E_{c,c}` (§3, the W2-B twin at `c' = c`), the word-form realization of
the composed correction at both faces (§4: the `HodgeLetter` word and the
`CycleClassOperatorPair` word), the fold's membership in W5-I's
`WordSupplySpan` (§5), and the CONDITIONAL CONVERSION into the weapon's
single supply span through the `PairwiseCompositeRealized` seam (§6) —
plus the direct-route and boundary restatements so the drop is the
complete hT1 file.

THE TWO OPEN INTERFACES (named, carried openly, never assumed away):
* the B21 S1-B2 diagonal geometry family (per `c : Fin M`, the legs
  `(c, c)`) — OR, on the direct route, B21's off-diagonal rows at
  `(j, j+1)` (W2-B's interface);
* the `PairwiseCompositeRealized` span-conversion seam at the line
  world's weight-1 chart — R6-B16 REFUTED the input at the point/twelve
  worlds' weight 0 and left it OPEN here; the composed route lands the
  full conversion the moment the seam closes, and the direct route
  bypasses the seam entirely.

No `sorry`, no `admit`, no new axioms, no `native_decide`; the CI lane
owns the kernel check. -/
