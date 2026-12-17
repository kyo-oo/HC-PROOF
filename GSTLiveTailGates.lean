/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTUniversalGenuineClosure
import GSTOwnerBottSupportLanding
import GSTHodgeOneSidedOrbitBridge

/-!
# THE LIVE TAIL GATES — I-LIVE, I-HEIGHT, MIXED-FINITE-END (Round 2, F-5)

The remaining tail gates of the campaign's price list
(`research/proof-assembly/gst-universal-closure-campaign-2026-12-15.md`,
lines 72-78: I-LETTER, I-SEED, I-LIVE'/I-LIVE, I-MODTATE, I-HEIGHT,
I-RADIX, MIXED-FINITE-END, N5 SURVIVOR-LIVE), attacked at their exact
corpus shapes.  Each gate is either advanced by proven fragments or
reduced to its precise named input.  No gate is claimed as discharged.

## Gate I-HEIGHT (the coniveau-0 height law, HC-grade) — §1

The campaign's HEIGHT-BUDGET LAW (Wave 1): the first-descent route closes
the letter `x` at `ℓ` iff `h_ℓ (g_x) > t + v`.  The corpus's height
machinery (`GSTOwnerBottSupportLanding.lean`, section GenericHeight,
lines 390-436: `coefficient_symbol_lifts_kill_torsion`,
`pow_reduction_zero_iff_division`, `prime_indivisible_no_short_power`)
supplies the chart-relative encoding of the height datum: a reduction
`red : A →+ B` of torsion-free generic cohomology whose kernel is EXACTLY
`ℓ^ν • A` (`hker`), so that `(ℓ^k) • red x = 0 ↔ ∃ y, x = ℓ^(ν-k) • y`.

PROVEN HERE (all zero-gap, one-application compositions of the two
corpus divisibility lemmas):

* `F1HeightReceipt` — the receipt `h_ℓ (g_x) > t + v` in chart form: the
  letter survives every prime-power read up to the budget `t + v`;
* `F1_receipt_of_indivisible_of_budget_excess` — F1 SUFFICIENCY: the
  conjunctive hypothesis set (`ell ≠ 0`, height-`ν` chart `hker`,
  prime-indivisible letter, budget excess `t + v < ν`) that makes
  `prime_indivisible_no_short_power` fire at every `k ≤ t + v`;
* `indivisible_of_F1_receipt_of_full_budget` — F1 NECESSITY: a receipt
  whose budget reaches the last read below the height (`ν - 1 ≤ t + v`)
  forces prime-indivisibility;
* `F1_receipt_iff_indivisible_of_exact_budget` — the two compose to an
  equivalence at the exact budget `t + v = ν - 1`;
* `divisible_of_vanishing_read` — the at-budget obstruction (a vanishing
  read at `k < ν` forces divisibility by `ell`);
* `not_divisible_of_surviving_budget_read` — the explicit budget form: a
  surviving read at the budget level refutes divisibility by
  `ell ^ (ν - (t + v))`;
* `survives_all_reads_iff_indivisible` — the full-height
  characterization (`0 < ν`): surviving every read below `ν` is exactly
  prime-indivisibility.

REMAINING NAMED INPUT I-HEIGHT: the GEOMETRIC height supply — the
identification of the coniveau-0 height `h_ℓ (g_x)` of an actual letter
with such a chart (`ν = h_ℓ (g_x)`, the reduction `red` and its kernel
`hker`), plus the descent budget `t + v`.  The fragments above are the
complete algebraic content of the budget law once that chart is supplied;
they are not a construction of the chart.

## Gate I-LIVE (the live-letter population at residual charts) — §2

The live-chart capacity configuration `LiveCapacityChart`
(`GSTUniversalGenuineClosure.lean:194-210`) carries the capacity count
`3 ^ n < |recurrentLabels|` at a chart with an `(n + 1)`-vector fiber
basis; the capacity engine `units_of_recurrent_capacity`
(`GSTCardinalTernaryCapacity.lean:168-187`) converts it into unit packets.

PROVEN HERE (omega-level arithmetic, each proven):

* `recurrentLabels_card_le_chart_capacity` — the population cap: at an
  `(n + 1)`-vector chart the recurrent-label population is at most the
  full ternary capacity `3 ^ (n + 1)` of the chart's label space;
* `chart_population_window` — the window: the capacity count forces
  `3^n + 1 ≤ |labels| ≤ 3^(n+1)`;
* `chart_rank_lower_bound_of_label_population` — a population above
  `3^m` forces `m ≤ n`;
* `chart_rank_ge_two_of_label_population` — the rank-≥2 supply bound: a
  population above `3` (the FULL ternary capacity of a rank-one chart)
  forces `2 ≤ finrank` — the arithmetic lower bound the rank ≥ 2
  source-birth context consumes;
* `rank_one_capacity_window` — the honest boundary: at a rank-one chart
  (`n = 0`) the capacity count is arithmetically satisfiable (window
  `[2, 3]`), so the count ALONE does not force rank ≥ 2;
* `chart_population_ge_four_of_rank_ge_two` — the population floor at
  rank ≥ 2: for `1 ≤ n` the capacity count forces at least four
  recurrent labels;
* `liveCapacityChart_population_window`, `liveCapacityChart_rank`,
  `liveCapacityChart_unit_supply` — the live-chart packagings: the
  window at a live capacity chart, the chart rank `n + 1`, and the unit
  supply (every basis vector plus a ternary carry lands in the algebraic
  Hodge subspace), composed from the capacity engine.

REMAINING NAMED INPUT I-LIVE: the live-letter population itself — at a
residual chart of rank ≥ 2, an actual world structure whose recurrent
labels exceed `3^n` (equivalently, whose population forces the native
residue space of the algebraic subspace to be full).  The arithmetic
above is the complete consumption side of that count.

## Gate MIXED-FINITE-END (multi-orbit products) — §3

The corpus has NO mixed-finite-end machinery by name (the only `.lean`
mention is the price-list line of `GSTUniversalClosureHodgeSubsumption`).
The finite-end shape in the corpus is the left-finite correspondence
(`FiniteClosedCorrespondence`, `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-101`:
finite left fibers), and the orbit consumer is
`GSTHodgeProofSpine.gst_of_oneSided_candidates`
(`GSTHodgeOneSidedOrbitBridge.lean:84-88`): `(∀ p, ∃ C : OneSidedKrylovCertificate V H p, C.IsKrylovCyclic) → NativeGSTSingleFoldOrbitLaw V H`.

PROVEN HERE (elementary finite-end combinatorics):

* `mixedFiniteEnd_family_finite` — the multi-orbit product family bound:
  a two-letter family whose first letters lie over one source point of a
  left-finite letter and whose second letters lie over the right images
  of the first letters factors through an explicitly FINITE set of
  carrier pairs;
* `mixedFiniteEnd_range_finite` — the range of such a family is finite;
* `mixedFiniteEnd_no_injective_infinite_family` — an infinite family of
  such two-letter chains cannot be jointly injective (the two-letter
  analogue of the corpus's `GSTHodgeProofSpine.no_infinite_left_family`).

REDUCED HERE (named input, not discharged): `MixedFiniteEndInput V H` —
exactly the consumer's hypothesis shape — and its one-line consumption
`nativeSingleFoldOrbitLaw_of_mixedFiniteEndInput`.  What the gate must
supply for the tail assembly: at every weight `p`, a cyclic one-sided
(left-finite) Krylov certificate built from multi-orbit products; the
elementary bounds above are the combinatorial facts any such supply
respects, and they do NOT produce cyclicity.

ZERO placeholder gaps: every declaration below is proven; the named
inputs are explicit `Prop`-valued definitions or quoted hypotheses.
No `sorry`, no new axiom, no kernel-bridging tactic; the expected axiom
set for every receipt is `[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTHilbertFamilyReturn
open GSTCardinalTernaryCapacity
open GSTUniversalGenuineClosure
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale

namespace GSTLiveTailGates

/-! ## §1 The height-budget fragments (gate I-HEIGHT) -/

section HeightBudget

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- **THE F1 RECEIPT (chart form).**  The height-budget receipt
`h_ℓ (g_x) > t + v` in the corpus's chart-relative encoding: the letter
`x` survives every prime-power reduction read up to the budget `t + v`. -/
def F1HeightReceipt (ell : ℕ) (t v : ℕ) (red : A →+ B) (x : A) : Prop :=
  ∀ k ≤ t + v, (ell ^ k) • red x ≠ 0

/-- **F1 SUFFICIENCY (the budget-excess receipt).**  The conjunctive
hypothesis set that makes the corpus prime-power engine
`GSTOwnerBottSupportLanding.prime_indivisible_no_short_power` fire: a
nonzero prime `ell`, a reduction whose kernel is exactly `ell ^ ν • A`
(the height-`ν` chart), a prime-indivisible letter, and the budget
excess `t + v < ν`.  Together they yield the full F1 receipt — the
letter survives every read up to the budget. -/
theorem F1_receipt_of_indivisible_of_budget_excess [IsAddTorsionFree A]
    (ell ν t v : ℕ) (hne : ell ≠ 0) (hbudget : t + v < ν)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (x : A) (hind : ¬∃ y : A, x = ell • y) :
    F1HeightReceipt ell t v red x := by
  show ∀ k ≤ t + v, (ell ^ k) • red x ≠ 0
  intro k hk
  exact GSTOwnerBottSupportLanding.prime_indivisible_no_short_power ell ν k hne
    (by omega) red hker x hind

/-- **F1 NECESSITY (the full-budget receipt).**  If the budget reaches the
last read below the reduction height (`ν - 1 ≤ t + v`, `0 < ν`), then the
F1 receipt forces prime-indivisibility of the letter: a divisible letter
provably has a vanishing read at level `ν - 1`. -/
theorem indivisible_of_F1_receipt_of_full_budget [IsAddTorsionFree A]
    (ell ν t v : ℕ) (hne : ell ≠ 0) (hν : 0 < ν) (hcov : ν - 1 ≤ t + v)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (x : A) (hrec : F1HeightReceipt ell t v red x) :
    ¬∃ y : A, x = ell • y := by
  rintro ⟨y, hy⟩
  have hrec' : ∀ k ≤ t + v, (ell ^ k) • red x ≠ 0 := hrec
  have h1 : ν - (ν - 1) = 1 := by omega
  have h0 : (ell ^ (ν - 1)) • red x = 0 :=
    (GSTOwnerBottSupportLanding.pow_reduction_zero_iff_division
      ell ν (ν - 1) hne (by omega) red hker x).mpr ⟨y, by rw [h1, pow_one]; exact hy⟩
  exact hrec' (ν - 1) hcov h0

/-- **THE F1 EXACT-BUDGET LAW.**  When the budget is exactly the last read
below the height (`t + v = ν - 1`, `0 < ν`), the F1 receipt is EQUIVALENT
to prime-indivisibility: F1's strict inequality is, at the boundary,
exactly the indivisible letters. -/
theorem F1_receipt_iff_indivisible_of_exact_budget [IsAddTorsionFree A]
    (ell ν t v : ℕ) (hne : ell ≠ 0) (hν : 0 < ν) (hb : t + v = ν - 1)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (x : A) :
    F1HeightReceipt ell t v red x ↔ ¬∃ y : A, x = ell • y := by
  constructor
  · intro hrec
    exact indivisible_of_F1_receipt_of_full_budget ell ν t v hne hν
      (by omega) red hker x hrec
  · intro hind
    exact F1_receipt_of_indivisible_of_budget_excess ell ν t v hne
      (by omega) red hker x hind

/-- **THE AT-BUDGET OBSTRUCTION.**  A vanishing read at any level `k < ν`
forces divisibility of the letter by `ell` — the receipt is provably
absent at an at-budget (divisible) letter.  This is the contrapositive
packaging of the corpus division law. -/
theorem divisible_of_vanishing_read [IsAddTorsionFree A]
    (ell ν k : ℕ) (hne : ell ≠ 0) (hk : k < ν)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (x : A) (hz : (ell ^ k) • red x = 0) :
    ∃ y : A, x = ell • y := by
  obtain ⟨y, hy⟩ :=
    (GSTOwnerBottSupportLanding.pow_reduction_zero_iff_division ell ν k hne
      (by omega) red hker x).mp hz
  exact ⟨(ell ^ (ν - k - 1)) • y, by
    rw [smul_smul, ← pow_succ', show ν - k - 1 + 1 = ν - k by omega, ← hy]⟩

/-- **THE EXPLICIT BUDGET NON-DIVISIBILITY.**  A surviving read at the
budget level `t + v ≤ ν` refutes divisibility of the letter by
`ell ^ (ν - (t + v))` — one application of the corpus division law. -/
theorem not_divisible_of_surviving_budget_read [IsAddTorsionFree A]
    (ell ν t v : ℕ) (hne : ell ≠ 0) (hk : t + v ≤ ν)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (x : A) (hrec : (ell ^ (t + v)) • red x ≠ 0) :
    ¬∃ y : A, x = (ell ^ (ν - (t + v))) • y := by
  rintro ⟨y, hy⟩
  exact hrec ((GSTOwnerBottSupportLanding.pow_reduction_zero_iff_division
    ell ν (t + v) hne hk red hker x).mpr ⟨y, hy⟩)

/-- **THE FULL-HEIGHT CHARACTERIZATION.**  At a height-`ν` chart with
`0 < ν`, surviving every read strictly below `ν` is EXACTLY
prime-indivisibility of the letter: the two corpus divisibility lemmas
compose to an equivalence at full height. -/
theorem survives_all_reads_iff_indivisible [IsAddTorsionFree A]
    (ell ν : ℕ) (hne : ell ≠ 0) (hν : 0 < ν)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell ^ ν) • y)
    (x : A) :
    (∀ k, k < ν → (ell ^ k) • red x ≠ 0) ↔ ¬∃ y : A, x = ell • y := by
  constructor
  · intro h hind
    obtain ⟨y, hy⟩ := hind
    have h1 : ν - (ν - 1) = 1 := by omega
    refine h (ν - 1) (by omega) ?_
    refine (GSTOwnerBottSupportLanding.pow_reduction_zero_iff_division
      ell ν (ν - 1) hne (by omega) red hker x).mpr ⟨y, ?_⟩
    rw [h1, pow_one]
    exact hy
  · intro hind k hk
    exact GSTOwnerBottSupportLanding.prime_indivisible_no_short_power
      ell ν k hne hk red hker x hind

end HeightBudget

/-! ## §2 The live-rank arithmetic (gate I-LIVE)

The capacity count of a live chart is `3 ^ n < |recurrentLabels|` at a
chart with an `(n + 1)`-vector fiber basis
(`GSTUniversalGenuineClosure.LiveCapacityChart`).  The lemmas below are
the omega-level arithmetic facts that the rank ≥ 2 source-birth context
consumes; each is proven from the chart's ternary capacity. -/

section LiveRank

variable {S : Type*}
variable {M : Type*} [AddCommGroup M] [Module ℚ M]
variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-- **THE CHART TERNARY CAPACITY (population cap).**  At a chart with an
`(n + 1)`-vector fiber basis, at most `3 ^ (n + 1)` ternary labels exist:
the recurrent-label population is bounded by the full ternary capacity
of the chart's label space. -/
theorem recurrentLabels_card_le_chart_capacity {n : ℕ}
    (small : Set S → Prop) (b : Module.Basis (Fin (n + 1)) ℚ M)
    (U : S → Submodule ℚ M) :
    Nat.card (recurrentLabels small b U) ≤ 3 ^ (n + 1) := by
  have h1 : Nat.card (recurrentLabels small b U) ≤
      Nat.card (Fin (n + 1) → ZMod 3) :=
    Nat.card_le_card_of_injective
      (fun y : recurrentLabels small b U => (y : Fin (n + 1) → ZMod 3))
      (fun u v h => Subtype.ext h)
  have h2 : Nat.card (Fin (n + 1) → ZMod 3) = 3 ^ (n + 1) := by
    simp [Nat.card_eq_fintype_card]
  rw [h2] at h1
  exact h1

/-- **THE POPULATION WINDOW AT A CAPACITY CHART.**  The capacity count
`3^n < |labels|` places the recurrent-label population strictly above
the proper capacity and (by the chart cap) at most the full capacity:
`3^n + 1 ≤ |labels| ≤ 3^(n+1)`. -/
theorem chart_population_window {n : ℕ}
    (small : Set S → Prop) (b : Module.Basis (Fin (n + 1)) ℚ M)
    (U : S → Submodule ℚ M)
    (hcap : 3 ^ n < Nat.card (recurrentLabels small b U)) :
    3 ^ n + 1 ≤ Nat.card (recurrentLabels small b U) ∧
      Nat.card (recurrentLabels small b U) ≤ 3 ^ (n + 1) :=
  ⟨by omega, recurrentLabels_card_le_chart_capacity small b U⟩

/-- **THE RANK LOWER BOUND FROM THE LABEL POPULATION.**  A recurrent-label
population above `3^m` forces `m ≤ n`: the population sits strictly
between the proper capacity `3^n` and the full chart capacity
`3^(n+1)`. -/
theorem chart_rank_lower_bound_of_label_population {n m : ℕ}
    (small : Set S → Prop) (b : Module.Basis (Fin (n + 1)) ℚ M)
    (U : S → Submodule ℚ M)
    (hpop : 3 ^ m < Nat.card (recurrentLabels small b U)) : m ≤ n := by
  have hcap := recurrentLabels_card_le_chart_capacity small b U
  by_contra hmn
  have hle : 3 ^ (n + 1) ≤ 3 ^ m :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **THE RANK-TWO SUPPLY BOUND (population form).**  A recurrent-label
population above `3` — the FULL ternary capacity of a rank-one chart —
forces the fiber rank to be at least two: this is the arithmetic lower
bound the rank ≥ 2 source-birth context consumes. -/
theorem chart_rank_ge_two_of_label_population {n : ℕ}
    (small : Set S → Prop) (b : Module.Basis (Fin (n + 1)) ℚ M)
    (U : S → Submodule ℚ M)
    (hpop : 3 < Nat.card (recurrentLabels small b U)) :
    2 ≤ Module.finrank ℚ M := by
  have h1 : 1 ≤ n :=
    chart_rank_lower_bound_of_label_population (m := 1) small b U
      (by simpa using hpop)
  have hcard : Module.finrank ℚ M = n + 1 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  omega

/-- **THE RANK-ONE BOUNDARY (honest).**  At a rank-one chart (`n = 0`)
the capacity inequality demands a population of two or three labels: the
window `[2, 3]` is arithmetically satisfiable, so the capacity count
alone does NOT force the rank ≥ 2 supply context — a population above
`3` does (`chart_rank_ge_two_of_label_population`). -/
theorem rank_one_capacity_window
    (small : Set S → Prop) (b : Module.Basis (Fin (0 + 1)) ℚ M)
    (U : S → Submodule ℚ M)
    (hcap : 3 ^ 0 < Nat.card (recurrentLabels small b U)) :
    2 ≤ Nat.card (recurrentLabels small b U) ∧
      Nat.card (recurrentLabels small b U) ≤ 3 := by
  have h := chart_population_window (n := 0) small b U hcap
  simpa using h

/-- **THE POPULATION FLOOR AT RANK ≥ 2.**  At a chart index `1 ≤ n` the
capacity count forces at least four recurrent labels (`3^n + 1 ≥ 4`): the
population lower bound the rank ≥ 2 source-birth context starts from. -/
theorem chart_population_ge_four_of_rank_ge_two {n : ℕ}
    (small : Set S → Prop) (b : Module.Basis (Fin (n + 1)) ℚ M)
    (U : S → Submodule ℚ M) (hn : 1 ≤ n)
    (hcap : 3 ^ n < Nat.card (recurrentLabels small b U)) :
    4 ≤ Nat.card (recurrentLabels small b U) := by
  have h1 : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (3 : ℕ) ^ 1 = 3 := Nat.pow_one 3
  rw [h2] at h1
  omega

/-- **THE POPULATION WINDOW AT A LIVE CAPACITY CHART.**  Unpacking the
live-chart capacity configuration of gate C-2: the recurrent-label
population obeys the window `3^n + 1 ≤ |labels| ≤ 3^(n+1)` — in
particular every live capacity chart has at least two recurrent
labels. -/
theorem liveCapacityChart_population_window
    (hlive : LiveCapacityChart V H p) :
    ∃ (n : ℕ) (S : Type) (J : NegligibleWorlds S)
      (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
      (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
      3 ^ n + 1 ≤ Nat.card (recurrentLabels J.negligible b U) ∧
        Nat.card (recurrentLabels J.negligible b U) ≤ 3 ^ (n + 1) := by
  obtain ⟨S, J, n, b, U, hdesc, hcap, hT⟩ := hlive
  refine ⟨n, S, J, b, U, by omega,
    recurrentLabels_card_le_chart_capacity J.negligible b U⟩

/-- **THE LIVE-CHART RANK.**  The fiber basis carried by a live capacity
chart has exactly `n + 1` vectors, so the chart rank is `n + 1`; the
rank ≥ 2 source-birth context is exactly the locus `1 ≤ n` (at rank one
the realized-letter supply is free by
`GSTUniversalClosureHodgeSubsumption.letterSupply_of_fin_one_basis`). -/
theorem liveCapacityChart_rank
    (hlive : LiveCapacityChart V H p) :
    ∃ n : ℕ, Module.finrank ℚ (ClassicalHodgeFiber V H p) = n + 1 := by
  obtain ⟨S, J, n, b, U, hdesc, hcap, hT⟩ := hlive
  exact ⟨n, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

/-- **THE LIVE-CHART UNIT SUPPLY.**  The capacity count of a live
capacity chart forces EVERY unit packet of the chart basis into the
algebraic Hodge subspace (up to a ternary carry): the recurrent labels
land in the native residue space of the algebraic subspace and exceed
its proper capacity.  This is the capacity count's source-birth content
at the live chart, composed from
`GSTCardinalTernaryCapacity.units_of_recurrent_capacity`. -/
theorem liveCapacityChart_unit_supply
    (hlive : LiveCapacityChart V H p) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)),
      ∀ j : Fin (n + 1), ∃ d : Fin (n + 1) → ℤ,
        b j + (3 : ℚ) • GSTCardinalTernaryCapacity.integerPacket b d ∈
          AlgebraicHodgeSubspace V H p := by
  obtain ⟨S, J, n, b, U, hdesc, hcap, hT⟩ := hlive
  exact ⟨n, b, GSTCardinalTernaryCapacity.units_of_recurrent_capacity
    J.negligible J.mono J.natUnion b U (AlgebraicHodgeSubspace V H p) hdesc hcap⟩

end LiveRank

/-! ## §3 The mixed finite-end fragment (gate MIXED-FINITE-END)

The corpus's finite-end shape is the left-finite closed correspondence
(`FiniteClosedCorrespondence`: every left fiber over a genuine point is
finite).  The gate MIXED-FINITE-END (price list: "multi-orbit products")
must supply cyclic certificates built from products of several orbit
letters with at least one finite end.  The consumer's hypothesis shape,
quoted from `GSTHodgeOneSidedOrbitBridge.lean:84-88`:

    theorem gst_of_oneSided_candidates
        (h : ∀ p, ∃ C : OneSidedKrylovCertificate V H p, C.IsKrylovCyclic) :
        NativeGSTSingleFoldOrbitLaw V H

The lemmas below are the elementary finite-end combinatorics such a
supply must respect; the named input itself is reduced, not discharged. -/

section MixedFiniteEnd

variable {V : SmoothProjectiveComplexScheme}

/-- **THE MIXED FINITE-END FAMILY BOUND.**  A two-letter (multi-orbit
product) family whose first letters all lie over ONE source point `x`
of the left-finite letter `K`, and whose second letters lie over the
right images of the first letters through the left-finite letter `L`,
factors through an explicitly FINITE set of carrier pairs — the
finite-end combinatorial bound the multi-orbit tail needs.  Only the
left ends are counted finite; no right-finiteness is imposed. -/
theorem mixedFiniteEnd_family_finite (K L : FiniteClosedCorrespondence V)
    {ι : Type*} (x : V.X)
    (f : ι → K.carrier) (hleft : ∀ i, K.left (f i) = x)
    (g : ι → L.carrier) (hlink : ∀ i, L.left (g i) = K.right (f i)) :
    ∃ s : Finset (K.carrier × L.carrier), ∀ i, (f i, g i) ∈ s := by
  classical
  refine ⟨(K.leftFiberFinset x).biUnion
    (fun a => (L.leftFiberFinset (K.right a)).image (fun b => (a, b))), ?_⟩
  intro i
  refine Finset.mem_biUnion.mpr ⟨f i,
    (K.mem_leftFiberFinset x (f i)).mpr (hleft i), ?_⟩
  exact Finset.mem_image.mpr ⟨g i,
    (L.mem_leftFiberFinset (K.right (f i)) (g i)).mpr (hlink i), rfl⟩

/-- **THE MIXED FINITE-END RANGE IS FINITE.**  The range of a two-letter
chain family over one finite end is finite. -/
theorem mixedFiniteEnd_range_finite (K L : FiniteClosedCorrespondence V)
    {ι : Type*} (x : V.X)
    (f : ι → K.carrier) (hleft : ∀ i, K.left (f i) = x)
    (g : ι → L.carrier) (hlink : ∀ i, L.left (g i) = K.right (f i)) :
    (Set.range fun i => (f i, g i)).Finite := by
  obtain ⟨s, hs⟩ := mixedFiniteEnd_family_finite K L x f hleft g hlink
  refine (Finset.finite_toSet s).subset ?_
  intro q hq
  obtain ⟨i, rfl⟩ := Set.mem_range.mp hq
  exact Finset.mem_coe.mp (hs i)

/-- **NO INFINITE MULTI-ORBIT PRODUCT FAMILY OVER A FINITE END.**  An
infinite family of two-letter chains through a finite left end cannot
be jointly injective — the two-letter analogue of the corpus's
`GSTHodgeProofSpine.no_infinite_left_family` (the single-letter case,
where the first letter family itself is injective over one point). -/
theorem mixedFiniteEnd_no_injective_infinite_family
    (K L : FiniteClosedCorrespondence V) {ι : Type*} [Infinite ι]
    (x : V.X)
    (f : ι → K.carrier) (hleft : ∀ i, K.left (f i) = x)
    (g : ι → L.carrier) (hlink : ∀ i, L.left (g i) = K.right (f i))
    (hf : Function.Injective fun i => (f i, g i)) : False :=
  (Set.infinite_range_of_injective hf).not_finite
    (mixedFiniteEnd_range_finite K L x f hleft g hlink)

/-- **THE NAMED INPUT MIXED-FINITE-END (honest reduction).**  Exactly the
consumer's hypothesis shape (`GSTHodgeProofSpine.gst_of_oneSided_candidates`):
at every weight `p`, a one-sided (left-finite) Krylov certificate whose
orbit is cyclic.  The multi-orbit product content of the gate is the
supply of such certificates from products of several orbit letters with
at least one finite end.  NOT DISCHARGED HERE: the finite-end bounds
above are necessary combinatorial facts for any such supply, and they
do not produce cyclicity. -/
def MixedFiniteEndInput (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat, ∃ C : OneSidedKrylovCertificate V H p, C.IsKrylovCyclic

/-- **THE TAIL CONSUMPTION OF MIXED-FINITE-END.**  One application of the
corpus consumer: the named input implies the native single-fold orbit
law.  This is the precise remaining debt of the gate — nothing weaker
than a cyclic multi-orbit certificate supply closes the tail. -/
theorem nativeSingleFoldOrbitLaw_of_mixedFiniteEndInput
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h : MixedFiniteEndInput V H) : NativeGSTSingleFoldOrbitLaw V H :=
  GSTHodgeProofSpine.gst_of_oneSided_candidates h

end MixedFiniteEnd

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check F1HeightReceipt
#check F1_receipt_of_indivisible_of_budget_excess
#check indivisible_of_F1_receipt_of_full_budget
#check F1_receipt_iff_indivisible_of_exact_budget
#check divisible_of_vanishing_read
#check not_divisible_of_surviving_budget_read
#check survives_all_reads_iff_indivisible
#check recurrentLabels_card_le_chart_capacity
#check chart_population_window
#check chart_rank_lower_bound_of_label_population
#check chart_rank_ge_two_of_label_population
#check rank_one_capacity_window
#check chart_population_ge_four_of_rank_ge_two
#check liveCapacityChart_population_window
#check liveCapacityChart_rank
#check liveCapacityChart_unit_supply
#check mixedFiniteEnd_family_finite
#check mixedFiniteEnd_range_finite
#check mixedFiniteEnd_no_injective_infinite_family
#check MixedFiniteEndInput
#check nativeSingleFoldOrbitLaw_of_mixedFiniteEndInput

#print axioms F1_receipt_of_indivisible_of_budget_excess
#print axioms indivisible_of_F1_receipt_of_full_budget
#print axioms F1_receipt_iff_indivisible_of_exact_budget
#print axioms divisible_of_vanishing_read
#print axioms not_divisible_of_surviving_budget_read
#print axioms survives_all_reads_iff_indivisible
#print axioms recurrentLabels_card_le_chart_capacity
#print axioms chart_population_window
#print axioms chart_rank_lower_bound_of_label_population
#print axioms chart_rank_ge_two_of_label_population
#print axioms rank_one_capacity_window
#print axioms chart_population_ge_four_of_rank_ge_two
#print axioms liveCapacityChart_population_window
#print axioms liveCapacityChart_rank
#print axioms liveCapacityChart_unit_supply
#print axioms mixedFiniteEnd_family_finite
#print axioms mixedFiniteEnd_range_finite
#print axioms mixedFiniteEnd_no_injective_infinite_family
#print axioms nativeSingleFoldOrbitLaw_of_mixedFiniteEndInput

end GSTLiveTailGates
