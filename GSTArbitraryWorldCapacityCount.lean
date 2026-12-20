/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W2-F — THE C-2(ii) CAPACITY COUNT AT ARBITRARY WORLDS

THE TARGET (GSTUniversalGenuineClosure.lean:277-287, live branch of
`canonical_live_chart_discharge`, conjunct (ii) verbatim):

    3 ^ n < Nat.card (recurrentLabels J.negligible b U)

— the unit-digit witness population at an arbitrary live chart of the canonical
family — with its prime-radix twin, the `hcap` conjunct of the terminal weapon
`GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:393-406, the conjunct at :401):

    q ^ n < Nat.card (radixRecurrentLabels q J.negligible b U)

## THE VERDICT OF THIS MODULE: THE COUNT IS FREE.  THE COUNT IS DATA-BLIND.

At EVERY chart of EVERY datum — the canonical family
`canonicalGenuineFamilyOf inp` included — that carries a finite fiber basis,
the capacity count is a THEOREM with zero hypotheses on the geometry.  The
firing label family is the full constant-top family

    S := Unit              (ONE world)
    J := emptyWorlds Unit  (the coarsest legitimate NegligibleWorlds:
                            negligible = (· = ∅), GSTLiveChartCollapse.lean:105)
    U := fun _ => ⊤        (the full-fiber constant world family)

and the recurrent population is the ENTIRE label space `Fin (n+1) → ZMod q`:
`Nat.card = q ^ (n+1)`, one full radix digit above the proper-subspace cutoff
`q ^ n` (`prime_capacity`, GSTCardinalMixedRadixCapacity.lean:165).  The count
consumes from the chart exactly ONE thing: the basis INDEX TYPE `Fin (n+1)`.
It consumes nothing from the bigrading, nothing from the cycle classes,
nothing from the input record, and from the world structure nothing beyond
the `emptyWorlds` closure laws.  The unit-digit witnesses themselves — every
pattern `e_j := fun i => if i = j then 1 else 0` — are recurrent at that
family (`unitDigit_mem_radixRecurrentLabels_top`,
`unitDigit_mem_recurrentLabels_top`, `canonical_unitDigit_witnesses`).

Structural laws landed here (§1), at an ARBITRARY world system `(S, J, U)`:

* THE CEILING — `Nat.card (radixRecurrentLabels q J.negligible b U) ≤ q ^ (n+1)`
  for every world type, every negligibility predicate, every per-world family
  (`radixRecurrentLabels_card_le`, instantiated at the canonical datum by
  `canonical_population_ceiling`): no world system at any chart can ever breed
  more labels than the full label space;
* THE COARSEST STRUCTURE MAXIMIZES THE POPULATION — every `NegligibleWorlds`
  declares the empty world set negligible (countable-union law over an empty
  index, `negligible_empty_of_negligibleWorlds`), so `emptyWorlds` is the
  coarsest structure and every `J`-recurrent label of every structure is
  `emptyWorlds`-recurrent (`emptyWorlds_negligible_is_coarsest`,
  `radixRecurrentLabels_subset_emptyWorlds`);
* REFINEMENT LAWS — enlarging the per-world family never destroys recurrent
  labels (`radixRecurrentLabels_subset_of_family_le`); enlarging the
  negligibility predicate never creates them
  (`radixRecurrentLabels_subset_of_negligible_le`).

Hence the fired family — top constant family at the coarsest structure — is the
MAXIMAL population, the ceiling attained; the strict count is its one-digit
margin.  The world apparatus of C-2(ii) carries zero content.

## THE CONSTRUCTORS (§3)

* `canonical_capacity_row_of_finiteness` — the ∃-capacity row of the live
  branch from C-1 finiteness ALONE: conjunct (ii) can never be the
  obstruction at any chart of the canonical family;
* `canonical_primeRecurrentCapacityRow_of_chartHC_and_supply` — the weapon's
  live row (`PrimeRecurrentCapacityRow`, GSTWeaponPackaging.lean:232-244, the
  exact ∃-shape consumed at GSTCardinalTernaryGeometryReturn.lean:396-405) at
  an ARBITRARY canonical chart, from chart-level Hodge content + the fold
  supply;
* `canonical_primeRecurrentCapacityRow_of_rank_one` — at a rank-one chart the
  supply is FREE (the fold at index 0 is the zero operator,
  `line_fold_zero_eq`, GSTWeaponPackaging.lean:312): the row closes from
  chart-level Hodge content alone;
* `canonical_liveCapacityChart_of_chartHC_and_supply` — the ternary
  `LiveCapacityChart` at an arbitrary canonical chart;
* `canonical_cyclic_of_chartHC_and_supply` (prime engine, the strict native
  frame body of GSTCardinalTernaryGeometryReturn.lean:407-420 at arbitrary
  worlds) and `canonical_cyclic_of_chartHC_and_supply_ternary` (one
  application of `originalX_cyclic_of_cardinal_capacity`);
* `canonical_live_chart_discharge_of_chartHC_and_supply` — the C-2 gate from
  chart content + supply;
* THE CAPSTONE `canonical_GSTHypothesis_of_chartHC_and_supply` — the terminal
  weapon `GSTHypothesis_of_prime_recurrent_capacity` FIRES at the canonical
  family from chart-level Hodge content + supply + C-1 finiteness.

## THE OPEN INPUTS, NAMED

* `hHC` — chart-level Hodge content at the canonical datum: every rational
  Hodge class of the chart lies in `AlgebraicHodgeSubspace`.  The G0-B face;
  at the finite-line weight-1 chart it is exactly the `hbig` identification
  seam ledgered in AUDIT-W1G §2.3 (a transport, not a Hodge-content win
  there).  A named hypothesis everywhere below — never a discharged gate.
* `hsup` — the successor-fold operator supply at some finite basis of each
  finite-basis chart: the G0-D letter front (the W1-E lane lands it at the
  finite-line weight-1 chart).
* `hC1` — `canonical_fiber_finiteness`: the classical Betti-finiteness input.

The count contributes NONE of the three: conjunct (ii) is discharged
unconditionally at every finite-basis chart.  The live-chart frontier is
exactly (i) + (iii).

Every theorem below is a composition of CI-green corpus pieces plus core
Mathlib glue.  ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new
axioms; the expected axiom set of every receipt is
`[propext, Classical.choice, Quot.sound]`.
-/

import GSTUniversalGenuineClosure
import GSTCardinalTernaryCapacity
import GSTCardinalMixedRadixCapacity
import GSTCardinalTernaryGeometryReturn
import GSTLiveChartCollapse
import GSTFiniteWorldCapacityChart
import GSTFiniteLineCapacityChart
import GSTWeaponPackaging

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTNativeCodimensionCyclePresentation
open GSTHodgeSingleHypothesisConditional
open GSTStratificationGate
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryCapacity
open GSTCardinalMixedRadixCapacity
open GSTCardinalTernaryGeometryReturn
open GSTFiniteWorldCapacityChart
open GSTFiniteLineCapacityChart
open GSTWeaponPackaging
open GSTCanonicalGenuineFamily
open GSTHilbertFamilyReturn

namespace GSTArbitraryWorldCapacityCount

/-! ## §1 The population laws at an arbitrary world system -/

section PopulationLaws

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- **THE POPULATION CEILING.**  At ANY world type, ANY negligibility
predicate, ANY per-world family, the recurrent radix-`q` label population can
never exceed the full label space `Fin (n+1) → ZMod q`: `Nat.card ≤ q ^ (n+1)`.
The recurrent labels are a subset of the label space, so the valuation
injection counts them against the full Fintype.  The single-world top family
of §2 attains the ceiling. -/
theorem radixRecurrentLabels_card_le {n : ℕ} {q : ℕ} [NeZero q]
    {S : Type*} (small : Set S → Prop)
    (b : Module.Basis (Fin (n + 1)) ℚ W)
    (U : S → Submodule ℚ W) :
    Nat.card (radixRecurrentLabels q small b U) ≤ q ^ (n + 1) := by
  have hinj : Function.Injective
      (Subtype.val : radixRecurrentLabels q small b U → Fin (n + 1) → ZMod q) := by
    intro a c h
    apply Subtype.ext
    exact h
  have hle := Nat.card_le_card_of_injective
    (Subtype.val : radixRecurrentLabels q small b U → Fin (n + 1) → ZMod q) hinj
  have hcard : Nat.card (Fin (n + 1) → ZMod q) = q ^ (n + 1) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card, Finset.prod_const]
  rw [hcard] at hle
  exact hle

/-- **FAMILY REFINEMENT NEVER DESTROYS RECURRENT LABELS.**  Pointwise enlarging
the per-world submodules `U ≤ U'` only enlarges the recurrent population: each
label's supporting world set only grows, and the negligibility predicate is
monotone-decreasing along inclusions (`J.mono`). -/
theorem radixRecurrentLabels_subset_of_family_le {n : ℕ} {q : ℕ} [NeZero q]
    {S : Type*} (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n + 1)) ℚ W)
    (U U' : S → Submodule ℚ W) (hU : ∀ s, U s ≤ U' s) :
    radixRecurrentLabels q J.negligible b U ⊆
      radixRecurrentLabels q J.negligible b U' := by
  intro v hv
  change ¬ J.negligible {s : S | v ∈ nativeRadixSpace q b (U s)} at hv
  have hsub : {s : S | v ∈ nativeRadixSpace q b (U s)} ⊆
      {s : S | v ∈ nativeRadixSpace q b (U' s)} := by
    intro s hs
    rcases hs with ⟨a, ha, rfl⟩
    exact ⟨a, hU s ha, rfl⟩
  change ¬ J.negligible {s : S | v ∈ nativeRadixSpace q b (U' s)}
  intro hneg
  exact hv (J.mono hsub hneg)

/-- **NEGLIGIBILITY REFINEMENT NEVER CREATES RECURRENT LABELS.**  If every
`small`-negligible world set is `small'`-negligible, the `small'`-recurrent
labels are among the `small`-recurrent ones. -/
theorem radixRecurrentLabels_subset_of_negligible_le {n : ℕ} {q : ℕ} [NeZero q]
    {S : Type*} (small small' : Set S → Prop)
    (hle : ∀ t, small t → small' t)
    (b : Module.Basis (Fin (n + 1)) ℚ W)
    (U : S → Submodule ℚ W) :
    radixRecurrentLabels q small' b U ⊆ radixRecurrentLabels q small b U := by
  intro v hv
  change ¬ small' {s : S | v ∈ nativeRadixSpace q b (U s)} at hv
  change ¬ small {s : S | v ∈ nativeRadixSpace q b (U s)}
  intro hneg
  exact hv (hle _ hneg)

/-- **EVERY NEGLIGIBLE-WORLD STRUCTURE KILLS THE EMPTY WORLD SET.**  The
countable-union law over an empty index family: the empty union is the empty
world set, and the hypothesis side is vacuous.  This is the structural fact
that makes `emptyWorlds` the coarsest legitimate structure. -/
theorem negligible_empty_of_negligibleWorlds {S : Type*}
    (J : NegligibleWorlds S) :
    J.negligible (∅ : Set S) := by
  have h : J.negligible (⋃ i : Empty, (fun _ : Empty => (∅ : Set S)) i) :=
    J.natUnion (fun _ : Empty => (∅ : Set S)) (fun i => Empty.elim i)
  have heq : (⋃ i : Empty, (fun _ : Empty => (∅ : Set S)) i) = (∅ : Set S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Empty.elim i
    · intro hx
      exact absurd hx (Set.notMem_empty x)
  rw [heq] at h
  exact h

/-- **`emptyWorlds` IS THE COARSEST NEGLIGIBLE-WORLD STRUCTURE.**  Every
negligible set of `emptyWorlds S` (i.e. the empty world set alone) is
negligible for every `NegligibleWorlds S`. -/
theorem emptyWorlds_negligible_is_coarsest {S : Type*} (J : NegligibleWorlds S) :
    ∀ t : Set S, (emptyWorlds S).negligible t → J.negligible t := by
  intro t ht
  have ht' : t = ∅ := ht
  subst ht'
  exact negligible_empty_of_negligibleWorlds J

/-- **THE COARSEST STRUCTURE BREEDS THE MAXIMAL POPULATION.**  Every
`J`-recurrent label of ANY negligibility structure is `emptyWorlds`-recurrent:
the fired family of §2 — the top constant family at `emptyWorlds` — carries
the population ceiling attained. -/
theorem radixRecurrentLabels_subset_emptyWorlds {n : ℕ} {q : ℕ} [NeZero q]
    {S : Type*} (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n + 1)) ℚ W)
    (U : S → Submodule ℚ W) :
    radixRecurrentLabels q J.negligible b U ⊆
      radixRecurrentLabels q (emptyWorlds S).negligible b U :=
  radixRecurrentLabels_subset_of_negligible_le (emptyWorlds S).negligible
    J.negligible (emptyWorlds_negligible_is_coarsest J) b U

/-- **THE UNIT-DIGIT WITNESSES AT THE TOP FAMILY, RADIX FORM.**  Every unit
residue pattern `e_j` is recurrent at the single-world full-fiber family: the
witness population of C-2(ii) contains all `n+1` unit digits. -/
theorem unitDigit_mem_radixRecurrentLabels_top {n : ℕ} {q : ℕ} [NeZero q]
    (b : Module.Basis (Fin (n + 1)) ℚ W) (j : Fin (n + 1)) :
    (fun i => if i = j then (1 : ZMod q) else 0) ∈
      radixRecurrentLabels q (emptyWorlds Unit).negligible b
        (fun _ : Unit => (⊤ : Submodule ℚ W)) := by
  rw [radix_constant_top_labels q b]
  exact Set.mem_univ _

/-- **THE UNIT-DIGIT WITNESSES AT THE TOP FAMILY, TERNARY FORM.** -/
theorem unitDigit_mem_recurrentLabels_top {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ W) (j : Fin (n + 1)) :
    (fun i => if i = j then (1 : ZMod 3) else 0) ∈
      recurrentLabels (emptyWorlds Unit).negligible b
        (fun _ : Unit => (⊤ : Submodule ℚ W)) := by
  rw [constant_top_labels b ⊤ rfl]
  exact Set.mem_univ _

end PopulationLaws

/-! ## §2 The count at arbitrary worlds of the canonical family -/

section CanonicalCounts

/-- **C-2(ii) AT AN ARBITRARY CANONICAL CHART — THE EXACT TERNARY COUNT.**  At
any world `V`, any weight `p`, any finite fiber basis `b` of the canonical
genuine family's chart, the recurrent ternary label population at the
single-world top family is the ENTIRE label space: exactly `3 ^ (n+1)`
patterns (`constant_top_capacity_count`, GSTFiniteWorldCapacityChart.lean:150,
the corpus's generic top-family count, here at the canonical fiber).  No
hypothesis beyond the basis itself. -/
theorem canonical_ternary_capacity_count (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    Nat.card (recurrentLabels (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)))) = 3 ^ (n + 1) :=
  constant_top_capacity_count b ⊤ rfl

/-- **C-2(ii) AT AN ARBITRARY CANONICAL CHART — THE STRICT COUNT.**  The
capacity conjunct of `LiveCapacityChart`
(GSTUniversalGenuineClosure.lean:205), hence of the live branch of
`canonical_live_chart_discharge` (:277-287), verbatim at the canonical datum:
`3 ^ n < |recurrentLabels|` — by exactly one ternary digit.  FREE at every
finite-basis chart: this conjunct can never be the obstruction. -/
theorem canonical_ternary_capacity (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    3 ^ n < Nat.card (recurrentLabels (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)))) :=
  constant_top_capacity_count_lt b ⊤ rfl

/-- **THE PRIME-RADIX TWIN — THE EXACT COUNT AT AN ARBITRARY CANONICAL CHART.**
`q ^ (n+1)` recurrent radix-`q` labels at the single-world top family, for ANY
radix `q ≠ 0` (`radix_constant_top_capacity_count`,
GSTFiniteLineCapacityChart.lean:248, the corpus's generic row at the canonical
fiber). -/
theorem canonical_prime_capacity_count (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (q : ℕ) [NeZero q] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)))) = q ^ (n + 1) :=
  radix_constant_top_capacity_count q b

/-- **THE PRIME-RADIX TWIN — THE WEAPON'S `hcap` CONJUNCT AT AN ARBITRARY
CANONICAL CHART.**  `q ^ n < q ^ (n+1)` for prime `q`: the capacity conjunct
of `GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:401) at every finite-basis chart of the
canonical family.  FREE. -/
theorem canonical_prime_capacity (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (q : ℕ) [NeZero q]
    [Fact (Nat.Prime q)] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    q ^ n < Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)))) :=
  radix_constant_top_capacity_lt q b

/-- **THE MIXED-RADIX ROW — THE COMPOSITE-RADIX CUTOFF AT AN ARBITRARY
CANONICAL CHART.**  `6 ^ n < 6 ^ (n+1)`: the count feeding the composite-radix
engine `native_top_of_recurrent_mixed_capacity`
(GSTCardinalMixedRadixCapacity.lean:308).  No primality needed — `1 < 6` is
the whole cutoff. -/
theorem canonical_mixed_capacity (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    6 ^ n < Nat.card (radixRecurrentLabels 6 (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)))) := by
  rw [radix_constant_top_capacity_count 6 b]
  exact Nat.pow_lt_pow_right (by decide : 1 < (6 : ℕ)) (Nat.lt_succ_self n)

/-- **THE POPULATION CEILING AT AN ARBITRARY WORLD SYSTEM OVER THE CANONICAL
CHART.**  No world system `(S, J, U)` — arbitrary world type, arbitrary
negligibility structure, arbitrary per-world family — can breed more recurrent
radix-`q` labels at the canonical chart than the single-world top family's
`q ^ (n+1)`. -/
theorem canonical_population_ceiling (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) {S : Type*}
    (J : NegligibleWorlds S) (q : ℕ) [NeZero q] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    Nat.card (radixRecurrentLabels q J.negligible b U) ≤ q ^ (n + 1) :=
  radixRecurrentLabels_card_le J.negligible b U

/-- **THE UNIT-DIGIT WITNESSES AT AN ARBITRARY CANONICAL CHART.**  Every unit
ternary residue pattern is a recurrent label of the canonical chart's top
family — the literal unit-digit witness population of C-2(ii). -/
theorem canonical_unitDigit_witnesses (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (j : Fin (n + 1)) :
    (fun i => if i = j then (1 : ZMod 3) else 0) ∈
      recurrentLabels (emptyWorlds Unit).negligible b
        (fun _ : Unit => (⊤ : Submodule ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :=
  unitDigit_mem_recurrentLabels_top b j

end CanonicalCounts

/-! ## §3 The constructors: the weapon's rows at arbitrary canonical charts -/

/-- **THE CAPACITY ROW OF C-2(ii) FROM C-1 ALONE.**  Finiteness of the fiber
alone already produces the full ∃-capacity row of the live branch — basis,
world family, strict ternary count.  Conjunct (ii) can never be the
obstruction at any chart of the canonical family. -/
theorem canonical_capacity_row_of_finiteness (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hb : ∃ d : ℕ, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
      (U : Unit → Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
      3 ^ n < Nat.card (recurrentLabels (emptyWorlds Unit).negligible b U) := by
  obtain ⟨d, ⟨b⟩⟩ := hb
  exact ⟨d, b, fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
    canonical_ternary_capacity inp V p b⟩

/-- **THE WEAPON'S LIVE ROW AT AN ARBITRARY CANONICAL CHART.**  The
`PrimeRecurrentCapacityRow` of the terminal weapon
(GSTWeaponPackaging.lean:232-244 — the exact ∃-shape consumed by
`GSTHypothesis_of_prime_recurrent_capacity`) at the canonical datum, from the
chart-level Hodge content and the fold supply.  The descent conjunct is the
chart content at the full-fiber family; the capacity conjunct is
`canonical_prime_capacity`; the supply conjunct is the named front. -/
theorem canonical_primeRecurrentCapacityRow_of_chartHC_and_supply
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (q : ℕ) [NeZero q]
    [Fact (Nat.Prime q)]
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hHC : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (canonicalGenuineFamilyOf inp V) p :=
  ⟨n, b, fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
    fun x _ => hHC x, canonical_prime_capacity inp V p q b, hT⟩

/-- **THE RANK-ONE ROW: THE SUPPLY IS FREE.**  At a rank-one finite-basis chart
the fold index is `0` and the successor fold is the zero operator
(`line_fold_zero_eq`, GSTWeaponPackaging.lean:312), so the weapon's live row
follows from chart-level Hodge content ALONE — zero supply hypothesis. -/
theorem canonical_primeRecurrentCapacityRow_of_rank_one
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (q : ℕ) [NeZero q]
    [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (0 + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hHC : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p) :
    PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (canonicalGenuineFamilyOf inp V) p := by
  refine ⟨0, b, fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
    fun x _ => hHC x, canonical_prime_capacity inp V p q b, ?_⟩
  rw [line_fold_zero_eq b]
  exact Submodule.zero_mem _

/-- **THE TERNARY LIVE CAPACITY CHART AT AN ARBITRARY CANONICAL CHART.**  The
generic constructor `liveCapacityChart_of_algebraic_top_and_supply`
(GSTFiniteWorldCapacityChart.lean:230-244) at the canonical datum: chart-level
Hodge content (as `AlgebraicHodgeSubspace = ⊤`) plus the supply give the full
`LiveCapacityChart` existential. -/
theorem canonical_liveCapacityChart_of_chartHC_and_supply
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hHC : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p :=
  liveCapacityChart_of_algebraic_top_and_supply V (canonicalGenuineFamilyOf inp V) p n b
    ((Submodule.eq_top_iff').mpr hHC) hT

/-- **THE PER-CHART CYCLIC CERTIFICATE, PRIME ENGINE.**  The strict native
frame compiles the weapon's row into a Krylov-cyclic certificate at the
canonical chart — the body of `GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:407-420), executed at an ARBITRARY
world of the canonical family. -/
theorem canonical_cyclic_of_chartHC_and_supply
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (q : ℕ) [NeZero q]
    [Fact (Nat.Prime q)]
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hHC : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) p,
      C.IsKrylovCyclic := by
  classical
  obtain ⟨Z, hZ⟩ := originalX_sources_of_prime_capacity n q (emptyWorlds Unit) b
    (fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)))
    (fun x _ => hHC x) (canonical_prime_capacity inp V p q b) (b 0)
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  let R : {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
      // r.HodgeCompatible} →
      RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p := Subtype.val
  have hR (r : {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
      // r.HodgeCompatible}) : (R r).HodgeCompatible := r.property
  obtain ⟨C, _, _, _, hc⟩ := strictNativeFrame n b b.coord hdual R hR hT Z hZ
  exact ⟨C, hc.mpr b.span_eq⟩

/-- **THE PER-CHART CYCLIC CERTIFICATE, TERNARY ENGINE.**  One application of
`originalX_cyclic_of_cardinal_capacity`
(GSTCardinalTernaryGeometryReturn.lean:74-97) at the canonical chart. -/
theorem canonical_cyclic_of_chartHC_and_supply_ternary
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hHC : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) p,
      C.IsKrylovCyclic :=
  originalX_cyclic_of_cardinal_capacity n (emptyWorlds Unit) b
    (fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)))
    (fun x _ => hHC x) (canonical_ternary_capacity inp V p b) hT

/-- **THE C-2 GATE FROM CHART CONTENT + SUPPLY.**  Under chart-level Hodge
content at every chart and a supplied fold at every finite-basis chart, the
named gate `canonical_live_chart_discharge` holds outright — the monogenic
disjunct is never needed.  The capacity conjunct inside is
`canonical_ternary_capacity` (§2), free. -/
theorem canonical_live_chart_discharge_of_chartHC_and_supply
    (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hHC : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ)
      (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p),
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hsup : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      (∃ d : ℕ, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) →
      ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
                // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))) :
    canonical_live_chart_discharge inp := by
  intro V p hb
  obtain ⟨n, b, hT⟩ := hsup V p hb
  exact Or.inr (canonical_liveCapacityChart_of_chartHC_and_supply inp V p n b (hHC V p) hT)

/-- **THE CAPSTONE.  THE TERMINAL WEAPON FIRES AT THE CANONICAL FAMILY.**
Given

* `hC1` — the classical Betti-finiteness input (`canonical_fiber_finiteness`),
* `hHC` — chart-level Hodge content at every chart of the canonical family
  (every rational Hodge class of the chart is algebraic),
* `hsup` — a supplied successor fold on some finite basis of every
  finite-basis chart,

the weapon `GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:393-406) fires and yields the universal
GST hypothesis for the canonical genuine family.  Dead charts close through
the weapon's own disjunct I; live charts close through the constructed row of
§3 — whose capacity conjunct is the FREE count of §2.  The entire world/label
apparatus of the weapon's hypothesis is discharged; the named inputs are
exactly chart content, supply, finiteness. -/
theorem canonical_GSTHypothesis_of_chartHC_and_supply
    (inp : ClassicalG0Inputs) (q : ℕ) [NeZero q] [Fact (Nat.Prime q)]
    (hC1 : canonical_fiber_finiteness inp)
    (hHC : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ)
      (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p),
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hsup : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      (∃ d : ℕ, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) →
      ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
                // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))) :
    GSTHodgeProofSpine.GSTHypothesis (canonicalGenuineFamilyOf inp) :=
  GSTCardinalTernaryGeometryReturn.GSTHypothesis_of_prime_recurrent_capacity
    (canonicalGenuineFamilyOf inp) q (emptyWorlds Unit)
    (fun V p => by
      rcases hC1 V p with hsub | hb
      · exact Or.inl hsub
      · obtain ⟨n, b, hT⟩ := hsup V p hb
        exact Or.inr (canonical_primeRecurrentCapacityRow_of_chartHC_and_supply
          inp V p q n b (hHC V p) hT))

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check radixRecurrentLabels_card_le
#check radixRecurrentLabels_subset_of_family_le
#check radixRecurrentLabels_subset_of_negligible_le
#check negligible_empty_of_negligibleWorlds
#check emptyWorlds_negligible_is_coarsest
#check radixRecurrentLabels_subset_emptyWorlds
#check unitDigit_mem_radixRecurrentLabels_top
#check unitDigit_mem_recurrentLabels_top
#check canonical_ternary_capacity_count
#check canonical_ternary_capacity
#check canonical_prime_capacity_count
#check canonical_prime_capacity
#check canonical_mixed_capacity
#check canonical_population_ceiling
#check canonical_unitDigit_witnesses
#check canonical_capacity_row_of_finiteness
#check canonical_primeRecurrentCapacityRow_of_chartHC_and_supply
#check canonical_primeRecurrentCapacityRow_of_rank_one
#check canonical_liveCapacityChart_of_chartHC_and_supply
#check canonical_cyclic_of_chartHC_and_supply
#check canonical_cyclic_of_chartHC_and_supply_ternary
#check canonical_live_chart_discharge_of_chartHC_and_supply
#check canonical_GSTHypothesis_of_chartHC_and_supply
#print axioms radixRecurrentLabels_card_le
#print axioms radixRecurrentLabels_subset_of_family_le
#print axioms radixRecurrentLabels_subset_of_negligible_le
#print axioms negligible_empty_of_negligibleWorlds
#print axioms emptyWorlds_negligible_is_coarsest
#print axioms radixRecurrentLabels_subset_emptyWorlds
#print axioms unitDigit_mem_radixRecurrentLabels_top
#print axioms unitDigit_mem_recurrentLabels_top
#print axioms canonical_ternary_capacity_count
#print axioms canonical_ternary_capacity
#print axioms canonical_prime_capacity_count
#print axioms canonical_prime_capacity
#print axioms canonical_mixed_capacity
#print axioms canonical_population_ceiling
#print axioms canonical_unitDigit_witnesses
#print axioms canonical_capacity_row_of_finiteness
#print axioms canonical_primeRecurrentCapacityRow_of_chartHC_and_supply
#print axioms canonical_primeRecurrentCapacityRow_of_rank_one
#print axioms canonical_liveCapacityChart_of_chartHC_and_supply
#print axioms canonical_cyclic_of_chartHC_and_supply
#print axioms canonical_cyclic_of_chartHC_and_supply_ternary
#print axioms canonical_live_chart_discharge_of_chartHC_and_supply
#print axioms canonical_GSTHypothesis_of_chartHC_and_supply

end GSTArbitraryWorldCapacityCount

end -- noncomputable section

/-!
MODULE STATUS (W2-F — the C-2(ii) capacity count at arbitrary worlds).  New
content: the population laws at an arbitrary world system (the ceiling, the
two refinement laws, the coarsest-structure maximality via the empty-index
countable-union law, the unit-digit witness rows), the exact and strict
capacity counts — ternary, prime-radix, mixed-radix — at EVERY finite-basis
chart of the canonical genuine family, and the constructor battery ending in
the capstone: the terminal weapon firing at the canonical family from
chart-level Hodge content + supply + C-1 finiteness, with the capacity count
discharged for free at every live chart.  ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms; expected axiom set for every
`#print axioms` receipt above: `[propext, Classical.choice, Quot.sound]`.

REGISTRATION NOTE for the push protocol: register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTArbitraryWorldCapacityCount"` to the
roots list in lakefile.toml) and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit.  The import cone is the
union of the cones of existing registered roots (GSTUniversalGenuineClosure,
GSTCardinalTernaryCapacity, GSTCardinalMixedRadixCapacity,
GSTCardinalTernaryGeometryReturn, GSTLiveChartCollapse,
GSTFiniteWorldCapacityChart, GSTFiniteLineCapacityChart, GSTWeaponPackaging);
no new module enters any checked lane's closure.
-/
