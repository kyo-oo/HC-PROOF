/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTFinitePointCapacityAssembly
import GSTCardinalTernaryCapacity
import GSTLiveChartCollapse

/-!
# THE FINITE-WORLD CAPACITY CHART — the C-2 conjuncts discharged at the finite-point world

The live-chart capacity configuration `LiveCapacityChart V H p`
(`GSTUniversalGenuineClosure.lean:194-210`) is the exact hypothesis set of the green
capacity-⇒-sources engine `GSTCardinalTernaryGeometryReturn.originalX_cyclic_of_cardinal_capacity`
(`:74-97`): a negligible-world structure `J` on a world type `S`, a finite basis of the
fiber, a per-world submodule family `U`, and THREE conjuncts — (i) the arithmetic
worldtrace return law, (ii) the ternary recurrent-label capacity count
`3 ^ n < |recurrentLabels|`, (iii) the strict successor-fold operator supply.

This module discharges the three conjuncts SEPARATELY and EXPLICITLY (not through the
wave-12 collapse `liveCapacityChart_iff`) at the corpus's finite-point world
`finitePointWorld (M+1)` (`GSTFinitePointCapacityAssembly`), then assembles them and
fires the engine.

## Rows delivered

* §1 (any rational module with a finite basis, any top submodule): at the coarsest
  legitimate negligible-world structure `emptyWorlds Unit` (only `∅` is negligible) and
  the constant world family on a TOP submodule, ALL ternary residue patterns are
  recurrent (`constant_top_labels`), the recurrent population has the EXACT size
  `3 ^ (n+1)` (`constant_top_capacity_count`, hence the strict count), and the
  population escapes every proper ternary residue subspace
  (`constant_top_labels_escape_proper`) — in particular the sharp proper subspace of
  `GSTCardinalTernaryCapacity.capacity_is_sharp`, whose capacity `3 ^ n` is exceeded
  by exactly one ternary digit (`constant_top_capacity_exceeds_sharp`).
* §2 (general `V`): `liveCapacityChart_of_algebraic_top_and_supply` — at an arbitrary
  chart, chart-level algebraicity (`AlgebraicHodgeSubspace V H p = ⊤`) together with
  the successor-fold supply yields the full `LiveCapacityChart` existential, with the
  world family chosen as the single full-fiber world.  This pins the general-`V`
  residual of the C-2 configuration.
* §3 (finite-point world): the three conjuncts at the fat core datum (the public
  definitional copy `fatDatum` of the assembly's private `coreDatum`), the assembled
  `finite_world_live_capacity_chart`, the datum-level transport row, the honest-datum
  instance, and the Krylov-cyclic certificate `finite_world_cyclic_certificate` through
  the fired engine.

## Honesty ledger

* Genuinely discharged at the finite-point world (weight `0`, rank `M+1 ≥ 2` chart):
  (i) the return law — the finite-world content is the chart-level Hodge statement
  `GSTFinitePointCapacityAssembly.coreChartHodge` (every rational Hodge class is its
  own coordinate combination of the genuine point-cycle classes), which gives
  `AlgebraicHodgeSubspace = ⊤`; at the single full-fiber world the return law is
  exactly this statement (`finite_chart_return_law`);
  (ii) the capacity count — the recurrent labels are ALL `3 ^ (M+1)` ternary residue
  patterns (`finite_chart_capacity_count`), so `3 ^ M < 3 ^ (M+1)`;
  (iii) the supply — `coreSuccessorFold_eq_letterSum`: the nilpotent successor fold on
  the point-class basis is the finite sum of the `M` genuine off-diagonal point-pair
  letters' Hodge operators, hence in their span (`finite_chart_fold_supply`).
* General-`V` residual: §2 shows the world/label apparatus contributes NOTHING beyond
  chart-level algebraicity plus the operator supply — the same conclusion as the
  collapse theorem `GSTLiveChartCollapse.liveCapacityChart_iff`, here in explicit
  conjunct form.  The HC-grade content at a general chart remains exactly
  `AlgebraicHodgeSubspace V H p = ⊤` and the strict fold supply.
* This module does NOT claim the C-2 gate `canonical_live_chart_discharge` at any
  positive-weight chart, nor at the canonical genuine family of the finite-point world
  beyond the input-identification premises of the assembly's datum-level rows.  It
  also does not claim a new chart: `GSTFinitePointCapacityAssembly.coreLiveCapacityChart`
  derives the same chart through the collapse; the contribution here is the
  conjunct-by-conjunct derivation, the exact label population and its sharpness gap.

Every theorem below is a composition of CI-green corpus pieces only; ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTStratificationGate
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryCapacity
open GSTCardinalTernaryGeometryReturn
open GSTHypothesisBBHSAssembler
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord
open GSTCanonicalGenuineFamily
open GSTFinitePointCapacityAssembly

namespace GSTFiniteWorldCapacityChart

/-! ## §1 The coarsest constant world family on a top submodule -/

section Generic

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- **ALL TERNARY RESIDUE PATTERNS ARE RECURRENT AT A TOP CONSTANT FAMILY.**  With the
coarsest legitimate negligible-world structure (`emptyWorlds Unit`: only the empty
world set is negligible) and the constant world family `U s = K` on a submodule `K`
that is the whole fiber, every ternary residue label `v : Fin (n+1) → ZMod 3` is
recurrent: its supporting world set is the (nonempty, hence non-negligible) single
world, because the native residue space of the top submodule is the whole label space
(`GSTCardinalMixedRadixCapacity.nativeRadixSpace_of_top` through the residue/radix
bridge `nativeResidueSpace_eq_radix`). -/
theorem constant_top_labels {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ W)
    (K : Submodule ℚ W) (hK : K = ⊤) :
    recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K) = Set.univ := by
  have htop : nativeResidueSpace b K = ⊤ := by
    rw [hK]
    rw [nativeResidueSpace_eq_radix b (⊤ : Submodule ℚ W)]
    exact GSTCardinalMixedRadixCapacity.nativeRadixSpace_of_top 3 b
  have hres : ∀ v : Fin (n + 1) → ZMod 3, v ∈ nativeResidueSpace b K := by
    intro v
    rw [htop]
    exact Submodule.mem_top
  ext v
  constructor
  · intro _
    exact Set.mem_univ v
  · intro _
    show ¬ (emptyWorlds Unit).negligible
      {s : Unit | v ∈ nativeResidueSpace b ((fun _ : Unit => K) s)}
    intro hneg
    change {s : Unit | v ∈ nativeResidueSpace b ((fun _ : Unit => K) s)} = ∅ at hneg
    have hm : () ∈ {s : Unit | v ∈ nativeResidueSpace b ((fun _ : Unit => K) s)} :=
      hres v
    rw [hneg] at hm
    exact absurd hm (by simp)

/-- **THE EXACT CAPACITY COUNT AT A TOP CONSTANT FAMILY.**  The recurrent-label
population of `constant_top_labels` is the entire label space `Fin (n+1) → ZMod 3`,
so its cardinality is exactly `3 ^ (n+1)` — one full ternary digit above the proper-
subspace capacity `3 ^ n` of `GSTCardinalTernaryCapacity.proper_capacity`. -/
theorem constant_top_capacity_count {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ W)
    (K : Submodule ℚ W) (hK : K = ⊤) :
    Nat.card (recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K))
      = 3 ^ (n + 1) := by
  have hmem : ∀ v : Fin (n + 1) → ZMod 3,
      v ∈ recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K) := by
    intro v
    rw [constant_top_labels b K hK]
    exact Set.mem_univ v
  let e : (Fin (n + 1) → ZMod 3) ≃
      recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K) :=
    { toFun := fun v => ⟨v, hmem v⟩
      invFun := fun v => v.1
      left_inv := fun v => rfl
      right_inv := fun v => Subtype.ext rfl }
  rw [← Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

/-- **THE STRICT CAPACITY COUNT (conjunct (ii)) AT A TOP CONSTANT FAMILY.** -/
theorem constant_top_capacity_count_lt {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ W)
    (K : Submodule ℚ W) (hK : K = ⊤) :
    3 ^ n < Nat.card (recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K)) := by
  rw [constant_top_capacity_count b K hK]
  exact Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) (Nat.lt_succ_self n)

/-- **THE RECURRENT POPULATION ESCAPES EVERY PROPER RESIDUE SUBSPACE.**  No proper
`ZMod 3`-subspace `D` of the label space (those are exactly the subspaces of
capacity at most `3 ^ n`, `GSTCardinalTernaryCapacity.proper_capacity`) can contain
the recurrent labels of a top constant family: their population `3 ^ (n+1)` is
strictly larger.  This is the label-level face of the capacity law
`residueSpace_top_of_capacity`: a recurrent population above the proper capacity
forces the whole fiber. -/
theorem constant_top_labels_escape_proper {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ W)
    (K : Submodule ℚ W) (hK : K = ⊤)
    (D : Submodule (ZMod 3) (Fin (n + 1) → ZMod 3)) (hD : D ≠ ⊤) :
    ¬ recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K)
        ⊆ (D : Set (Fin (n + 1) → ZMod 3)) := by
  intro hsub
  have hle : Nat.card (recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K))
      ≤ Nat.card D :=
    Nat.card_le_card_of_injective
      (fun v : recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K) =>
        (⟨v.1, hsub v.2⟩ : D))
      (fun a c h => Subtype.ext
        (congrArg (fun x : D => (x : Fin (n + 1) → ZMod 3)) h))
  rw [constant_top_capacity_count b K hK] at hle
  have hcap : Nat.card D ≤ 3 ^ n := proper_capacity D hD
  have hlt : (3 : ℕ) ^ n < 3 ^ (n + 1) :=
    Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) (Nat.lt_succ_self n)
  omega

/-- **SHARPNESS MEETS THE RECURRENT POPULATION.**  The proper-subspace capacity
`3 ^ n` is attained (`capacity_is_sharp`: some `D ≠ ⊤` carries exactly `3 ^ n`
labels), and even that sharp subspace misses some recurrent label of a top constant
family: the recurrent population exceeds the sharp capacity by exactly one ternary
digit. -/
theorem constant_top_capacity_exceeds_sharp {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ W)
    (K : Submodule ℚ W) (hK : K = ⊤) :
    ∃ D : Submodule (ZMod 3) (Fin (n + 1) → ZMod 3),
      D ≠ ⊤ ∧ Nat.card D = 3 ^ n ∧
        ¬ recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => K)
            ⊆ (D : Set (Fin (n + 1) → ZMod 3)) := by
  obtain ⟨D, hD, hcard⟩ := capacity_is_sharp n
  exact ⟨D, hD, hcard, constant_top_labels_escape_proper b K hK D hD⟩

end Generic

/-! ## §2 The general-`V` face: what the world apparatus contributes at an arbitrary chart -/

/-- **THE FULL CONFIGURATION AT A GENERAL CHART FROM CHART-LEVEL ALGEBRAICITY AND
THE SUPPLY.**  At any chart `(V, H, p)` with a finite fiber basis, if the algebraic
Hodge subspace is the whole fiber (`AlgebraicHodgeSubspace V H p = ⊤`, i.e. the
chart-level Hodge statement) and the successor fold on that basis lies in the span of
the Hodge-compatible realized letters' operators, then the full `LiveCapacityChart`
existential holds: one world (`Unit`), the coarsest negligible-world structure, and
the single full-fiber world family `U s = ⊤`.  The return law is then exactly the
chart-level algebraicity; the capacity count is §1.  Hence the general-`V` residual of
the C-2 configuration is precisely chart-level algebraicity plus the operator
supply — the explicit-conjunct form of the collapse
`GSTLiveChartCollapse.liveCapacityChart_iff`. -/
theorem liveCapacityChart_of_algebraic_top_and_supply
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hA : AlgebraicHodgeSubspace V H p = ⊤)
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    LiveCapacityChart V H p := by
  refine ⟨Unit, emptyWorlds Unit, n, b,
    fun _ : Unit => (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p)), ?_, ?_, hT⟩
  · intro x _
    rw [hA]
    exact Submodule.mem_top
  · exact constant_top_capacity_count_lt b ⊤ rfl

/-! ## §3 The finite-point world -/

section FinitePoint

/-- The fat core datum of the finite-point world: the honest discrete analytification,
a generic bigrading field, and a generic class map.  This is a PUBLIC definitional
copy of the assembly's private `coreDatum` (`GSTFinitePointCapacityAssembly`): the two
abbreviations unfold to the same structure literal, so every `core*` row of the
assembly applies verbatim at `fatDatum`. -/
abbrev fatDatum (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) :
    HodgeBigradedBettiData (finitePointWorld (M+1)) where
  analytification := finitePointAnalytification (M+1)
  hodgeBigrading := hbig
  cycleClass := hcl

/-- **CHART-LEVEL ALGEBRAICITY AT THE FINITE-POINT WORLD.**  At any datum whose
weight-`0` class map is the genuine mass map, the algebraic Hodge subspace of the
weight-`0` chart is the whole fiber: the mass-map decomposition
(`coreChartHodge`: every `H⁰` vector is its own coordinate combination of the `M+1`
genuine point-cycle classes) through `chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`. -/
theorem finite_world_algebraic_top (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    AlgebraicHodgeSubspace (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 = ⊤ :=
  (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top (finitePointWorld (M+1))
    (fatDatum M hbig hcl) 0).mp (coreChartHodge M hbig hcl hcl0)

/-- **(i) THE RETURN LAW AT THE FINITE-POINT WORLD.**  With the single world `Unit`,
the coarsest negligible-world structure, and the full-fiber world family
`U s = ⊤` on the point-class basis chart, every class returned non-negligibly often
(i.e. every class whatsoever) is algebraic: the finite-world content of the return
law is exactly the chart-level Hodge statement `finite_world_algebraic_top`. -/
theorem finite_chart_return_law (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    ∀ x : ClassicalHodgeFiber (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0,
      ¬ (emptyWorlds Unit).negligible
        {s : Unit | x ∈ (fun _ : Unit => (⊤ : Submodule ℚ
          (ClassicalHodgeFiber (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0))) s} →
        x ∈ AlgebraicHodgeSubspace (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 := by
  intro x _
  rw [finite_world_algebraic_top M hbig hcl hcl0]
  exact Submodule.mem_top

/-- **(ii) THE CAPACITY COUNT AT THE FINITE-POINT WORLD — EXACT.**  On the
point-class basis chart (rank `M+1`) with the full-fiber world family, the recurrent
labels are ALL `3 ^ (M+1)` ternary residue patterns; the strict capacity count
`3 ^ M < |recurrentLabels|` of the C-2 gate follows by one ternary digit. -/
theorem finite_chart_capacity_count (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) :
    Nat.card (recurrentLabels (emptyWorlds Unit).negligible (corePointClassBasis M hbig hcl)
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0))))
      = 3 ^ (M + 1) :=
  constant_top_capacity_count _ _ rfl

/-- **(iii) THE SUCCESSOR-FOLD OPERATOR SUPPLY AT THE FINITE-POINT WORLD.**  The
nilpotent successor fold on the point-class basis is the finite sum of the `M`
genuine off-diagonal point-pair letters' Hodge operators
(`coreSuccessorFold_eq_letterSum`), hence lies in the span of the Hodge-compatible
realized letters' operators (`Submodule.sum_mem` plus span membership of each
letter's operator) — the first non-scalar supply row of the corpus, here at the
public fat datum. -/
theorem finite_chart_fold_supply (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    successorFold M (corePointClassBasis M hbig hcl)
        (corePointClassBasis M hbig hcl).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finitePointWorld (M+1))
            (fatDatum M hbig hcl) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  rw [coreSuccessorFold_eq_letterSum M hbig hcl hcl0]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    (Set.mem_range_self (⟨corePointPairLetter M hbig hcl hcl0
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩,
      corePointPairLetter_hodgeCompatible M hbig hcl hcl0
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩⟩ :
      {r : RealizedFiniteClosedCorrespondence (finitePointWorld (M+1))
          (fatDatum M hbig hcl) 0 // r.HodgeCompatible}))

/-- **THE ASSEMBLED LIVE CAPACITY CHART AT THE FINITE-POINT WORLD.**  The full
existential `LiveCapacityChart (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0`,
conjunct by conjunct from `finite_chart_return_law`, `finite_chart_capacity_count`
and `finite_chart_fold_supply`: world type `Unit`, negligible-world structure
`emptyWorlds Unit`, rank `M+1` point-class basis, full-fiber world family. -/
theorem finite_world_live_capacity_chart (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    LiveCapacityChart (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 := by
  refine ⟨Unit, emptyWorlds Unit, M, corePointClassBasis M hbig hcl,
    fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0)),
    finite_chart_return_law M hbig hcl hcl0, ?_,
    finite_chart_fold_supply M hbig hcl hcl0⟩
  rw [finite_chart_capacity_count M hbig hcl]
  exact Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) (Nat.lt_succ_self M)

/-- **THE KRYLOV-CYCLIC CERTIFICATE AT THE FINITE-POINT WORLD (engine fired).**  The
green capacity-⇒-sources engine `originalX_cyclic_of_cardinal_capacity` consumes the
assembled chart and produces a Krylov-cyclic correspondence certificate at the
non-monogenic weight-`0` chart. -/
theorem finite_world_cyclic_certificate (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finitePointWorld (M+1))
        (fatDatum M hbig hcl) 0, C.IsKrylovCyclic := by
  obtain ⟨S, J, n, b, U, hret, hcap, hT⟩ :=
    finite_world_live_capacity_chart M hbig hcl hcl0
  exact originalX_cyclic_of_cardinal_capacity n J b U hret hcap hT

/-- The destructured datum-level engine: the raw variable-equation `subst` melts the
cases-defined transport (`hA := rfl`), after which the fat-core chart applies — the
wave-11 kernel-reducible cast discipline of the assembly's `anyDatum_*` rows. -/
theorem finite_world_live_capacity_chart_engine (M : ℕ)
    (A : AnalytificationData (finitePointWorld (M+1)))
    (hbig : ∀ p : Nat,
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (hclF : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p))
    (hA : A = finitePointAnalytification (M+1))
    (hgenuine : hclF 0 = zeroCycleClassAlong M hA) :
    LiveCapacityChart (finitePointWorld (M+1))
      (⟨A, hbig, hclF⟩ : HodgeBigradedBettiData (finitePointWorld (M+1))) 0 := by
  subst hA
  have hcl0 : hclF 0 = zeroCycleClass (M+1) := hgenuine
  exact finite_world_live_capacity_chart M hbig hclF hcl0

/-- **THE DATUM-LEVEL ROW.**  Any datum of the finite-point world whose
analytification is the honest discrete one and whose weight-`0` class map is the
genuine mass map (transported along the identification) carries the full live
capacity configuration at its weight-`0` chart. -/
theorem finite_world_live_capacity_chart_of_datum (M : ℕ)
    (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (hgenuine : D.cycleClass 0 = zeroCycleClassAlong M hA) :
    LiveCapacityChart (finitePointWorld (M+1)) D 0 := by
  obtain ⟨A, hbig, hclF⟩ := D
  exact finite_world_live_capacity_chart_engine M A hbig hclF hA hgenuine

/-- **THE DATUM-LEVEL CYCLIC CERTIFICATE.** -/
theorem finite_world_cyclic_certificate_of_datum (M : ℕ)
    (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (hgenuine : D.cycleClass 0 = zeroCycleClassAlong M hA) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finitePointWorld (M+1)) D 0,
      C.IsKrylovCyclic := by
  obtain ⟨S, J, n, b, U, hret, hcap, hT⟩ :=
    finite_world_live_capacity_chart_of_datum M D hA hgenuine
  exact originalX_cyclic_of_cardinal_capacity n J b U hret hcap hT

/-- **THE HONEST-DATUM INSTANCE (fully unconditional).**  The honest finite-point
Hodge datum `finitePointHodgeData (M+1)` satisfies the two identification premises
by `rfl`, so its weight-`0` chart carries the explicit live capacity configuration. -/
theorem finitePoint_world_live_capacity_chart_explicit (M : ℕ) :
    LiveCapacityChart (finitePointWorld (M+1)) (finitePointHodgeData (M+1)) 0 :=
  finite_world_live_capacity_chart_of_datum M (finitePointHodgeData (M+1)) rfl rfl

/-- **THE HONEST-DATUM CYCLIC CERTIFICATE (fully unconditional).** -/
theorem finitePoint_world_cyclic_certificate_explicit (M : ℕ) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finitePointWorld (M+1))
        (finitePointHodgeData (M+1)) 0, C.IsKrylovCyclic :=
  finite_world_cyclic_certificate_of_datum M (finitePointHodgeData (M+1)) rfl rfl

end FinitePoint

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check constant_top_labels
#check constant_top_capacity_count
#check constant_top_capacity_count_lt
#check constant_top_labels_escape_proper
#check constant_top_capacity_exceeds_sharp
#check liveCapacityChart_of_algebraic_top_and_supply
#check fatDatum
#check finite_world_algebraic_top
#check finite_chart_return_law
#check finite_chart_capacity_count
#check finite_chart_fold_supply
#check finite_world_live_capacity_chart
#check finite_world_cyclic_certificate
#check finite_world_live_capacity_chart_of_datum
#check finite_world_cyclic_certificate_of_datum
#check finitePoint_world_live_capacity_chart_explicit
#check finitePoint_world_cyclic_certificate_explicit
#print axioms constant_top_labels
#print axioms constant_top_capacity_count
#print axioms constant_top_capacity_count_lt
#print axioms constant_top_labels_escape_proper
#print axioms constant_top_capacity_exceeds_sharp
#print axioms liveCapacityChart_of_algebraic_top_and_supply
#print axioms finite_world_algebraic_top
#print axioms finite_chart_return_law
#print axioms finite_chart_capacity_count
#print axioms finite_chart_fold_supply
#print axioms finite_world_live_capacity_chart
#print axioms finite_world_cyclic_certificate
#print axioms finite_world_live_capacity_chart_of_datum
#print axioms finite_world_cyclic_certificate_of_datum
#print axioms finitePoint_world_live_capacity_chart_explicit
#print axioms finitePoint_world_cyclic_certificate_explicit

end GSTFiniteWorldCapacityChart

end -- noncomputable section
