/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTUniversalGenuineClosure
import GSTStratificationGate
import GSTHilbertToleranceL1

/-!
# THE LIVE-CHART COLLAPSE — C-2 WITHOUT WORLDS (Wave 12, lane 12-a)

The C-2 gate of the universal closure
(`GSTUniversalGenuineClosure.canonical_live_chart_discharge`) asks, at every
non-monogenic live chart of the canonical genuine family, for the FULL cardinal
capacity configuration `LiveCapacityChart`: a world type `S`, a
negligible-world structure `J`, a per-world submodule family `U`, the
arithmetic return law, the ternary recurrent-label capacity
`3 ^ n < |recurrentLabels|`, and the realized successor-fold operator supply.

This module proves the collapse of that configuration to its exact geometric
content, and converts the remaining source-birth demand into the ℓ¹ tolerance
form:

* **THE COLLAPSE** (`liveCapacityChart_iff`).  `LiveCapacityChart V H p` holds
  if and only if some finite basis `b` of the fiber carries the strict
  successor-fold supply AND the chart-level Hodge statement
  `ChartHodgeStatement V H p` holds.  The reverse face is the no-free-lunch
  face, now a construction: ONE world, the coarsest legitimate
  negligible-world structure (`emptyWorlds`: only `∅` is negligible), and the
  constant world family at the algebraic Hodge subspace `A` make the return law
  vacuous (a nonempty supporting world set already places the class in `A`),
  and turn the recurrent-label population into exactly the native ternary
  residue space `D₃(A)` of the algebraic subspace, so the capacity inequality
  `3 ^ n < |labels|` is the certified ternary capacity law — it holds exactly
  when `A = ⊤`, i.e. exactly when the chart-level Hodge statement holds.  The
  world/label apparatus of the gate therefore adds NO strength beyond
  chart-HC plus the operator supply.  The forward face is the green
  capacity-⇒-sources engine plus the certificate orbit trap: a live capacity
  chart yields a Krylov-cyclic certificate whose trapped orbit forces every
  rational Hodge class of the chart into the native image — the chart-level
  Hodge statement is NECESSARY at a live capacity chart, by theorem, not by
  interpretation.

* **THE ℓ¹ TOLERANCE ENGINE** (`exists_cyclic_of_algebraic_l1_tolerance`).
  One genuine algebraic packet within ℓ¹-distance `1` of each fiber basis
  vector, together with the successor-fold supply, produces a Krylov-cyclic
  certificate — the worlds, the label population and the capacity count are
  deleted entirely.  This is the Direction-F tolerance criterion landed at
  the level of cyclicity: exact target-coordinate sources are never demanded.
  The wave-6 ℓ¹-widened finite Hilbert tolerance
  (`GSTHilbertToleranceL1.finiteHilbertTolerance_l1`) forces the algebraic
  Hodge subspace to be everything, the atomic range theorem converts the
  first basis vector into an actual native seed cycle, and the green strict
  native frame (`GSTPersistentHilbertReturn.strictNativeFrame`) compiles the
  certificate from the supplied fold.

* **THE C-2 RESTATEMENT** (`canonical_live_chart_discharge_iff`).  The named
  gate C-2 of the universal closure is EQUIVALENT to: every live chart of the
  canonical family is monogenic or carries (ℓ¹-tolerance algebraic packets
  near each basis vector of a finite fiber basis AND the strict successor-fold
  supply).  Together with the collapse this exhibits the entire classical /
  HC-grade debt of the live-chart frontier in its weakest checkable form: the
  chart-level Hodge statement (whose tolerance form is exactly the ℓ¹
  packets) and the realized operator supply.

Every theorem below is a composition of CI-green pieces only; ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms.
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
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTNativeCodimensionCyclePresentation
open GSTHodgeSingleHypothesisConditional
open GSTHilbertFamilyReturn
open GSTCardinalTernaryCapacity
open GSTPersistentHilbertReturn
open GSTHypothesisBBHSAssembler
open GSTEmptyChartLaw
open GSTWeightZeroUniversalDischarge
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTStratificationGate
open GSTCardinalTernaryGeometryReturn
open GSTHilbertToleranceL1

namespace GSTLiveChartCollapse

/-! ## §1 The coarsest world structure and the residue bridge -/

/-- The coarsest legitimate negligible-world structure: only the empty
world set is negligible.  It satisfies the two closure laws of
`NegligibleWorlds` (monotonicity, countable unions) and therefore licenses
the capacity route at a single constant world family. -/
def emptyWorlds (S : Type*) : NegligibleWorlds S where
  negligible := fun s => s = ∅
  mono := by
    intro s t hst ht
    have hse : s ⊆ (∅ : Set S) := ht ▸ hst
    exact Set.eq_empty_of_subset_empty hse
  natUnion := by
    intro I _ E hE
    show (⋃ i, E i) = ∅
    ext x
    by_cases hx : x ∈ (⋃ i, E i)
    · rw [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      have hEi : E i = ∅ := hE i
      rw [hEi] at hi
      exact absurd hi (by simp)
    · simp [hx]

/-- The ternary native residue space and the radix-3 native radix space are
the same submodule: the residue maps are definitionally equal
(`residue a = fun i => (a i : ZMod 3) = radix 3 a`). -/
theorem nativeResidueSpace_eq_radix {M : Type*} [AddCommGroup M] [Module ℚ M]
    {k : ℕ} (b : Module.Basis (Fin k) ℚ M) (U : Submodule ℚ M) :
    nativeResidueSpace b U = GSTCardinalMixedRadixCapacity.nativeRadixSpace 3 b U := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

/-! ## §2 The collapse of the live-chart capacity configuration -/

/-- **THE LIVE-CHART COLLAPSE.**  The full cardinal capacity configuration of
the C-2 gate (`LiveCapacityChart`) holds at a chart exactly when some finite
basis `b` of the fiber carries the strict successor-fold operator supply AND
the chart-level Hodge statement holds.  The reverse face is the no-free-lunch
construction (one world, `emptyWorlds`, the constant family at the algebraic
Hodge subspace: the return law is vacuous and the capacity inequality is the
certified ternary capacity law at `A = ⊤`).  The forward face is the green
capacity-⇒-sources engine plus the certificate orbit trap. -/
theorem liveCapacityChart_iff (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) :
    LiveCapacityChart V H p ↔
      ∃ (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)),
        (successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))) ∧
        ChartHodgeStatement V H p := by
  constructor
  · rintro ⟨S, J, n, b, U, hdesc, hcap, hT⟩
    obtain ⟨C, hC⟩ :=
      originalX_cyclic_of_cardinal_capacity n J b U hdesc hcap hT
    exact ⟨n, b, hT, (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top V H p).mpr
      (C.algebraicHodgeSubspace_eq_top hC)⟩
  · rintro ⟨n, b, hT, hHC⟩
    have hA : AlgebraicHodgeSubspace V H p = ⊤ :=
      (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top V H p).mp hHC
    refine ⟨Unit, emptyWorlds Unit, n, b,
      fun _ => AlgebraicHodgeSubspace V H p, ?_, ?_, hT⟩
    · -- the return law is vacuous at the coarsest constant world
      intro x hneg
      by_cases hx : x ∈ AlgebraicHodgeSubspace V H p
      · exact hx
      · exfalso
        apply hneg
        change {s : Unit | x ∈ AlgebraicHodgeSubspace V H p} = ∅
        ext s
        simp [hx]
    · -- the capacity count is the certified ternary capacity law at A = ⊤
      have hmem : ∀ v : Fin (n + 1) → ZMod 3,
          v ∈ nativeResidueSpace b (AlgebraicHodgeSubspace V H p) →
          v ∈ recurrentLabels (emptyWorlds Unit).negligible b
              (fun _ : Unit => AlgebraicHodgeSubspace V H p) := by
        intro v hv
        change ¬ (emptyWorlds Unit).negligible
          {s | v ∈ nativeResidueSpace b
            ((fun _ : Unit => AlgebraicHodgeSubspace V H p) s)}
        intro hneg
        change {s : Unit | v ∈ nativeResidueSpace b
            ((fun _ : Unit => AlgebraicHodgeSubspace V H p) s)} = ∅ at hneg
        have hm : () ∈ {s : Unit | v ∈ nativeResidueSpace b
            ((fun _ : Unit => AlgebraicHodgeSubspace V H p) s)} := by
          show v ∈ nativeResidueSpace b (AlgebraicHodgeSubspace V H p)
          exact hv
        rw [hneg] at hm
        exact absurd hm (by simp)
      let f : nativeResidueSpace b (AlgebraicHodgeSubspace V H p) →
          recurrentLabels (emptyWorlds Unit).negligible b
            (fun _ : Unit => AlgebraicHodgeSubspace V H p) :=
        fun v => ⟨v.1, hmem v.1 v.2⟩
      have hf : Function.Injective f := by
        intro a c h
        apply Subtype.ext
        exact congrArg (fun x : recurrentLabels (emptyWorlds Unit).negligible b
            (fun _ : Unit => AlgebraicHodgeSubspace V H p) => x.val) h
      have hle := Nat.card_le_card_of_injective f hf
      have htop : Nat.card
          (nativeResidueSpace b (AlgebraicHodgeSubspace V H p)) = 3 ^ (n + 1) := by
        rw [hA]
        rw [nativeResidueSpace_eq_radix b
          (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p))]
        exact GSTCardinalMixedRadixCapacity.nativeRadix_card_of_top 3 b
      have hfin : (3 : ℕ) ^ (n + 1) ≤
          Nat.card (recurrentLabels (emptyWorlds Unit).negligible b
            (fun _ : Unit => AlgebraicHodgeSubspace V H p)) :=
        htop.symm.trans hle
      calc (3 : ℕ) ^ n < 3 ^ (n + 1) :=
            Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) (Nat.lt_succ_self n)
        _ ≤ Nat.card (recurrentLabels (emptyWorlds Unit).negligible b
              (fun _ : Unit => AlgebraicHodgeSubspace V H p)) := hfin

/-! ## §3 The ℓ¹ tolerance engine (Direction F landed at cyclicity) -/

/-- **CYCLICITY FROM ℓ¹-TOLERANCE PACKETS.**  One genuine algebraic packet
within ℓ¹-distance `1` of each fiber basis vector, together with the strict
successor-fold operator supply, produces a Krylov-cyclic certificate.  The
world system, the label population and the capacity count of the cardinal
route are deleted entirely: the ℓ¹-widened finite Hilbert tolerance forces
the algebraic Hodge subspace to be everything, the atomic range theorem
converts the first basis vector into an actual native seed cycle, and the
green strict native frame compiles the certificate from the supplied fold.
Exact target-coordinate sources are never demanded. -/
theorem exists_cyclic_of_algebraic_l1_tolerance {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hnear : ∀ j : Fin (n + 1), ∃ v ∈ AlgebraicHodgeSubspace V H p,
      ∑ i, |b.repr (b j - v) i| < 1)
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  have hA : AlgebraicHodgeSubspace V H p = ⊤ :=
    finiteHilbertTolerance_l1 n b (AlgebraicHodgeSubspace V H p) hnear
  classical
  have hm : (b 0) ∈ AlgebraicHodgeSubspace V H p := by
    rw [hA]
    trivial
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← GSTClassicalHodgeAtomicSpan.smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  obtain ⟨Z, hZ⟩ := hm
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  let R : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} →
      RealizedFiniteClosedCorrespondence V H p := Subtype.val
  have hR (r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
      (R r).HodgeCompatible := r.property
  obtain ⟨C, _, _, _, hc⟩ := strictNativeFrame n b b.coord hdual R hR hT Z hZ
  exact ⟨C, hc.mpr b.span_eq⟩

/-! ## §4 The C-2 restatement at the canonical genuine family -/

/-- **THE C-2 GATE IN ITS WEAKEST CHECKABLE FORM.**  The named gate C-2 of
the universal closure — every live chart of the canonical family is
monogenic or carries the full cardinal capacity configuration — is
EQUIVALENT to: every live chart is monogenic or carries (a finite fiber
basis with ℓ¹-tolerance algebraic packets near each basis vector AND the
strict successor-fold supply).  The entire world/label/capacity apparatus
of the gate collapses, by `liveCapacityChart_iff` and the ℓ¹ tolerance
engine, to the two faces that carry all its strength: the chart-level Hodge
statement (whose tolerance form is exactly the ℓ¹ packets) and the realized
operator supply. -/
theorem canonical_live_chart_discharge_iff (inp : ClassicalG0Inputs) :
    canonical_live_chart_discharge inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
        (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
        (∃ Z : codimensionCycles V.X p,
          (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
            rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
          ∀ x : RationalSingularCohomology
              (canonicalGenuineFamilyOf inp V).analytification (2 * p),
            x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
            ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
        ∃ (n : Nat)
          (b : Module.Basis (Fin (n + 1)) ℚ
            (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
          (∀ j : Fin (n + 1), ∃ v ∈
              AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p,
            ∑ i, |b.repr (b j - v) i| < 1) ∧
          successorFold n b b.coord ∈
            Submodule.span ℚ (Set.range (fun r :
              {r : RealizedFiniteClosedCorrespondence V
                  (canonicalGenuineFamilyOf inp V) p // r.HodgeCompatible} =>
                r.1.hodgeOperator r.2)) := by
  constructor
  · intro hC2 V p hb
    rcases hC2 V p hb with hmono | hlive
    · exact Or.inl hmono
    · obtain ⟨n, b, hT, hHC⟩ :=
        (liveCapacityChart_iff V (canonicalGenuineFamilyOf inp V) p).mp hlive
      refine Or.inr ⟨n, b, ?_, hT⟩
      have hA : AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p = ⊤ :=
        (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top
          V (canonicalGenuineFamilyOf inp V) p).mp hHC
      intro j
      refine ⟨b j, ?_, ?_⟩
      · rw [hA]
        trivial
      · simp
  · intro hC2' V p hb
    rcases hC2' V p hb with hmono | ⟨n, b, htol, hT⟩
    · exact Or.inl hmono
    · refine Or.inr ((liveCapacityChart_iff V (canonicalGenuineFamilyOf inp V) p).mpr
        ⟨n, b, hT, ?_⟩)
      have hA : AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p = ⊤ :=
        finiteHilbertTolerance_l1 n b _ htol
      exact (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top
        V (canonicalGenuineFamilyOf inp V) p).mpr hA

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check emptyWorlds
#check nativeResidueSpace_eq_radix
#check liveCapacityChart_iff
#check exists_cyclic_of_algebraic_l1_tolerance
#check canonical_live_chart_discharge_iff
#print axioms nativeResidueSpace_eq_radix
#print axioms liveCapacityChart_iff
#print axioms exists_cyclic_of_algebraic_l1_tolerance
#print axioms canonical_live_chart_discharge_iff

end GSTLiveChartCollapse

end -- noncomputable section

/-!
MODULE STATUS (Wave 12, lane 12-a — the live-chart collapse, HYPOTHESIS-FREE
assembly of green pieces).  New content: `emptyWorlds` (the coarsest
negligible-world structure), `nativeResidueSpace_eq_radix` (the definitional
ternary/radix-3 residue bridge), `liveCapacityChart_iff` (the collapse: the
C-2 cardinal capacity configuration ⟺ successor-fold supply ∧ chart-level
Hodge statement — necessity PROVEN via the capacity engine + orbit trap,
sufficiency PROVEN via the coarsest-world construction where the capacity
inequality becomes the certified ternary capacity law at `A = ⊤`),
`exists_cyclic_of_algebraic_l1_tolerance` (the ℓ¹ tolerance engine:
tolerance packets + fold supply ⇒ Krylov-cyclic certificate, no worlds),
`canonical_live_chart_discharge_iff` (the named gate C-2 restated in its
weakest checkable form).  ZERO placeholder tokens, ZERO kernel-bridging
tactics, ZERO new axioms; expected axiom set for every `#print axioms`
receipt above: `[propext, Classical.choice, Quot.sound]`.

REPAIR-ROUND SCAR (round 1, run 48646492716): the local edit pipeline ate
`[h`-prefixed rw/simp bracket sequences while applying partial repairs; the
module was rewritten whole from clean bytes.  Era-scars re-used: the
autoImplicit poison of an un-opened namespace killed `nativeRadixSpace`
(two names live in `GSTCardinalMixedRadixCapacity` and one in
`GSTClassicalHodgeAtomicSpan` — both now referenced fully qualified);
`intro` binds instance-implicit binders in order (`intro I _ E hE`);
`congrArg` elaborates against the expected type, so the projection lambda
must carry the CODOMAIN annotation of the injected function (the corpus
`radix_recurrent_card_le` idiom); `Or.inr (iff).mpr x` parses as
`((Or.inr iff).mpr) x` — parenthesize the `.mpr` application.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT
of `GSTHodgeProofSpineLib` (append `"GSTLiveChartCollapse"` to the roots
list in lakefile.toml) — never a lane 4 entry — and regenerate the module
inventory (scripts/gst-proof/import-map.py) in the SAME commit.  The import
cone here is exactly the union of the cones of three existing spine roots
(GSTUniversalGenuineClosure, GSTStratificationGate, GSTHilbertToleranceL1);
no new module enters any checked lane's closure.
-/
