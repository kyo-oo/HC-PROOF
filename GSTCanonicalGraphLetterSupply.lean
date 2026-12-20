/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W2-D — THE C-2(iii) OPERATOR SUPPLY AT ARBITRARY WORLDS (the true universal frontier)

THE TARGET (GSTUniversalGenuineClosure.lean:265-273, the C-2(iii) row, verbatim):
at an ARBITRARY live chart `(V, p)` of the canonical family
`canonicalGenuineFamilyOf inp`, with a finite fiber basis
`b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)`,
the successor-fold operator supply

    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} => r.1.hodgeOperator r.2))

— the third conjunct of `LiveCapacityChart` (:194-209), the only conjunct the
capacity engine `originalX_cyclic_of_cardinal_capacity`
(GSTCardinalTernaryGeometryReturn.lean:74-97) still misses at a live chart
whose return law and capacity count are already supplied.

The intended letters are the graph correspondences
`GSTCanonicalGenuineFamily.canonicalGraphLetter` (the GREEN adapter from the
justification-spine field G0-D, GSTCanonicalGenuineFamily.lean:275-280).  The
wave-23 strike (GSTLineOneFoldSupply.lean) landed the supply INSTRUMENT at the
one line chart; this module generalizes it to ARBITRARY worlds of the
canonical family and isolates the exact named hypotheses the arbitrary-world
frontier consumes:

* **GL-1 — the graph-letter Hodge liaison** (G0-B dependent): the spine's
  supplied pushforward operators (G0-D) preserve the true rational Hodge
  sectors (G0-B).  NOT derivable from the spine: `GeometricCycleClassSpine`
  (GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92) pins the pushforward
  only against cycle classes (naturality) and says nothing about the Hodge
  sectors off the algebraic range — the zero-spine
  (`zeroCycleClassSpine`, :162-181) satisfies every spine field with the zero
  operator.  This is the FIFTH ARTERY: the same shape as the spine's own
  `principalCut_hodge` (Lefschetz preserves sectors, weight-shifting) but for
  the endomorphism pushforward at fixed weight.  Classically true for the
  genuine instantiation (a degree-0 correspondence acts Hodge-preservingly:
  `f^*` preserves bidegrees, and `f_*` is its Poincaré-dual adjoint), so the
  gate is classical-unimplemented, NOT HC-grade.
* **GL-2 — the shift-letter realization** (HC-grade, the live rank ≥ 2 source
  birth, the chart face of S-2): every shift letter `E_{j+1,j}` of the chart
  basis is the Hodge operator of a Hodge-compatible realized closed
  correspondence — intended: the canonical graph letters.

## What is PROVED here (GREEN, zero gaps, zero new axioms)

* §1 THE CHART MATRIX-UNIT ALGEBRA (abstract, any `Fin (d+1)`-basis):
  `chartMatrixUnit` (read a coordinate, write a basis vector), its value law,
  the unification receipts (`diagLetter`/`shiftLetter` are chart matrix
  units), the δ-composition law `E_{ab} ∘ E_{cd} = δ_{bc} E_{ad}`, the
  matrix-unit DECOMPOSITION of every endomorphism, and THE SPANNING THEOREM:
  the chart matrix units span `⊤` of `Module.End ℚ B`.
* §2 THE DIAGONAL REFUTATION (the audit correction to the composition hint):
  diagonal units compose to diagonal-or-zero; every diagonal-unit combination
  reads `0` under the coordinate functional `T ↦ b.coord 1 (T (b 0))`; the
  fold reads `1`.  Hence the fold lies in NO span of diagonal units NOR of
  their pairwise composites — the `E_{j,j}`-type units ALONE never supply the
  fold; an off-diagonal priming letter is REQUIRED.  (Twin of the ECS
  obstruction, GSTFiniteLineShiftSupply.lean:380-401.)
* §3 THE CANONICAL GRAPH LETTERS AT ARBITRARY WORLDS: the operator receipts
  (the letter's cohomology operator IS the spine's pushforward, `rfl`; its
  native operator IS the genuine pushforward), the GREEN algebraic-sector
  theorem (the graph letters preserve the algebraic Hodge subspace with NO
  Hodge-compatibility hypothesis — the spine's `algebraic_is_hodge` does it),
  the liaison gate GL-1, and the definitional reduction of the graph letters'
  full Hodge compatibility to GL-1.
* §4 THE SUPPLY (the C-2(iii) discharge, conditional on the named gates):
  the shift-letter supply gate GL-2 ⇒ the fold lies in the weapon's span (the
  span triangle, twin of GSTLineOneFoldSupply §2); the graph-letter
  instantiation; the matrix-unit supply ⇒ `SupplySpan = ⊤` (the S-2 spanning
  face); the `LiveCapacityChart` assembly from (i) the return law + (ii) the
  capacity count + (iii) this module's supply — the per-chart C-2 live branch.
* §5 THE COMPOSITION BRIDGE (the audit's warning, enforced): the corpus's
  `comp` constructor closes the supply under composition ONLY through the
  named geometric input `CompositeRealized` (the fiber-product composite is
  NOT a closed immersion in general — GSTCorrespondenceComp.lean:26-40, the
  `Δ ∪ Γ_τ` double-cover refutation; G1/G2/G3, :407-449).  Under
  `PairwiseCompositeRealized` (the corpus's own S1 input) every finite word of
  letters lands in the SINGLE supply span as ONE composite letter; the
  δ-law's concrete instances (two-step lower composites, the diagonal unit as
  upper∘lower) pin the "compositions reach the matrix units" pattern.

NO claim is made that GL-1 or GL-2 holds at any world of the canonical family
except where the corpus already landed it (the finite-line chart via the
block-pair letters; the quadric via the ruling letters — both gated).  This
module is the supply INSTRUMENT at arbitrary worlds plus the named-hypothesis
ledger of the frontier.  Zero `sorry`, zero `admit`, zero new axioms, no
`native_decide`.
-/

import GSTFiniteLineShiftSupply
import GSTCorrespondenceComp
import GSTCanonicalGenuineFamily
import GSTUniversalGenuineClosure

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTPersistentHilbertReturn
open GSTCanonicalGenuineFamily
open GSTQuadricSupplyDischarge
open GSTCorrespondenceComp
open GSTUniversalGenuineClosure

namespace GSTCanonicalGraphLetterSupply

/-! ## §1 The chart matrix-unit algebra (abstract, any finite basis) -/

section Abstract

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE CHART MATRIX UNIT `E_{j,k}`** at a finite basis: read coordinate
`k`, write the basis vector `j`.  The operator form of the letter the supply
frontier must realize.  (`diagLetter` and `shiftLetter` are the diagonal and
lower-adjacent instances — the receipts below.) -/
def chartMatrixUnit {d : ℕ} (b : Module.Basis (Fin (d + 1)) ℚ B)
    (j k : Fin (d + 1)) : Module.End ℚ B :=
  (b.coord k).smulRight (b j)

/-- The chart matrix unit's value law on basis vectors. -/
theorem chartMatrixUnit_apply {d : ℕ} (b : Module.Basis (Fin (d + 1)) ℚ B)
    (j k i : Fin (d + 1)) :
    chartMatrixUnit b j k (b i) = if i = k then b j else 0 := by
  show b.coord k (b i) • b j = _
  by_cases h : i = k
  · rw [if_pos h, GSTFiniteLineShiftSupply.basis_coord_dual b k i, if_pos h.symm,
      one_smul]
  · rw [if_neg h, GSTFiniteLineShiftSupply.basis_coord_dual b k i,
      if_neg (fun hk => h hk.symm), zero_smul]

/-- **UNIFICATION RECEIPT (diagonal).**  The quadric supply module's
`diagLetter` (GSTQuadricSupplyDischarge.lean:77) is the chart matrix unit
`E_{i,i}` at `Fin 2`. -/
theorem diagLetter_eq_chartMatrixUnit (b : Module.Basis (Fin 2) ℚ B) (i : Fin 2) :
    diagLetter b i = chartMatrixUnit b i i := rfl

/-- **UNIFICATION RECEIPT (lower shift).**  The line supply module's
`shiftLetter` (GSTFiniteLineShiftSupply.lean:123) is the chart matrix unit
`E_{j+1,j}`. -/
theorem shiftLetter_eq_chartMatrixUnit {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B)
    (j : Fin n) :
    GSTFiniteLineShiftSupply.shiftLetter b j =
      chartMatrixUnit b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := rfl

/-- **THE δ-COMPOSITION LAW.**  `E_{a,j} ∘ E_{c,k} = δ_{j,c} E_{a,k}`: matrix
units compose to matrix units or zero.  This is the operator-level root of
the "compositions reach all matrix units" pattern — and the reason the
DIAGONAL units alone reach nothing off-diagonal (§2). -/
theorem chartMatrixUnit_comp {d : ℕ} (b : Module.Basis (Fin (d + 1)) ℚ B)
    (a j c k : Fin (d + 1)) :
    (chartMatrixUnit b a j).comp (chartMatrixUnit b c k) =
      if j = c then chartMatrixUnit b a k else 0 := by
  apply Module.Basis.ext b
  intro i
  by_cases hjc : j = c
  · by_cases hik : i = k
    · have hL : ((chartMatrixUnit b a j).comp (chartMatrixUnit b c k)) (b i) = b a := by
        show chartMatrixUnit b a j (chartMatrixUnit b c k (b i)) = b a
        rw [chartMatrixUnit_apply b c k i, if_pos hik, chartMatrixUnit_apply b a j c,
          if_pos hjc.symm]
      have hR : (if j = c then chartMatrixUnit b a k else 0) (b i) = b a := by
        rw [if_pos hjc, chartMatrixUnit_apply b a k i, if_pos hik]
      rw [hL, hR]
    · have hL : ((chartMatrixUnit b a j).comp (chartMatrixUnit b c k)) (b i) = 0 := by
        show chartMatrixUnit b a j (chartMatrixUnit b c k (b i)) = 0
        rw [chartMatrixUnit_apply b c k i, if_neg hik, map_zero]
      have hR : (if j = c then chartMatrixUnit b a k else 0) (b i) = 0 := by
        rw [if_pos hjc, chartMatrixUnit_apply b a k i, if_neg hik]
      rw [hL, hR]
  · have hL : ((chartMatrixUnit b a j).comp (chartMatrixUnit b c k)) (b i) = 0 := by
      show chartMatrixUnit b a j (chartMatrixUnit b c k (b i)) = 0
      rw [chartMatrixUnit_apply b c k i]
      by_cases hik : i = k
      · rw [if_pos hik, chartMatrixUnit_apply b a j c,
          if_neg (fun hc => hjc hc.symm)]
      · rw [if_neg hik, map_zero]
    rw [hL, if_neg hjc, LinearMap.zero_apply]

/-- **THE MATRIX-UNIT DECOMPOSITION.**  Every endomorphism of a finite-basis
module is the double sum of the chart matrix units with the matrix
coefficients `b.coord j (T (b k))`. -/
theorem end_eq_sum_chartMatrixUnits {d : ℕ} (b : Module.Basis (Fin (d + 1)) ℚ B)
    (T : Module.End ℚ B) :
    T = ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
      (b.coord j (T (b k))) • chartMatrixUnit b j k := by
  apply Module.Basis.ext b
  intro i
  have hinner : ∀ j : Fin (d + 1),
      (∑ k : Fin (d + 1), (b.coord j (T (b k))) • chartMatrixUnit b j k) (b i) =
        b.coord j (T (b i)) • b j := by
    intro j
    have hrew : (∑ k : Fin (d + 1), (b.coord j (T (b k))) • chartMatrixUnit b j k) (b i) =
        ∑ k : Fin (d + 1), b.coord j (T (b k)) • (if i = k then b j else 0) := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by
        rw [LinearMap.smul_apply, chartMatrixUnit_apply b j k i]
    rw [hrew, Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro k _ hki
      rw [if_neg (fun h => hki h.symm), smul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ _) hcon
  rw [LinearMap.sum_apply, Finset.sum_congr rfl (fun j _ => hinner j)]
  have hs := b.sum_repr (T (b i))
  simpa only [Module.Basis.coord_apply] using hs

/-- **THE SPANNING THEOREM.**  The chart matrix units of a finite basis span
the FULL endomorphism algebra.  This is the "unit letters of the fiber basis
span the full operator algebra" row of C-2(iii)/S-2: once every chart matrix
unit is realized by a Hodge-compatible letter, the supply span is `⊤`. -/
theorem chartMatrixUnits_span_eq_top {d : ℕ} (b : Module.Basis (Fin (d + 1)) ℚ B) :
    Submodule.span ℚ (Set.range (fun q : Fin (d + 1) × Fin (d + 1) =>
      chartMatrixUnit b q.1 q.2)) = ⊤ := by
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits b T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Set.mem_range_self (j, k))

/-- **THE FOLD IS A SUB-SUM OF THE UNITS.**  The successor fold lies in the
span of the chart matrix units (it is the sum of the lower-adjacent ones) —
the abstract bridge from unit-letter supply to the C-2(iii) conjunct, with
NO composition. -/
theorem fold_mem_span_chartMatrixUnits {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B) :
    successorFold n b b.coord ∈ Submodule.span ℚ (Set.range
      (fun q : Fin (n + 1) × Fin (n + 1) => chartMatrixUnit b q.1 q.2)) := by
  rw [GSTFiniteLineShiftSupply.fold_eq_sum_shiftLetter b]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [shiftLetter_eq_chartMatrixUnit]
  exact Submodule.subset_span (Set.mem_range_self
    (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))

end Abstract

/-! ## §2 The diagonal refutation — the `E_{j,j}`-type units alone never supply the fold -/

section DiagonalRefutation

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **DIAGONAL COMPOSITES STAY DIAGONAL.**  `E_{j,j} ∘ E_{k,k}` is `E_{j,j}`
when `j = k` and zero otherwise — compositions of diagonal units never leave
the diagonal. -/
theorem diagUnits_comp_diag {d : ℕ} (b : Module.Basis (Fin (d + 1)) ℚ B)
    (j k : Fin (d + 1)) :
    (chartMatrixUnit b j j).comp (chartMatrixUnit b k k) =
      if j = k then chartMatrixUnit b j j else 0 := by
  rw [chartMatrixUnit_comp b j j k k]
  by_cases h : j = k
  · rw [if_pos h, if_pos h, h]
  · rw [if_neg h, if_neg h]

/-- Hence every pairwise composite of diagonal units already lies in the span
of the diagonal units themselves. -/
theorem diagUnit_composites_mem_span_diagUnits {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) ℚ B) (j k : Fin (d + 1)) :
    (chartMatrixUnit b j j).comp (chartMatrixUnit b k k) ∈
      Submodule.span ℚ (Set.range (fun i : Fin (d + 1) => chartMatrixUnit b i i)) := by
  rw [diagUnits_comp_diag]
  by_cases h : j = k
  · rw [if_pos h]
    exact Submodule.subset_span (Set.mem_range_self j)
  · rw [if_neg h]
    exact Submodule.zero_mem _

/-- **THE SEPARATING FUNCTIONAL.**  Every element of the span of the diagonal
units reads `0` under `T ↦ b.coord 1 (T (b 0))`. -/
theorem coord_read_zero_of_mem_span_diagUnits {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ B)
    {T : Module.End ℚ B}
    (hT : T ∈ Submodule.span ℚ
      (Set.range (fun i : Fin (n + 1) => chartMatrixUnit b i i))) :
    b.coord (⟨1, by omega⟩ : Fin (n + 1)) (T (b ⟨0, by omega⟩)) = 0 := by
  induction hT using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [chartMatrixUnit_apply b i i ⟨0, by omega⟩]
    by_cases h0 : (⟨0, by omega⟩ : Fin (n + 1)) = i
    · rw [if_pos h0,
        GSTFiniteLineShiftSupply.basis_coord_dual b (⟨1, by omega⟩ : Fin (n + 1)) i,
        if_neg (fun heq => by
          have hv : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans heq.symm)
          norm_num at hv)]
    · rw [if_neg h0, map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_apply, map_add, hx, hy]; ring
  | smul q x _ hx => rw [LinearMap.smul_apply, map_smul, hx, smul_zero]

/-- **THE DIAGONAL REFUTATION.**  The successor fold lies in NO span of the
diagonal units (for `1 ≤ n`): the fold reads `1` under the separating
functional, the diagonal span reads `0`.  Together with
`diagUnit_composites_mem_span_diagUnits`: the `E_{j,j}`-type units and ALL
their pairwise compositions NEVER supply the fold — an off-diagonal priming
letter is REQUIRED.  (The twin of the ECS obstruction,
GSTFiniteLineShiftSupply.lean:380-401, one level sharper: it kills the
diagonal subalgebra, not just the equal-column-sum subalgebra.) -/
theorem fold_not_mem_span_diagUnits {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ B) (hn : 1 ≤ n) :
    successorFold n b b.coord ∉ Submodule.span ℚ
      (Set.range (fun i : Fin (n + 1) => chartMatrixUnit b i i)) := by
  intro hmem
  have hz := coord_read_zero_of_mem_span_diagUnits b hmem
  rw [GSTFiniteLineShiftSupply.fold_apply_first hn b] at hz
  rw [GSTFiniteLineShiftSupply.basis_coord_dual b
    (⟨1, by omega⟩ : Fin (n + 1)) (⟨1, by omega⟩ : Fin (n + 1)), if_pos rfl] at hz
  norm_num at hz

end DiagonalRefutation

/-! ## §3 The canonical graph letters at arbitrary worlds -/

section GraphLetters

variable (inp : ClassicalG0Inputs)

/-- **OPERATOR RECEIPT.**  The canonical graph letter's cohomology operator
IS the spine's supplied pushforward (the `graphRealized` field,
GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:162-173). -/
theorem canonicalGraphLetter_cohomologyOperator
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (f : ComplexSchemeEndomorphism V) :
    (canonicalGraphLetter inp V f p).cohomologyOperator =
      ((inp.spine V).pushforward_naturality p f.hom).cohomologyPushforward := rfl

/-- **NATIVE-SIDE RECEIPT.**  The canonical graph letter's native cycle
operator is the genuine native pushforward of the endomorphism. -/
theorem canonicalGraphLetter_nativeOperator
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (f : ComplexSchemeEndomorphism V) :
    (canonicalGraphLetter inp V f p).geometry.nativeOperator p =
      GSTClassicalHodgeProjectivePointTransport.smoothProjectiveNativePushforward V f.hom p := by
  have h1 : (RealizedFiniteClosedCorrespondence.graphRealized
      (inp.spine V) f).operatorPair.cycleOperator =
      GSTClassicalHodgeProjectivePointTransport.smoothProjectiveNativePushforward V f.hom p :=
    RealizedFiniteClosedCorrespondence.graphRealized_cycleOperator (inp.spine V) f
  have h2 : (canonicalGraphLetter inp V f p).operatorPair.cycleOperator =
      GSTClassicalHodgeProjectivePointTransport.smoothProjectiveNativePushforward V f.hom p :=
    h1
  rw [← RealizedFiniteClosedCorrespondence.operatorPair_cycle (canonicalGraphLetter inp V f p)]
  exact h2

/-- **THE GREEN ALGEBRAIC-SECTOR THEOREM.**  At EVERY world, EVERY canonical
graph letter maps the algebraic Hodge subspace into itself — with NO
Hodge-compatibility hypothesis.  The proof is the spine's own
`algebraic_is_hodge` (G0-D) applied to the pushed cycle: on the algebraic
sector the letter's operator is pinned by naturality, and the pushed cycle's
class is Hodge by the spine.  The graph letters' full Hodge compatibility is
therefore needed ONLY off the algebraic sector — exactly the GL-1 residue. -/
theorem canonicalGraphLetter_maps_algebraicHodgeSubspace
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (f : ComplexSchemeEndomorphism V)
    (alpha : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (halpha : alpha ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p) :
    ∃ beta : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      beta.1 = (canonicalGraphLetter inp V f p).cohomologyOperator alpha.1 ∧
      beta ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p := by
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V (canonicalGenuineFamilyOf inp V) p]
    at halpha
  rcases halpha with ⟨Z, hZ⟩
  refine ⟨⟨(canonicalGraphLetter inp V f p).cohomologyOperator alpha.1, ?_⟩, rfl, ?_⟩
  · rw [← hZ]
    exact ((canonicalGraphLetter inp V f p).cycleClass_natural Z).symm.trans
      (canonical_algebraic_is_hodge inp V p
        ((canonicalGraphLetter inp V f p).geometry.nativeOperator p Z))
  · rw [mem_AlgebraicHodgeSubspace_iff]
    show (canonicalGraphLetter inp V f p).cohomologyOperator alpha.1 ∈
      pointCycleClassSpan p ((canonicalGenuineFamilyOf inp V).cycleClass p)
    rw [← smoothProjective_cycleClass_range_eq_atomic_span V (canonicalGenuineFamilyOf inp V) p]
    refine ⟨(canonicalGraphLetter inp V f p).geometry.nativeOperator p Z, ?_⟩
    rw [← hZ]
    exact (canonicalGraphLetter inp V f p).cycleClass_natural Z

/-- **GL-1 — THE GRAPH-LETTER HODGE LIAISON** (grade: classical-unimplemented).

MISSING INPUT (HYPOTHESIS GL-1): for every world `V`, weight `p`, and actual
scheme endomorphism `f`, the spine's supplied pushforward operator (G0-D)
preserves the true rational Hodge sector (G0-B).  Classically this is the
degree-0-correspondence Hodge law: the graph of an endomorphism is a
codimension-`d` cycle on `V × V` (a `(d,d)`-class), its cohomological action
preserves each bidegree (`f^*` preserves `H^{a,b}`; `f_*` is the Poincaré
adjoint).  The spine does NOT enforce it (the zero spine satisfies every
spine field), so it is a named gate — the pushforward-sector sibling of the
spine's own `principalCut_hodge` artery. -/
def CanonicalGraphLetterHodgeLiaison : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (f : ComplexSchemeEndomorphism V),
    ∀ alpha : RationalSingularCohomology (inp.analytification V) (2 * p),
      alpha ∈ rationalHodgeSubspace (inp.hodgeBigrading V p) →
      ((inp.spine V).pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
        rationalHodgeSubspace (inp.hodgeBigrading V p)

/-- **THE COMPATIBILITY REDUCTION.**  The canonical graph letter's full
Hodge compatibility (the `HodgeCompatible` field demanded by the supply span)
is EXACTLY the GL-1 sector law for its endomorphism — definitional, through
the operator receipt above. -/
theorem canonicalGraphLetter_hodgeCompatible_iff
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (f : ComplexSchemeEndomorphism V) :
    (canonicalGraphLetter inp V f p).HodgeCompatible ↔
      ∀ alpha : RationalSingularCohomology (inp.analytification V) (2 * p),
        alpha ∈ rationalHodgeSubspace (inp.hodgeBigrading V p) →
        ((inp.spine V).pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
          rationalHodgeSubspace (inp.hodgeBigrading V p) := by
  constructor
  · intro h alpha halpha
    exact h ⟨alpha, halpha⟩
  · intro h alpha
    exact h alpha.1 alpha.2

/-- **GL-1 DISCHARGES EVERY GRAPH LETTER'S HODGE COMPATIBILITY.** -/
theorem canonicalGraphLetter_hodgeCompatible_of_liaison
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (f : ComplexSchemeEndomorphism V)
    (h : ∀ alpha : RationalSingularCohomology (inp.analytification V) (2 * p),
      alpha ∈ rationalHodgeSubspace (inp.hodgeBigrading V p) →
      ((inp.spine V).pushforward_naturality p f.hom).cohomologyPushforward alpha ∈
        rationalHodgeSubspace (inp.hodgeBigrading V p)) :
    (canonicalGraphLetter inp V f p).HodgeCompatible :=
  (canonicalGraphLetter_hodgeCompatible_iff inp V p f).2 h

end GraphLetters

/-! ## §4 The supply: the C-2(iii) conjunct at arbitrary live charts -/

variable (inp : ClassicalG0Inputs)

/-- **GL-2 — THE SHIFT-LETTER SUPPLY** (grade: HC-grade — the live rank ≥ 2
source birth, the chart face of S-2, GSTUniversalGenuineClosure.lean:456-465).

MISSING INPUT (HYPOTHESIS GL-2): at the live chart `(V, p)` with finite basis
`b`, every shift letter `E_{j+1,j}` of `b` is the Hodge operator of a
Hodge-compatible realized closed correspondence.  The intended letters are
the canonical graph letters (`CanonicalGraphShiftLetterSupply` below); the
geometric construction of those letters at an arbitrary world is exactly the
open frontier. -/
def CanonicalShiftLetterSupply
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) : Prop :=
  ∀ j : Fin n, ∃ R : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p,
    ∃ hR : R.HodgeCompatible,
      R.hodgeOperator hR = GSTFiniteLineShiftSupply.shiftLetter b j

/-- **THE C-2(iii) DISCHARGE (the span triangle).**  From the shift-letter
supply GL-2, the successor fold of the chart basis lies in the weapon's exact
supply span.  Mechanism (twin of GSTLineOneFoldSupply.lean §2, now at
ARBITRARY charts): the fold is the sum of the shift letters
(`fold_eq_sum_shiftLetter`), each shift letter is a supplied letter operator
(in the span by `Submodule.subset_span` + `Set.mem_range_self`), and the span
is closed under sums (`fold_mem_of_shift_letters`). -/
theorem canonical_fold_supply_of_shiftLetterSupply
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hletters : CanonicalShiftLetterSupply inp V p n b) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have hmem : ∀ j : Fin n,
      GSTFiniteLineShiftSupply.shiftLetter b j ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
              // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) := by
    intro j
    obtain ⟨R, hR, hRop⟩ := hletters j
    rw [← hRop]
    exact Submodule.subset_span (Set.mem_range_self ⟨R, hR⟩)
  exact GSTFiniteLineShiftSupply.fold_mem_of_shift_letters b _
    (fun j => GSTFiniteLineShiftSupply.shiftLetter b j) hmem (fun j => rfl)

/-- The same conjunct in the corpus's named-span spelling (`SupplySpan`,
GSTQuadricSupplyDischarge.lean:44-48; the two forms are `Iff.rfl` per
`residual_supplySpan_iff`, :51-56). -/
theorem canonical_fold_mem_supplySpan_of_shiftLetterSupply
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hletters : CanonicalShiftLetterSupply inp V p n b) :
    successorFold n b b.coord ∈ SupplySpan V (canonicalGenuineFamilyOf inp V) p :=
  canonical_fold_supply_of_shiftLetterSupply inp V p n b hletters

/-- **GL-2, GRAPH-LETTER FORM** — the intended supply: every shift letter of
the chart basis is a canonical graph letter's Hodge operator. -/
def CanonicalGraphShiftLetterSupply
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) : Prop :=
  ∀ j : Fin n, ∃ f : ComplexSchemeEndomorphism V,
    ∃ h : (canonicalGraphLetter inp V f p).HodgeCompatible,
      (canonicalGraphLetter inp V f p).hodgeOperator h =
        GSTFiniteLineShiftSupply.shiftLetter b j

/-- The graph-letter form implies the letter-agnostic gate. -/
theorem canonicalGraphShiftLetterSupply_imp (V : SmoothProjectiveComplexScheme)
    (p n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hletters : CanonicalGraphShiftLetterSupply inp V p n b) :
    CanonicalShiftLetterSupply inp V p n b := by
  intro j
  obtain ⟨f, h, hop⟩ := hletters j
  exact ⟨canonicalGraphLetter inp V f p, h, hop⟩

/-- **THE FUSED SUPPLY THEOREM.**  GL-1 (the liaison) + the operator
identities of a graph-letter family ⇒ the C-2(iii) conjunct: GL-1
manufactures each letter's Hodge-compatibility certificate, the identities
pin the operators, the span triangle lands the fold. -/
theorem canonical_fold_supply_of_liaison_and_graphShifts
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hG1 : CanonicalGraphLetterHodgeLiaison inp)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ h : (canonicalGraphLetter inp V (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp V (f j) p).hodgeOperator h =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp V p n b
    (canonicalGraphShiftLetterSupply_imp inp V p n b
      (fun j => ⟨f j,
        canonicalGraphLetter_hodgeCompatible_of_liaison inp V p (f j) (hG1 V p (f j)),
        hop j _⟩))

/-- **THE `n = 0` VACUITY RECEIPT.**  At a one-dimensional chart the letter
index type is `Fin 0`: the graph-letter supply holds vacuously and the fold
is the empty sum (twin of `shiftLetterSupply_M_one`,
GSTLineOneFoldSupply.lean §1). -/
theorem canonicalGraphShiftLetterSupply_zero
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (b : Module.Basis (Fin (0 + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    CanonicalGraphShiftLetterSupply inp V p 0 b := by
  intro j
  exact absurd j.2 (by omega)

/-- **THE MATRIX-UNIT SUPPLY GATE** — every chart matrix unit is a
Hodge-compatible letter's operator. -/
def CanonicalMatrixUnitLetterSupply
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) : Prop :=
  ∀ q : Fin (n + 1) × Fin (n + 1),
    ∃ R : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR = chartMatrixUnit b q.1 q.2

/-- **THE S-2 SPANNING FACE.**  Matrix-unit letter supply ⇒ the supply span
is the FULL endomorphism algebra: the decomposition
`end_eq_sum_chartMatrixUnits` writes every endomorphism as a double sum of
supplied letter operators.  (This is the spanning premise the BBHS assembler
consumes, GSTHypothesisBBHSAssembler.lean:116-127.) -/
theorem canonical_supplySpan_eq_top_of_matrixUnitLetters
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hunits : CanonicalMatrixUnitLetterSupply inp V p n b) :
    SupplySpan V (canonicalGenuineFamilyOf inp V) p = ⊤ := by
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits b T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨R, hR, hRop⟩ := hunits (j, k)
  rw [← hRop]
  exact Submodule.subset_span (Set.mem_range_self ⟨R, hR⟩)

/-- Hence the fold is supplied under matrix-unit letter supply. -/
theorem canonical_fold_mem_of_matrixUnitLetters
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hunits : CanonicalMatrixUnitLetterSupply inp V p n b) :
    successorFold n b b.coord ∈ SupplySpan V (canonicalGenuineFamilyOf inp V) p := by
  rw [canonical_supplySpan_eq_top_of_matrixUnitLetters inp V p n b hunits]
  simp

/-- **THE CHART ASSEMBLY.**  The full `LiveCapacityChart` at an arbitrary
world of the canonical family from the three C-2 rows: (i) the return law
`hdesc`, (ii) the capacity count `hcap`, (iii) this module's supply
(`hletters`).  This is the per-chart live branch of
`canonical_live_chart_discharge` (GSTUniversalGenuineClosure.lean:277-287). -/
theorem canonical_liveCapacityChart_of_shiftLetterSupply
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hdesc : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hcap : 3 ^ n < Nat.card (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U))
    (hletters : CanonicalShiftLetterSupply inp V p n b) :
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p :=
  ⟨S, J, n, b, U, hdesc, hcap,
    canonical_fold_supply_of_shiftLetterSupply inp V p n b hletters⟩

/-- **THE C-2 CHART ROW.**  The `canonical_live_chart_discharge` disjunct at
one chart, from the three rows. -/
theorem canonical_live_chart_row_of_supply
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hdesc : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hcap : 3 ^ n < Nat.card (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U))
    (hletters : CanonicalShiftLetterSupply inp V p n b) :
    (∃ Z : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p),
        x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
        ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p :=
  Or.inr (canonical_liveCapacityChart_of_shiftLetterSupply inp V p n b S J U hdesc hcap hletters)

/-! ## §5 The composition bridge (span-inclusion is the only bridge) -/

section CompositionBridge

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-- **THE PAIRWISE COMPOSITE SUPPLY.**  If the composite of two
Hodge-compatible letters is realized by a single genuine closed correspondence
(`CompositeRealized`, the corpus's named geometric input — the fiber-product
composite is NOT always a closed immersion,
GSTCorrespondenceComp.lean:26-40), then the composite OPERATOR is the
Hodge operator of a single Hodge-compatible letter — hence in the SINGLE
supply span.  No `ComposedSupplySpan` detour is needed. -/
theorem supplySpan_comp_two
    (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible})
    (hK : CompositeRealized (H := H) r₁.1 r₂.1) :
    (r₁.1.hodgeOperator r₁.2).comp (r₂.1.hodgeOperator r₂.2) ∈ SupplySpan V H p := by
  obtain ⟨K, hK⟩ := hK
  exact SupplySpan_of_letter V H p
    ⟨RealizedFiniteClosedCorrespondence.comp r₁.1 r₂.1 K hK,
      RealizedFiniteClosedCorrespondence.comp_HodgeCompatible r₁.1 r₂.1 r₁.2 r₂.2 K hK,
      RealizedFiniteClosedCorrespondence.comp_hodgeOperator r₁.1 r₂.1 r₁.2 r₂.2 K hK⟩

/-- **THE WORD THEOREM.**  Under the corpus's own named S1 input
`PairwiseCompositeRealized` (every pairwise composite of Hodge-compatible
letters is realized), EVERY finite word of letters lands in the SINGLE supply
span as ONE composite letter: iterate the pairwise bridge along the word
(each composite is itself a Hodge-compatible letter, so the hypothesis
applies again).  The empty word is the diagonal identity letter. -/
theorem supplySpan_of_compositeWord
    (hpair : PairwiseCompositeRealized V H p)
    (W : List {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
    ∃ R : RealizedFiniteClosedCorrespondence V H p,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          (W.map (fun r => r.1.hodgeOperator r.2)).foldr
            (fun L acc => L.comp acc) LinearMap.id := by
  induction W with
  | nil =>
    exact ⟨diagonalRealized (V := V) (H := H) (p := p),
      diagonalRealized_hodgeCompatible (V := V) (H := H) (p := p),
      diagonalRealized_hodgeOperator_id (V := V) (H := H) (p := p)
        (diagonalRealized_hodgeCompatible (V := V) (H := H) (p := p))⟩
  | cons r W ih =>
    obtain ⟨R_W, hR_W, hop_W⟩ := ih
    obtain ⟨K, hK⟩ := hpair r ⟨R_W, hR_W⟩
    refine ⟨RealizedFiniteClosedCorrespondence.comp r.1 R_W K hK,
      RealizedFiniteClosedCorrespondence.comp_HodgeCompatible r.1 R_W r.2 hR_W K hK, ?_⟩
    rw [RealizedFiniteClosedCorrespondence.comp_hodgeOperator r.1 R_W r.2 hR_W K hK,
      hop_W]
    rfl

/-- **THE TWO-STEP LOWER COMPOSITE.**  Two adjacent strictly-lower units
compose to the next strictly-lower unit: `E_{j+2,j+1} ∘ E_{j+1,j} = E_{j+2,j}`
(the δ-law at the staircase).  With `supplySpan_comp_two`: IF the two
adjacent letters are supplied and their composite is realized, the two-step
unit is supplied.  Iterating `chartMatrixUnit_comp` climbs every
strictly-lower unit — the "compositions reach all matrix units" staircase
(the lower shifts reach all strictly-lower units; the upper shifts
symmetrically; the diagonal units are upper∘lower — the next receipt). -/
theorem lowerUnits_two_step {n : ℕ} {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin (n + 1)) ℚ B) (j : Fin n) (hj : j.val + 1 < n) :
    (chartMatrixUnit b (⟨j.val + 2, by omega⟩ : Fin (n + 1))
        (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1))).comp
      (chartMatrixUnit b (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1))
        (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1))) =
      chartMatrixUnit b (⟨j.val + 2, by omega⟩ : Fin (n + 1))
        (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) := by
  rw [chartMatrixUnit_comp, if_pos rfl]

/-- **THE DIAGONAL UNIT IS UPPER ∘ LOWER.**  `E_{j,j+1} ∘ E_{j+1,j} = E_{j,j}`:
the diagonal units are composites of the adjacent upper and lower letters.
Combined with the diagonal refutation (§2) this pins the generation ledger
exactly: diagonal units alone generate nothing off-diagonal; ONE adjacent
(lower+upper) pair generates its diagonal; the lower family generates all
strictly-lower units (the staircase above); the full adjacent family
generates every matrix unit, hence — with `PairwiseCompositeRealized` — the
whole supply span. -/
theorem diagUnit_of_upperLower {n : ℕ} {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin (n + 1)) ℚ B) (j : Fin n) :
    (chartMatrixUnit b (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1))
        (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1))).comp
      (chartMatrixUnit b (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1))
        (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1))) =
      chartMatrixUnit b (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1))
        (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) := by
  rw [chartMatrixUnit_comp, if_pos rfl]

end CompositionBridge

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check chartMatrixUnit
#check chartMatrixUnit_apply
#check diagLetter_eq_chartMatrixUnit
#check shiftLetter_eq_chartMatrixUnit
#check chartMatrixUnit_comp
#check end_eq_sum_chartMatrixUnits
#check chartMatrixUnits_span_eq_top
#check fold_mem_span_chartMatrixUnits
#check diagUnits_comp_diag
#check diagUnit_composites_mem_span_diagUnits
#check coord_read_zero_of_mem_span_diagUnits
#check fold_not_mem_span_diagUnits
#check canonicalGraphLetter_cohomologyOperator
#check canonicalGraphLetter_nativeOperator
#check canonicalGraphLetter_maps_algebraicHodgeSubspace
#check CanonicalGraphLetterHodgeLiaison
#check canonicalGraphLetter_hodgeCompatible_iff
#check canonicalGraphLetter_hodgeCompatible_of_liaison
#check CanonicalShiftLetterSupply
#check canonical_fold_supply_of_shiftLetterSupply
#check canonical_fold_mem_supplySpan_of_shiftLetterSupply
#check CanonicalGraphShiftLetterSupply
#check canonicalGraphShiftLetterSupply_imp
#check canonical_fold_supply_of_liaison_and_graphShifts
#check canonicalGraphShiftLetterSupply_zero
#check CanonicalMatrixUnitLetterSupply
#check canonical_supplySpan_eq_top_of_matrixUnitLetters
#check canonical_fold_mem_of_matrixUnitLetters
#check canonical_liveCapacityChart_of_shiftLetterSupply
#check canonical_live_chart_row_of_supply
#check supplySpan_comp_two
#check supplySpan_of_compositeWord
#check lowerUnits_two_step
#check diagUnit_of_upperLower

#print axioms chartMatrixUnits_span_eq_top
#print axioms end_eq_sum_chartMatrixUnits
#print axioms fold_not_mem_span_diagUnits
#print axioms canonicalGraphLetter_maps_algebraicHodgeSubspace
#print axioms canonicalGraphLetter_hodgeCompatible_iff
#print axioms canonicalGraphLetter_hodgeCompatible_of_liaison
#print axioms canonical_fold_supply_of_shiftLetterSupply
#print axioms canonical_fold_supply_of_liaison_and_graphShifts
#print axioms canonical_supplySpan_eq_top_of_matrixUnitLetters
#print axioms canonical_liveCapacityChart_of_shiftLetterSupply
#print axioms canonical_live_chart_row_of_supply
#print axioms supplySpan_comp_two
#print axioms supplySpan_of_compositeWord
#print axioms lowerUnits_two_step
#print axioms diagUnit_of_upperLower

end GSTCanonicalGraphLetterSupply

end -- noncomputable section

/-!
MODULE STATUS (W2-D — the C-2(iii) operator supply at arbitrary worlds).

The supply INSTRUMENT of GSTLineOneFoldSupply.lean (the weight-one finite-line
chart at `lineDatum`) generalized to EVERY live chart of the canonical family
`canonicalGenuineFamilyOf inp`, with the canonical graph letters
(`canonicalGraphLetter`, the G0-D adapter) as the intended supply and the
exact named-hypothesis ledger of the arbitrary-world frontier:

| Gate | Missing input | Grade | Declared as |
|---|---|---|---|
| GL-1 | the spine pushforward preserves the true Hodge sectors (G0-B ↔ G0-D liaison; the degree-0-correspondence Hodge law) | classical-unimplemented | `CanonicalGraphLetterHodgeLiaison inp` |
| GL-2 | every shift letter of the chart basis realized by a Hodge-compatible letter (the live rank ≥ 2 source birth) | HC-grade | `CanonicalShiftLetterSupply inp V p n b` (graph form: `CanonicalGraphShiftLetterSupply`) |
| S1 | pairwise composite realization (the corpus's own named input) | geometric (G1/G2/G3) | `PairwiseCompositeRealized V H p` (GSTCorrespondenceComp.lean:284-287) |

GREEN unconditionally: the chart matrix-unit algebra + spanning theorem, the
diagonal refutation, the graph-letter operator receipts, the algebraic-sector
compatibility theorem (the graph letters preserve the algebraic Hodge
subspace at EVERY world with NO compatibility hypothesis), the compatibility
reduction (full compatibility ↔ GL-1), and every conditional assembly.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms; the
expected axiom set of every receipt above is
`[propext, Classical.choice, Quot.sound]`.

REGISTRATION NOTE (the push protocol): register as a NEW ROOT of
`GSTHodgeProofSpineLib` after `"GSTLineOneFoldSupply"` (lakefile.toml roots
list) and regenerate the module inventory (scripts/gst-proof/import-map.py)
in the SAME commit.  The import cone adds only existing registered spine
roots (GSTFiniteLineShiftSupply, GSTCorrespondenceComp,
GSTCanonicalGenuineFamily, GSTUniversalGenuineClosure — root-to-root imports,
the corpus's own green pattern); no banned module, no cycle.
-/
