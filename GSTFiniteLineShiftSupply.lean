import GSTQuadricSupplyDischarge
import GSTQuadricCompositionSupply
import GSTFiniteLineCycleCorrespondence
import GSTFiniteLineClosedImmersion
import GSTFiniteLinePointAlgebra
import GSTFiniteLineHonestHodgeData

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# SWARM-W2-1 — THE FINITE-LINE SHIFT SUPPLY (DRAFT, route (a))

THE TARGET (the terminal weapon's per-chart supply conjunct, weight `p = 1`
line chart of `GSTHypothesis_of_prime_recurrent_capacity`):

    successorFold (M-1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      SupplySpan (finiteLineWorld M) (lineDatum M ω) 1

The fold is the subdiagonal matrix `∑ⱼ E_{j+1,j}` in the point-class basis
`lineOneBasis` (GSTFiniteLineChartBasis.lean:480, `Fin (M-1+1)`-indexed,
aligned with `successorFold (M-1)` WITHOUT reindexing — wave-20's design).

## What this draft contains (file order)

* §1  THE ABSTRACT LETTER ALGEBRA (real code, no gaps): the shift letter
      `E_{j+1,j}`, the fold decomposition `fold_eq_sum_shiftLetter`
      (fold = ∑ shift letters), the trivial `M = 1` row.
* §2  THE REDUCTION (real code): once every shift letter is supplied by a
      Hodge-compatible realized correspondence, the chart supply row
      follows; the chart instantiation is written out as the target.
* §3  THE ECS OBSTRUCTION (real code, no gaps): equal-column-sum operators
      form a ℚ-SUBALGEBRA of `Module.End` (closed under composition AND
      linear combination); the fold is NOT ECS; hence the fold lies in NO
      span of compositions of ECS letters.  THE ROUTE-(b)/COMPOSITION
      VERDICT: DEAD at this chart; genuine new geometry (route (a)) is the
      only route.  The certified rotation letter IS ECS (real code: any
      basis-rotating operator is ECS).
* §4  ROUTE (A) — THE BLOCK-PAIR LETTERS: the component-subscheme cascade,
      as far as the corpus supports.  SUPPORTED (cited corpus facts): the
      atom formula `honestCycleClassOne_atom`, the fiber span receipt
      `lineOneFiber_eq_span`, the basis receipt `lineOneBasis_apply`, the
      closed immersion of the WHOLE world `finiteLine_closedImmersion`,
      the block algebra (`blockProjAt`, `ker_blockProjAt`,
      `lineGenericIdeal`).  THE FIVE NAMED GAPS (A-E): each a precise
      missing-lemma statement; FORBIDDEN to stub with sorry, so every gap
      is a comment carrying the exact statement a future module must
      prove.

## DESIGN CORRECTION over the wave-20 footer (important, read first)

The footer prescribed the pair `(e_c, const)` with the constant right leg
`structure ≫ (a complex point of line r)`.  That right leg is NOT a closed
immersion, and its residue weight at the preimage `t` is
`residueDegree (const_r) t = [κ(t) : ℂ]` — the closed-point rationality pin
(`[κ(x) : ℂ] = 1`, i.e. Zariski's lemma at every closed point), which is
exactly route (b)'s named gap.  The footer's claim "residue weights are
those of a closed immersion (isos)" is achieved instead by the

    BLOCK-PAIR LETTER:  carrier = ℙ¹ (the block source), left leg  = e_c,
                        right leg = e_{c'}  (c' = c + 1 for the shift),

BOTH legs the SAME closed-immersion construction (GAP-A twice).  Then:

* the right leg is a closed immersion, so its residue weights are isos of
  residue fields (`residueDegree = 1`) — GAP-C, a STALK-SURJECTIVITY lemma,
  NOT Zariski's lemma;
* the image point `e_{c'}(t_x)` lies on line `c'`, so its class is
  `pointClass c'` by the atom formula + all-points-on-a-line-share-the-
  class — NO rationality of the source point `x` is ever needed, because
  the class only depends on the LINE;
* the letter's operator is then EXACTLY the matrix unit `E_{c',c}` (weight
  1, no rescaling), and `E_{j+1,j}` for `j : Fin (M-1)` is the shift unit;
* the diagonal variant `(e_c, e_c)` realizes `E_{c,c}` for free; combined
  with the certified rotation `R` (`E_{j+1,j} = E_{j+1,j+1} ∘ R^{M-1}`,
  since `R⁻¹ b_j = b_{j+1}`) it would put the fold in the COMPOSED span —
  but the direct pair `(e_j, e_{j+1})` needs no composition at all: the
  fold lands in the ORDINARY `SupplySpan`.

## Conventions

Real theorems are written to compile against corpus HEAD c057eb4 + the
Mathlib 51e6992 pin; the only delicate steps are the `Fin`-eta /
proof-irrelevance normalizations in §1/§3 (flagged inline with `rfl`/`split`
closers that discharge at default transparency).  §4 is comment-only (gaps).
No `sorry`, no `admit`, no new axioms anywhere in this file.
-/

set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTSingularCohomologyMaps GSTSphereUnionComponents
open GSTPersistentHilbertReturn
open GSTFiniteLineRing GSTFiniteLineWorldCarrier GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData GSTFiniteLineAnalytification
open GSTFiniteLinePointAlgebra GSTFiniteLineClosedImmersion
open GSTFiniteLineChartBasis GSTFiniteLineCycleCorrespondence
open GSTQuadricSupplyDischarge GSTQuadricCompositionSupply

namespace GSTFiniteLineShiftSupply

/-! ## §1 The abstract letter algebra

Pure linear algebra at an arbitrary `Fin (n+1)`-basis; no corpus gaps. -/

section Abstract

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE DUALITY RECEIPT** (general `Fin n`; the quadric supply module's
`basis_coord_dual` — GSTQuadricSupplyDischarge.lean:84 — generalized; the
proof body there is not `Fin 2`-specific). -/
theorem basis_coord_dual {n : ℕ} (b : Module.Basis (Fin n) ℚ B) (i j : Fin n) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]

/-- **THE SHIFT LETTER `E_{j+1,j}`** — read coordinate `j`, write the
successor vector `j+1`.  This is the matrix unit the line chart lacks. -/
def shiftLetter {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B) (j : Fin n) :
    Module.End ℚ B :=
  (b.coord ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).smulRight
    (b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- The shift letter's value at a basis vector: `E_{j+1,j} (b k) =
[b k = b j] • b (j+1)`.  The two `show`s close at default transparency
(`shiftLetter`/`smulRight` unfold definitionally). -/
theorem shiftLetter_apply {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B)
    (j : Fin n) (k : Fin (n + 1)) :
    shiftLetter b j (b k) =
      if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = k then
        b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else 0 := by
  by_cases h : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = k
  · rw [if_pos h]
    show b.coord ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (b k) •
        b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
      b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    rw [basis_coord_dual, if_pos h, one_smul]
  · rw [if_neg h]
    show b.coord ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (b k) •
        b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = (0 : B)
    rw [basis_coord_dual, if_neg h, zero_smul]

/-- **THE SHIFT-SUM EVALUATION** — the sum of all shift letters at a basis
vector picks the single shift letter of that vector's coordinate. -/
theorem shiftLetter_sum_apply {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B)
    (k : Fin (n + 1)) :
    (∑ j : Fin n, shiftLetter b j) (b k) =
      if hk : k.val + 1 < n + 1 then b ⟨k.val + 1, hk⟩ else 0 := by
  rw [LinearMap.sum_apply]
  by_cases hk : k.val + 1 < n + 1
  · rw [dif_pos hk]
    have hk' : k.val < n := by have := k.isLt; omega
    rw [Finset.sum_eq_single (⟨k.val, hk'⟩ : Fin n)]
    · rw [shiftLetter_apply, if_pos (rfl :
        (⟨(⟨k.val, hk'⟩ : Fin n).val, Nat.lt_succ_of_lt (⟨k.val, hk'⟩ : Fin n).isLt⟩ :
            Fin (n + 1)) = k)]
    · intro j _ hj
      have hjlt := j.isLt
      have hklt := k.isLt
      have hne : ¬ ((⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = k) := by
        intro hcon
        have e : j.val = k.val := congrArg (fun x : Fin (n+1) => x.val) hcon
        exact hj (Fin.ext e)
      rw [shiftLetter_apply, if_neg hne]
    · intro hcon
      exact absurd (Finset.mem_univ _) hcon
  · rw [dif_neg hk]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hjlt := j.isLt
    have hklt := k.isLt
    have hne : ¬ ((⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = k) := by
      intro hcon
      exact hk (hcon ▸ Nat.succ_lt_succ j.isLt : k.val + 1 < n + 1)
    rw [shiftLetter_apply, if_neg hne]

/-- **THE FOLD DECOMPOSITION** — the successor fold of a basis-coordinated
frame is EXACTLY the sum of the shift letters `E_{j+1,j}`, `j : Fin n`.
The row the terminal weapon needs, decomposed into the missing matrix
units. -/
theorem fold_eq_sum_shiftLetter {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B) :
    successorFold n b b.coord = ∑ j : Fin n, shiftLetter b j := by
  apply Module.Basis.ext b
  intro k
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 :=
    fun i j => basis_coord_dual b i j
  rw [successorFold_generator n b b.coord hdual k]
  exact (shiftLetter_sum_apply b k).symm

/-- **THE FOLD AT A BASIS VECTOR** — the fold sends `b k` to its successor
if `k` is not the last index, and kills the last index vector.  (Derived
from the decomposition; the `dite` is handled by `by_cases`/`dif_pos`
with the binder's own spelling, so no condition ascription drifts.) -/
theorem fold_apply {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B)
    (k : Fin (n + 1)) :
    successorFold n b b.coord (b k) =
      if hk : k.val + 1 < n + 1 then b ⟨k.val + 1, hk⟩ else 0 := by
  rw [fold_eq_sum_shiftLetter b]
  exact shiftLetter_sum_apply b k

/-- **THE TRIVIAL `M = 1` ROW** — at `n = 0` the fold is the zero operator,
so the supply row holds at any span for free. -/
theorem fold_zero_eq (b : Module.Basis (Fin (0 + 1)) ℚ B) :
    successorFold 0 b b.coord = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [successorFold_apply]
  have hno : ∀ i : Fin (0 + 1), ¬ (i.val + 1 < 0 + 1) := by
    intro i
    have := i.isLt
    omega
  simp [hno]

end Abstract

/-! ## §2 The reduction to the shift-letter supply -/

/-- **THE REDUCTION THEOREM.**  If every shift letter `E_{j+1,j}` of the
point-class basis is the Hodge operator of a Hodge-compatible realized
closed correspondence of the honest line chart, then the successor-fold row
of the terminal weapon's supply conjunct holds at the weight-one finite-line
chart.  (The hypothesis is exactly §4's GAP-E; the body is complete.) -/
theorem fold_mem_of_shift_letters {B : Type*} [AddCommGroup B] [Module ℚ B]
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B)
    (S : Submodule ℚ (Module.End ℚ B)) (L : Fin n → Module.End ℚ B)
    (hLmem : ∀ j, L j ∈ S) (hLshift : ∀ j, L j = shiftLetter b j) :
    successorFold n b b.coord ∈ S := by
  have hfold : successorFold n b b.coord = ∑ j : Fin n, L j :=
    (fold_eq_sum_shiftLetter b).trans
      (Finset.sum_congr rfl fun j _ => (hLshift j).symm)
  rw [hfold]
  exact Submodule.sum_mem _ fun j _ => hLmem j

/-- **THE CHART TARGET** (route (a), to be discharged by §4's GAP-E):

    theorem finiteLine_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
        successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
          SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
      fold_mem_of_shift_letters (lineOneBasis M ω hω)
        (SupplySpan (finiteLineWorld M) (lineDatum M ω) 1)
        (fun j => (blockPairLetter M ω hω j).hodgeOperator
          (blockPairLetter_hodgeCompatible M ω hω j))
        (fun j => blockPairLetter_hodgeOperator_eq M ω hω j)

with `blockPairLetter M ω hω j : RealizedFiniteClosedCorrespondence
(finiteLineWorld M) (lineDatum M ω) 1` the §4 letter at `(c, c') = (j, j+1)`,
`blockPairLetter_hodgeCompatible` its Hodge-compatibility certificate, and
`blockPairLetter_hodgeOperator_eq` its matrix receipt (operator = shift
letter at the point-class basis).  The `M = 1` row is real code below: the
fold is `0` there. -/
theorem finiteLine_fold_supply_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (1 - 1) (lineOneBasis 1 ω hω) (lineOneBasis 1 ω hω).coord ∈
      SupplySpan (finiteLineWorld 1) (lineDatum 1 ω) 1 := by
  have h0 : successorFold (1 - 1) (lineOneBasis 1 ω hω)
      (lineOneBasis 1 ω hω).coord = 0 :=
    fold_zero_eq _
  rw [h0]
  exact Submodule.zero_mem _

/-! ## §3 The ECS obstruction — the composition-route verdict

An operator is EQUAL-COLUMN-SUM (ECS) at a basis `b` when the coordinate-sum
functional `coUnit b = ∑ i, b.coord i` is an eigenvector of the
precomposition action (`coUnit ∘ T = c • coUnit`).  The ECS operators form a
ℚ-SUBALGEBRA of `Module.End`: closed under composition (`isEcs_comp`) and
under linear combination (`isEcs_of_mem_span`).  The fold is not ECS
(`fold_not_isEcs`: column sums `1,…,1,0`).  Therefore NO span of
compositions of ECS letters contains the fold — the operator-algebra route
(`CycleClassOperatorPair.comp`, the corpus's `ComposedSupplySpan`) is DEAD
at this chart. -/

section ECS

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE COORDINATE-SUM FUNCTIONAL** — the column-sum reading of an
operator's matrix at the basis `b`. -/
def coUnit {n : ℕ} (b : Module.Basis (Fin n) ℚ B) : B →ₗ[ℚ] ℚ :=
  ∑ i, b.coord i

theorem coUnit_apply {n : ℕ} (b : Module.Basis (Fin n) ℚ B) (x : B) :
    coUnit b x = ∑ i, b.repr x i := by
  rw [coUnit, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (Module.Basis.coord_apply b i x)

/-- Every basis vector has coordinate sum one. -/
theorem coUnit_basis {n : ℕ} (b : Module.Basis (Fin n) ℚ B) (j : Fin n) :
    coUnit b (b j) = 1 := by
  rw [coUnit_apply, Finset.sum_eq_single j]
  · rw [Module.Basis.repr_self, Finsupp.single_apply, if_pos rfl]
  · intro i _ hij
    simp [Module.Basis.repr_self, Finsupp.single_apply, hij, Ne.symm hij]
  · intro hcon
    exact absurd (Finset.mem_univ _) hcon

/-- **THE EQUAL-COLUMN-SUM OPERATORS.**  `T` is ECS when some constant `c`
has `coUnit (T x) = c * coUnit x` for all `x` — i.e. every column of the
matrix of `T` sums to the SAME `c`. -/
def IsECS {n : ℕ} (b : Module.Basis (Fin n) ℚ B) (T : Module.End ℚ B) : Prop :=
  ∃ c : ℚ, ∀ x, coUnit b (T x) = c * coUnit b x

theorem isEcs_zero {n : ℕ} (b : Module.Basis (Fin n) ℚ B) : IsECS b 0 :=
  ⟨0, fun x => by simp⟩

/-- ECS is closed under addition (the ECS operators form a linear subspace). -/
theorem isEcs_add {n : ℕ} (b : Module.Basis (Fin n) ℚ B) {T S : Module.End ℚ B}
    (hT : IsECS b T) (hS : IsECS b S) : IsECS b (T + S) := by
  obtain ⟨cT, hT⟩ := hT
  obtain ⟨cS, hS⟩ := hS
  refine ⟨cT + cS, fun x => ?_⟩
  rw [LinearMap.add_apply, map_add, hT, hS]
  ring

/-- ECS is closed under scalar multiplication. -/
theorem isEcs_smul {n : ℕ} (b : Module.Basis (Fin n) ℚ B) (q : ℚ)
    {T : Module.End ℚ B} (hT : IsECS b T) : IsECS b (q • T) := by
  obtain ⟨c, hT⟩ := hT
  refine ⟨q * c, fun x => ?_⟩
  rw [LinearMap.smul_apply, map_smul, hT, smul_eq_mul]
  ring

/-- **THE SPAN CLOSURE** — every linear combination of ECS operators is ECS. -/
theorem isEcs_of_mem_span {n : ℕ} (b : Module.Basis (Fin n) ℚ B)
    {ι : Type*} (F : ι → Module.End ℚ B) (hF : ∀ i, IsECS b (F i))
    {T : Module.End ℚ B} (hT : T ∈ Submodule.span ℚ (Set.range F)) :
    IsECS b T := by
  induction hT using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hF i
  | zero => exact isEcs_zero b
  | add x y _ _ hx hy => exact isEcs_add b hx hy
  | smul q x _ hx => exact isEcs_smul b q hx

/-- **THE PRODUCT CLOSURE** — a composition of ECS operators is ECS: the
column sums multiply (`(AB)1 = A(B1) = A(c_B 1) = c_B c_A 1`).  THE CRUCIAL
CLOSURE: the ECS operators are a ℚ-SUBALGEBRA of `Module.End`. -/
theorem isEcs_comp {n : ℕ} (b : Module.Basis (Fin n) ℚ B)
    {T S : Module.End ℚ B} (hT : IsECS b T) (hS : IsECS b S) :
    IsECS b (T.comp S) := by
  obtain ⟨cT, hT⟩ := hT
  obtain ⟨cS, hS⟩ := hS
  refine ⟨cT * cS, fun x => ?_⟩
  rw [LinearMap.comp_apply, hT, hS]
  ring

/-- Every element of the span of PAIR COMPOSITIONS of ECS letters is ECS —
the abstract form of: `ComposedSupplySpan` (the corpus's composition
closure, GSTQuadricCompositionSupply.lean:171) stays inside ECS. -/
theorem isEcs_of_mem_composed_span {n : ℕ} (b : Module.Basis (Fin n) ℚ B)
    {ι : Type*} (F : ι → Module.End ℚ B) (hF : ∀ i, IsECS b (F i))
    {T : Module.End ℚ B} (hT : T ∈ Submodule.span ℚ
      (Set.range (fun p : ι × ι => (F p.1).comp (F p.2)))) :
    IsECS b T :=
  isEcs_of_mem_span b (fun p : ι × ι => (F p.1).comp (F p.2))
    (fun p => isEcs_comp b (hF p.1) (hF p.2)) hT

/-- **THE FOLD AT THE FIRST BASIS VECTOR** — the successor of the first
index exists when `n ≥ 1`, so the fold moves it one step up the basis. -/
theorem fold_apply_first {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin (n + 1)) ℚ B) :
    successorFold n b b.coord (b ⟨0, by omega⟩) = b ⟨1, by omega⟩ := by
  rw [fold_apply b ⟨0, by omega⟩]
  split
  · rfl
  next h => exact absurd (Nat.succ_lt_succ hn) h

/-- **THE FOLD AT THE LAST BASIS VECTOR** — the last index has no successor,
so the fold kills it. -/
theorem fold_apply_last {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ B) :
    successorFold n b b.coord (b ⟨n, by omega⟩) = 0 := by
  rw [fold_apply b ⟨n, by omega⟩]
  split
  next h => exact absurd h (Nat.lt_irrefl (n + 1))
  · rfl

/-- **THE FOLD IS NOT ECS** — the fold's column sums are `1,…,1,0`: reading
at the first basis vector forces the constant `c = 1`, reading at the last
forces `c = 0`.  (The wave-13 `rank_one_of_supply_of_scalar_letters`
obstruction shape, isolated as pure linear algebra.) -/
theorem fold_not_isEcs {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin (n + 1)) ℚ B) :
    ¬ IsECS b (successorFold n b b.coord) := by
  rintro ⟨c, hc⟩
  -- reading at the first basis vector (its successor exists: n ≥ 1)
  have e0 := hc (b ⟨0, by omega⟩)
  rw [fold_apply_first hn b] at e0
  rw [coUnit_basis, coUnit_basis, mul_one] at e0
  -- reading at the last basis vector (its successor does not exist)
  have eN := hc (b ⟨n, by omega⟩)
  rw [fold_apply_last b] at eN
  rw [map_zero, coUnit_basis, mul_one] at eN
  exact zero_ne_one (e0.trans eN.symm).symm

/-- **THE COMPOSITION-ROUTE VERDICT (ABSTRACT).**  If a letter family has
only ECS operators, then NO element of the span of pair compositions of
those letters equals the successor fold.  Products cannot escape ECS. -/
theorem fold_not_mem_composed_span_of_isEcs {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n + 1)) ℚ B)
    {ι : Type*} (F : ι → Module.End ℚ B) (hF : ∀ i, IsECS b (F i)) :
    successorFold n b b.coord ∉ Submodule.span ℚ
      (Set.range (fun p : ι × ι => (F p.1).comp (F p.2))) :=
  fun hmem => fold_not_isEcs hn b (isEcs_of_mem_composed_span b F hF hmem)

/-- **EVERY BASIS-ROTATING OPERATOR IS ECS** — an operator permuting the
basis family (`T (b j) = b (σ j)`) has constant column sums `1`.  This
certifies the corpus's rotation letters as ECS: in particular the weight-one
M-cycle letter `finiteLineCycleLetterOne` acts as `T (pointClass j) =
pointClass (cyclicPred M j)` (`finiteLineCycleLetterOpOne_rotate`,
GSTFiniteLineCycleCorrespondenceOperators.lean:186), and the honest point
classes ARE the chart basis vectors (`lineOneBasis_apply` +
`honest_pointClass_eq_world` + `finiteLineSourceOne_class`). -/
theorem isEcs_of_rotate {m : ℕ} (b : Module.Basis (Fin m) ℚ B)
    (T : Module.End ℚ B) (σ : Fin m → Fin m)
    (hσ : ∀ j, T (b j) = b (σ j)) : IsECS b T := by
  refine ⟨1, fun x => ?_⟩
  have hrepr : x = ∑ k, b.repr x k • b k := (b.sum_repr x).symm
  have hTx : T x = ∑ k, b.repr x k • b (σ k) := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hσ]
  calc coUnit b (T x) = ∑ k, coUnit b (b.repr x k • b (σ k)) := by
        rw [hTx, map_sum]
    _ = ∑ k, b.repr x k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, coUnit_basis, smul_eq_mul, mul_one]
    _ = coUnit b x := (coUnit_apply b x).symm
    _ = 1 * coUnit b x := by ring

end ECS

/-! **THE ROUTE-(b)/COMPOSITION-ROUTE VERDICT AT THE LINE CHART.**

Instantiate `fold_not_mem_composed_span_of_isEcs` at `n = M - 1` (so
`1 ≤ n ↔ 2 ≤ M`, the chart's non-monogenicity pin range) with `b :=
lineOneBasis M ω hω` and `F :=` the family of the `hodgeOperator`s of the
Hodge-compatible realized letters of the chart:

* the ONLY currently-certified letter family at the weight-one line chart
  is the M-cycle rotation (`finiteLineCycleLetterOne`,
  GSTFiniteLineCycleCorrespondence.lean:87); its operator rotates the
  point-class family cyclically (`finiteLineCycleLetterOpOne_rotate`), so
  it is ECS by `isEcs_of_rotate` (a permutation matrix has column sums 1) —
  modulo the one-off datum-alignment receipt
  `lineDatum M ω ≃ finiteLineHodgeDataHonest M (unconditional gate) ω`
  (the unconditional analytification's gate spelling; a transport, NOT new
  geometry);

* the footer's OTHER families — the diagonal graphs and the
  constant-endomorphism graphs — are ECS at this chart for the same reason
  (a diagonal graph letter acts as `b_j ↦ b_j`, an involution of the
  family; a constant-endomorphism graph letter acts as `b_j ↦ b_r` for a
  fixed `r`, a rank-one constant map: both have equal column sums — 1);

* hence the ECS operators available WITHOUT new geometry form a subalgebra
  (`isEcs_comp` + `isEcs_of_mem_span`), and the fold — column sums
  `1,…,1,0` — is outside the WHOLE subalgebra, in particular outside the
  composed-letter span `ComposedSupplySpan`.

CONCLUSION: no amount of composing/multiplying already-certified letters
(no `CycleClassOperatorPair.comp` products, no powers of the rotation) can
ever supply the successor fold at the weight-one line chart.  The QUADRIC's
composition trick (`quadric_offdiag_supply`,
GSTQuadricCompositionSupply.lean:249 — there the ruling PROJECTOR `E_{1,1}`
is already a certified non-ECS letter) has NO analogue here until a non-ECS
letter is constructed by genuine new geometry.  ROUTE (a) — the block-pair
letters of §4 — is the ONLY route, and its letters are precisely the
missing non-ECS matrix units. -/

/-! ## §4 Route (a) — the block-pair letters (the designed construction)

The construction, as far as the corpus supports it.  Everything real that is
needed on the CLASS side already exists; the geometry side has five named
gaps, each stated as the precise lemma a future module must prove.

### §4.1 What the corpus already certifies (no gaps)

* `finiteLine_closedImmersion M` (GSTFiniteLineClosedImmersion.lean:322):
  the WHOLE world `Proj (lineGrading M) ⟶ ℙ^{2M-1}` is a closed immersion,
  chartwise through the `Away` cascade — the exact proof pattern GAP-A
  replicates at one block.
* `honestCycleClassOne_atom` (GSTFiniteLineHonestHodgeData.lean:170): the
  atom formula — the unit cycle at ANY closed point maps to the point class
  of the point's LINE: `lineIndexOfGeneric M (lineComponentOf M x)`.  This
  IS "all-points-on-a-line-share-the-class".
* `lineOneFiber_eq_span` (GSTFiniteLineChartBasis.lean:208) +
  `lineOneBasis_apply` (:491): the weight-one fiber is the span of the
  honest point-class family, and the basis vectors ARE those classes.
* The block algebra (GSTFiniteLinePointAlgebra): `blockProjAt` (:135, the
  graded retraction at block `i`), `ker_blockProjAt` (:301, the kernel
  law — the kernel is the outside-block-variable ideal),
  `lineGenericIdeal` (:326, the component's homogeneous ideal in
  `lineQuotient M`), `blockInclAt` (:144, the section).
* `RealizedFiniteClosedCorrespondence` + `RealizesAmbientOnPoints`
  (GSTClassicalHodgeFiniteClosedCorrespondence.lean:72/:231) and the supply
  pattern (`SupplySpan`, `SupplySpan_of_letter`,
  GSTQuadricSupplyDischarge.lean:44/:64).

### §4.2 The five named gaps

GAP-A (THE BLOCK EMBEDDING — the component subscheme):

    -- MISSING: the c-th component as a closed subscheme of the world.
    --   noncomputable def lineBlockEmbedding (M : ℕ) [NeZero M] (c : Fin M) :
    --       (Proj (ProjectiveGrading 1)) ⟶ (finiteLineWorld M).X
    --   theorem lineBlockEmbedding_closedImmersion (M) [NeZero M] (c : Fin M) :
    --       IsClosedImmersion (lineBlockEmbedding M c)
    --   theorem lineBlockEmbedding_image (M) [NeZero M] (c : Fin M)
    --       (x : (finiteLineWorld M).X) (hx : Order.coheight x = 1) :
    --       (∃ t, lineBlockEmbedding M c t = x) ↔
    --         lineIndexOfGeneric M (lineComponentOf M ⟨x, hx⟩) = c
    --   (injectivity on points comes with the closed immersion: mono)
    --
    -- ROUTE: the comap is `blockProjAt M c` transported to the graded
    --   quotient (`lineGrading M → ProjectiveGrading 1`): on variables,
    --   `X_{2c} ↦ Y`, `X_{2c+1} ↦ Z`, outside variables ↦ 0 — surjective,
    --   with kernel the component ideal `lineGenericIdeal M c` (the
    --   outside-block span; `ker_blockProjAt` + `mem_lineGenericIdeal`).
    --   Then replicate `awayMap_surjective` (§2 of the closed-immersion
    --   module) at this quotient — the same piece-level lift through
    --   `mem_lineGrading` — and run the chart cascade `chart_closed` +
    --   `IsZariskiLocalAtTarget.of_iSup_eq_top` on the `D+(Y), D+(Z)`
    --   cover of ℙ¹.  Every ingredient is the block-local shadow of the
    --   certified world cascade; nothing touches Nullstellensatz.

GAP-B (THE PAIR CORRESPONDENCE'S GEOMETRY):

    -- MISSING: the pair (e_c, e_{c'}) as a finite closed correspondence.
    --   theorem blockPair_isCorrespondence (M) [NeZero M] (c c' : Fin M) :
    --     ∃ into : (Proj (ProjectiveGrading 1)) ⟶ selfProduct (finiteLineWorld M),
    --       into = prod.lift (lineBlockEmbedding M c) (lineBlockEmbedding M c') ∧
    --       IsClosedImmersion into ∧
    --       ∀ x : (finiteLineWorld M).X,
    --         ({z | (into ≫ fst _) z = x} : Set _).Finite
    --
    -- ROUTE (closed immersion of the pair): `(f, g) = (f × g) ≫ Δ` with
    --   `f = e_c`, `g = e_{c'}` BOTH closed immersions; `f × g` is a closed
    --   immersion (base change of a closed immersion), `Δ` of a scheme is a
    --   closed immersion (separatedness), compositions compose
    --   (`IsClosedImmersion` is `IsStableUnderComposition`); the left
    --   fiber over `x` is a subsingleton of `ℙ¹` (e_c is injective on
    --   points, with image the component), hence `Finite` — the
    --   `FiniteClosedCorrespondence` fields all hold.

GAP-C (THE RESIDUE WEIGHT OF A CLOSED IMMERSION):

    -- MISSING: the closed-immersion weight law.
    --   theorem closedImmersion_pointResidueWeight {X Y : Scheme}
    --       (f : X ⟶ Y) (hf : IsClosedImmersion f) (z : X) :
    --       pointResidueWeight f z = 1
    --
    -- ROUTE: a closed immersion has surjective stalk maps, hence
    --   `Scheme.Hom.residueFieldMap f z` is surjective, hence bijective
    --   (a field homomorphism), hence `residueDegree = 1` — the corpus's
    --   OWN pattern at GSTQuadricRulingAction.lean:170-203
    --   (`quadricRulingInvolution_residueFieldMap_bijective` + the
    --   `finrank` transfer).  This is a stalk-surjectivity lemma, NOT
    --   Zariski's lemma: no closed-point rationality is involved.  (The
    --   footer's original `const` right leg does NOT have this property —
    --   its weights are `[κ(t) : ℂ]`, the route-(b) pin; that is why the
    --   block-pair design replaces it.)

GAP-D (THE POINT-ACTION RECEIPT — the native image of the pair):

    -- MISSING: the fiber computation of the pair correspondence.
    --   theorem blockPair_nativePointImage (M) [NeZero M] (c c' : Fin M)
    --       (x : CodimensionPoint (finiteLineWorld M).X 1) :
    --     (blockPairCorrespondence M c c').nativePointImage 1 x =
    --       if lineIndexOfGeneric M (lineComponentOf M x) = c then
    --         Finsupp.single ⟨e_{c'} t_x, _⟩ (pointResidueWeight e_{c'} t_x)
    --       else 0
    --   i.e.: the left fiber over `x` is a singleton exactly when `x` lies
    --   on line `c` (GAP-A image law), empty otherwise; at that singleton
    --   the right image is the point `e_{c'} t_x` on line `c'` with weight
    --   `1` (GAP-C).
    --
    -- SUPPORTED ALREADY: the class side is fully certified —
    --   `honestCycleClassOne_atom` turns the image atom into
    --   `finiteLinePointClass M … c'` (the image point lies on line `c'`;
    --   all points on a line share the class), and the empty fiber gives
    --   `0`.  Missing is only the `nativePointImage` unfolding of the pair
    --   (sum over the left fiber of `targetAtomPresentation`), which is
    --   where GAP-A's image law and GAP-C's weight enter.

GAP-E (THE LETTER, THE OPERATOR, AND THE MATRIX RECEIPT):

    -- MISSING: the assembled letter and its two certificates.
    --   noncomputable def blockPairLetter (M : ℕ) [NeZero M]
    --       (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    --       (hω : ω ≠ 0) (j : Fin (M - 1)) :
    --     RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1
    --   -- fields: geometry := GAP-B pair at (c, c') := (j, j+1);
    --   --   cohomologyOperator := any linear extension of the point-class
    --   --   shift  `pointClass k ↦ [k = c] pointClass c'`  from the fiber
    --   --   span to the ambient H² (a submodule of a ℚ-vector space:
    --   --   extend along a complement, `Submodule.exists_isCompl` +
    --   --   `Submodule.linearProjOfIsCompl`; `lineOneFiber_eq_span`
    --   --   identifies the fiber with the point-class span);
    --   --   realizes_on_points := GAP-D + `honestCycleClassOne_atom` on
    --   --   both sides (the two atom evaluations are
    --   --   `finiteLinePointClass … c'` and
    --   --   `[line x = c] • finiteLinePointClass … c'`, equal by the
    --   --   point-class equation defining the operator).
    --   theorem blockPairLetter_hodgeCompatible (M) [NeZero M] (ω) (hω)
    --       (j : Fin (M - 1)) :
    --     (blockPairLetter M ω hω j).HodgeCompatible
    --   -- ROUTE: the operator maps the point-class family into the
    --   --   point-class span; `lineOneFiber_eq_span` transports the fiber
    --   --   into itself (the same shape as the rotation letter's
    --   --   compatibility argument).
    --   theorem blockPairLetter_hodgeOperator_eq (M) [NeZero M] (ω) (hω)
    --       (j : Fin (M - 1)) :
    --     (blockPairLetter M ω hω j).hodgeOperator
    --         (blockPairLetter_hodgeCompatible M ω hω j)
    --       = shiftLetter (lineOneBasis M ω hω) j
    --   -- ROUTE: on the point-class basis both sides send `b j ↦ b (j+1)`
    --   --   and kill the other basis vectors (`lineOneBasis_apply`, the
    --   --   atom formula, GAP-C's weight 1); two fiber endomorphisms
    --   --   agreeing on a basis are equal (`Module.Basis.ext`).

### §4.3 The diagonal variant and the composition alternative

The SAME construction at `c' = c` realizes the diagonal matrix unit
`E_{c,c}` (the image point `e_c t_x` lies on line `c`, whose point class is
`pointClass c` — again no rationality).  With the certified rotation letter
`R` (whose matrix is the cyclic permutation, `R⁻¹ b_j = b_{j+1}`):

    E_{j+1, j}  =  E_{j+1, j+1} ∘ R^{M-1}

so ONE diagonal block-pair letter per index plus the already-certified
rotation letters would put the fold in the COMPOSED supply span
(`ComposedSupplySpan`) — the line-chart analogue of the quadric's
`quadric_offdiag_supply`.  The direct pairs `(e_j, e_{j+1})` are strictly
stronger: they land the fold in the ORDINARY `SupplySpan` with no
composition at all.  (The §3 ECS obstruction certifies that the rotation
alone could NEVER do this: the rotation is ECS, ECS is composition-closed,
the fold is not ECS.)

### §4.4 Registration note

When promoted out of this draft, register as a NEW ROOT of
`GSTHodgeProofSpineLib` (the wave-20 §P protocol), importing only the
existing finite-line roots' cone (GSTFiniteLineChartBasis,
GSTFiniteLineCycleCorrespondence, GSTFiniteLineClosedImmersion,
GSTFiniteLinePointAlgebra, GSTFiniteLineHonestHodgeData) plus the supply
modules; no banned imports (GSTTwelvePoint*, GSTHypothesisSpanningProof,
GSTHypothesisComplete, GSTHypothesisSpanningCompilerFace).  §1/§2/§3 of
this draft are promotion-ready as-is; §4 needs GAPs A-E first.

-/

end GSTFiniteLineShiftSupply

end -- noncomputable section
