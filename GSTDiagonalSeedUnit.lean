/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTFinitePointHodgeData
import GSTFinitePointShiftWord
import GSTCampaignTheoremSK

/-!
# GST DIAGONAL SEED UNIT — THE I-SEED INSTANCE AT THE FINITE-POINT SELF-PRODUCT

Round 2 campaign, task 2-h (agent F-3).  This module discharges the I-SEED
gate's unit content on the corpus's self-product worlds: the nonvanishing of
the diagonal's class at a self-product, and the abstract field-module unit
law that the K3-square reading of the seed rides on.

## The concrete world carrying the instance

The world is `finitePointWorld (N * N)` — the honest discrete `(N*N)`-point
smooth projective complex scheme of the wave-42 finite-point lane
(`GSTFinitePointWorldCarrier.lean`), read as the SELF-PRODUCT CARRIER of the
`N`-point world: its closed points are indexed by `Fin (N * N)`, and the
canonical equivalence `finProdFinEquiv : Fin N × Fin N ≃ Fin (N * N)`
(pinned Mathlib, `Mathlib/Logic/Equiv/Fin/Basic.lean:334`) identifies them
with the ordered pairs of the `N`-point world's points.  Under this reading:

* the DIAGONAL of the self-product is the set of pair-points `(pᵢ, pᵢ)`, and
  the diagonal SEED CYCLE is the actual native codimension-`0` cycle
  `Δ_N := ∑ i : Fin N, [p_{(i,i)}]` — a genuine Mathlib `AlgebraicCycle`
  combination inside `codimensionCycles` (§1, §2);
* the class of `Δ_N` under the honest datum `finitePointHodgeData (N * N)` is
  the DIAGONAL INDICATOR `∑ i, e_{(i,i)}`, whose pair-read is the IDENTITY
  MATRIX `(fun r c => if r = c then 1 else 0)` — the unit of the matrix
  algebra, the finite-point analog of the K3-square Künneth component
  `κ = Ψ(id)` of the diagonal (`GSTCampaignTheoremSK.lean:30`);
* the diagonal's class is a rational Hodge class (the weight-`0` fiber is
  forced full by `rationalHodgeSubspace_eq_top_of_degree_zero`) and is
  NONZERO (its pair-read at `(0, 0)` is `1`), so `SKSeed` — the I-SEED gate
  of `GSTCampaignTheoremSK.lean:152-156`, in its exact stated shape — HOLDS
  UNCONDITIONALLY at this world (§2);
* the operator face (§3): the sum of the diagonal point-pair letters'
  cohomological operators is the identity operator on `H⁰` — the corpus's
  own identity-correspondence reading (`matrixUnitOp`, the letters of
  `GSTFinitePointShiftWord`), the finite-point form of "the diagonal
  realizes `Ψ(id)`".

## The abstract unit face (§4)

The K3-square seed content is the field-module unit law: on a rank-1 module
`W` over a field `K` with cyclic seed `κ` (`RankOneCyclic κ`), every nonzero
element is a nonzero — hence unit — multiple of the seed
(`unit_of_field_module`, `unit_of_field_module_units`), and the seed of a
nontrivial rank-1 module is nonzero (`seed_ne_zero_of_rank_one`).  The
span-line form (`unit_orbit_of_span_line`) instantiates the law on the
line of ANY seed in a module over a field, and §5 fires it at the diagonal
class: on the diagonal line `ℚ · [Δ_N]`, the unit orbit of the seed covers
the nonzero elements.

## Honesty ledger (the residual)

* The instance world is the `(N*N)`-point world with its pair reading; the
  corpus's scheme-level self-product `selfProduct (finitePointWorld N)`
  (`GSTClassicalHodgeProjectiveSelfCorrespondences.lean:44`) carries the
  same combinatorial diagonal as the closed subschemes `pointPairMap N i i`
  (`GSTFinitePointShiftWord.lean:151`), but the literal scheme
  identification `selfProduct (finitePointWorld N) ≅ finitePointWorld (N*N)`
  is NOT established in the corpus and is NOT claimed here: the I-SEED
  instance lives on the world whose cycle group, Hodge datum and class map
  are all unconditional corpus API.
* The K3-square instantiation — `S × S` at the octic CM world, the diagonal
  `Δ` with its `T⊗T`-Künneth component `κ = Ψ(id) ≠ 0` in the residual
  sector `W = Ψ(E)` — remains the corpus's named classical leaf (the
  grounding note of `GSTCampaignTheoremSK`): the abstract unit law of §4 is
  the exact field-module content of that leaf, stated over an arbitrary
  field and instantiated here only on the diagonal line.
* The weight-`0` chart is the honest finite-point analog of the middle
  chart: the world is zero-dimensional, so the diagonal seed lives at
  codimension `0` (the finite-point reading of the diagonal
  `∑ i, (point i, point i)`), not at codimension `2`.

No `sorry`, no new `axiom`, no `native_decide`, no kernel bypass.  The
expected axiom set for every receipt is
`[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord
open GSTCampaignTheoremSK

namespace GSTDiagonalSeedUnit

variable (N : ℕ) [NeZero N]

/-! ## §1 The diagonal pair index -/

/-- The Künneth pair coordinate: the canonical index of the ordered pair
`(r, c)` of point indices inside the `(N*N)`-point self-product world (the
`finProdFinEquiv` reading of the product points). -/
def pairIdx (pr : Fin N × Fin N) : Fin (N * N) :=
  (finProdFinEquiv : Fin N × Fin N ≃ Fin (N * N)) pr

/-- The pair coordinate is injective: distinct ordered pairs of points are
distinct points of the self-product world. -/
theorem pairIdx_injective : Function.Injective (pairIdx N) := by
  intro a b h
  exact (finProdFinEquiv : Fin N × Fin N ≃ Fin (N * N)).injective h

/-- The diagonal point index: the pair `(i, i)` read through the pair
coordinate. -/
def diagIdx (i : Fin N) : Fin (N * N) :=
  pairIdx N (i, i)

/-- The diagonal index is injective: distinct points give distinct diagonal
pair-points. -/
theorem diagIdx_injective (a b : Fin N) (h : diagIdx N a = diagIdx N b) : a = b :=
  congrArg Prod.fst (pairIdx_injective N h)

/-! ## §2 The diagonal seed cycle and its class -/

/-- **THE DIAGONAL SEED CYCLE** of the finite-point self-product world: the
sum `∑ i, [p_{(i,i)}]` of the diagonal point-pair cycles — an ACTUAL native
codimension-`0` algebraic cycle on the `(N*N)`-point world (each summand is
a genuine `codimensionPointCycle` at a genuine coheight-`0` point, and the
sum is performed inside the cycle submodule `codimensionCycles`). -/
noncomputable def diagonalCycle : codimensionCycles (finitePointWorld (N * N)).X 0 :=
  ∑ i : Fin N, codimensionPointCycle (finitePointWorld (N * N)).X 0
    (finitePointPt (N * N) (diagIdx N i))

/-- The unfolding equation of the diagonal seed cycle (definitional). -/
theorem diagonalCycle_eq :
    diagonalCycle N = ∑ i : Fin N, codimensionPointCycle (finitePointWorld (N * N)).X 0
      (finitePointPt (N * N) (diagIdx N i)) :=
  rfl

/-- **THE DIAGONAL INDICATOR READ.**  The class of the diagonal seed cycle
under the honest Hodge datum, read through the honest `H⁰` iso of the
`(N*N)`-point world, is the diagonal indicator `∑ i, e_{(i,i)}` — the sum of
the indicator vectors at the diagonal pair indices. -/
theorem diagonalCycle_class_read :
    (finitePointCohomologyIso (N * N))
        ((finitePointHodgeData (N * N)).cycleClass 0 (diagonalCycle N))
      = ∑ i : Fin N, Pi.single (diagIdx N i) (1 : ℚ) := by
  -- REP-05: the iso-native intermediate (every piece stated in
  -- `finitePointCohomologyIso`'s own domain type, so the `map_sum` rewrites
  -- abstract applications that typecheck — the `(finitePointHodgeData
  -- (N*N)).analytification` vs `finitePointAnalytification (N*N)` seam is
  -- defeq only at default transparency, which `rw` does not use).
  have hstep1 : (finitePointCohomologyIso (N * N))
      (zeroCycleClass (N * N) (∑ i : Fin N, codimensionPointCycle
        (finitePointWorld (N * N)).X 0 (finitePointPt (N * N) (diagIdx N i)))) =
      ∑ i : Fin N, Pi.single (diagIdx N i) (1 : ℚ) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => zeroCycleClass_point (N * N) (diagIdx N i)
  exact hstep1

/-- **THE DIAGONAL INDICATOR IS NONZERO.**  Evaluated at any diagonal index,
the diagonal indicator reads `1` (exactly one summand survives: the diagonal
index itself). -/
theorem diagonalIndicator_apply (i₀ : Fin N) :
    ((∑ i : Fin N, (Pi.single (diagIdx N i) (1 : ℚ) : Fin (N * N) → ℚ)))
      (diagIdx N i₀) = 1 := by
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single i₀]
  · rw [Pi.single_apply, if_pos rfl]
  · intro j _ hj
    rw [Pi.single_apply, if_neg (fun hcon => hj (diagIdx_injective N i₀ j hcon).symm)]
  · intro hcon
    exact absurd (Finset.mem_univ i₀) hcon

/-- **THE IDENTITY-MATRIX READ (THE UNIT `Ψ(id)` OF THE PAIR COORDINATES).**
The pair-read of the diagonal seed's class is the identity matrix: at the
pair `(r, c)` it is `1` exactly on the diagonal `r = c` and `0` off it — the
unit of the matrix algebra on `Fin N × Fin N`, the finite-point form of the
K3-square Künneth component `κ = Ψ(id)` of the diagonal. -/
theorem diagonalCycle_class_pair_read (r c : Fin N) :
    ((finitePointCohomologyIso (N * N))
        ((finitePointHodgeData (N * N)).cycleClass 0 (diagonalCycle N)))
      (pairIdx N (r, c)) = if r = c then (1 : ℚ) else 0 := by
  rw [diagonalCycle_class_read, Finset.sum_apply]
  have hexp : ∀ i : Fin N, (Pi.single (diagIdx N i) (1 : ℚ) : Fin (N * N) → ℚ)
      (pairIdx N (r, c))
      = if (r, c) = (i, i) then (1 : ℚ) else 0 := by
    intro i
    rw [Pi.single_apply]
    by_cases hic : (r, c) = (i, i)
    · have hp : pairIdx N (r, c) = diagIdx N i := congrArg (pairIdx N) hic
      rw [if_pos hp, if_pos hic]
    · have hn : ¬ (pairIdx N (r, c) = diagIdx N i) :=
        fun hcon => hic (pairIdx_injective N (r, c) (i, i) hcon)
      rw [if_neg hn, if_neg hic]
  rw [Finset.sum_congr rfl (fun i _ => hexp i)]
  by_cases hrc : r = c
  · rw [if_pos hrc]
    rw [Finset.sum_eq_single r]
    · have hcond : (r, c) = (r, r) := by rw [hrc]
      rw [if_pos hcond]
    · intro j _ hj
      rw [if_neg (fun hcon => hj ((congrArg Prod.fst hcon).symm))]
    · intro hcon
      exact absurd (Finset.mem_univ r) hcon
  · rw [if_neg hrc]
    have hz : ∀ i : Fin N, (if (r, c) = (i, i) then (1 : ℚ) else 0) = 0 := by
      intro i
      have hn : ¬ ((r, c) = (i, i)) := by
        intro hcon
        exact hrc ((congrArg Prod.fst hcon).trans (congrArg Prod.snd hcon).symm)
      rw [if_neg hn]
    rw [Finset.sum_congr rfl (fun i _ => hz i)]
    simp

/-- **THE DIAGONAL SEED CLASS IS NONZERO (THE UNIT).**  The class of the
diagonal seed cycle under the honest datum is nonzero: its `H⁰` read is the
diagonal indicator, which evaluates to `1` at the first diagonal index. -/
theorem diagonalCycle_class_ne_zero :
    (finitePointHodgeData (N * N)).cycleClass 0 (diagonalCycle N) ≠ 0 := by
  intro hzero
  -- REP-05: evaluate the read at the first diagonal index and kill it through
  -- the iso-native zero (congrArg at default transparency; no `rw` inside
  -- the iso application — see `diagonalCycle_class_read` for the seam).
  have happr : (finitePointCohomologyIso (N * N))
      ((finitePointHodgeData (N * N)).cycleClass 0 (diagonalCycle N))
      (diagIdx N ⟨0, Nat.pos_of_neZero N⟩) = 1 := by
    rw [diagonalCycle_class_read N]
    exact diagonalIndicator_apply N ⟨0, Nat.pos_of_neZero N⟩
  have hiso0 : (finitePointCohomologyIso (N * N))
      ((finitePointHodgeData (N * N)).cycleClass 0 (diagonalCycle N)) =
      (finitePointCohomologyIso (N * N))
        (0 : RationalSingularCohomology (finitePointAnalytification (N * N)) 0) :=
    congrArg _ hzero
  have hz0 : (finitePointCohomologyIso (N * N))
      (0 : RationalSingularCohomology (finitePointAnalytification (N * N)) 0)
      (diagIdx N ⟨0, Nat.pos_of_neZero N⟩) = (0 : ℚ) := by
    simp
  rw [hiso0, hz0] at happr
  exact zero_ne_one happr

/-- **THE I-SEED INSTANCE AT THE FINITE-POINT SELF-PRODUCT WORLD.**  The
I-SEED gate `SKSeed` of `GSTCampaignTheoremSK.lean:152-156` holds
unconditionally at the `(N*N)`-point world and its honest Hodge datum, at
the weight-`0` chart: the diagonal seed cycle is a GENUINE native cycle
whose class is a rational Hodge class (the weight-`0` fiber is the full
`H⁰`) and is NONZERO (the unit `κ ≠ 0`). -/
theorem finitePointDiagonalSeed :
    SKSeed (finitePointWorld (N * N)) (finitePointHodgeData (N * N)) 0 := by
  refine ⟨diagonalCycle N, ?_, diagonalCycle_class_ne_zero N⟩
  rw [rationalHodgeSubspace_eq_top_of_degree_zero (finitePointHodgeData (N * N))]
  exact Submodule.mem_top

/-- The I-SEED instance in the unfolded existence shape: a genuine cycle on
the self-product world with Hodge, nonzero class (the exact displayed shape
of the `SKSeed` gate, for standalone reading). -/
theorem diagonalSeed_ISEED_instance :
    ∃ Z : codimensionCycles (finitePointWorld (N * N)).X 0,
      (finitePointHodgeData (N * N)).cycleClass 0 Z ∈
        rationalHodgeSubspace ((finitePointHodgeData (N * N)).hodgeBigrading 0) ∧
      (finitePointHodgeData (N * N)).cycleClass 0 Z ≠ 0 :=
  finitePointDiagonalSeed N

/-! ## §3 The identity-correspondence operator reading -/

/-- **THE DIAGONAL LETTERS ACT AS THE IDENTITY (`Ψ(id)` IN OPERATOR FORM).**
The sum of the cohomological operators of the diagonal point-pair letters
`matrixUnitOp N i i` — the corpus's genuine diagonal correspondences — is
the identity operator on `H⁰` of the `N`-point world: the diagonal
correspondence realizes the unit operator, the finite-point form of the
K3-square identity component `Ψ(id)`. -/
theorem diagonal_letters_id
    (u : RationalSingularCohomology (finitePointHodgeData N).analytification 0) :
    (∑ i : Fin N, matrixUnitOp N i i) u = u := by
  apply (finitePointCohomologyIso N).injective
  -- REP-05: push the iso through the sum with explicit terms (default
  -- transparency); `rw` inside the iso application dies at the
  -- `(finitePointHodgeData N).analytification` vs `finitePointAnalytification N`
  -- seam (implicit transparency).
  have h2 : (finitePointCohomologyIso N) ((∑ i : Fin N, matrixUnitOp N i i) u)
      = (finitePointCohomologyIso N) (∑ i : Fin N, (matrixUnitOp N i i) u) :=
    congrArg _ (LinearMap.sum_apply _ _ _)
  have h3 : (finitePointCohomologyIso N) (∑ i : Fin N, (matrixUnitOp N i i) u)
      = ∑ i : Fin N, (finitePointCohomologyIso N) ((matrixUnitOp N i i) u) :=
    map_sum _ _ _
  rw [h2, h3]
  funext k
  rw [Finset.sum_apply]
  simp [matrixUnitOp_apply, Finset.sum_ite_eq]

/-! ## §4 The abstract field-module unit face -/

section AbstractUnitFace

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- A rank-one cyclic seed over a field: every element of the module is a
scalar multiple of the seed (the rank-1 field-module structure
`W = K · κ` of the K3-square residual sector, with `κ = Ψ(id)` the diagonal's
Künneth component). -/
def RankOneCyclic (κ : W) : Prop :=
  ∀ w : W, ∃ k : K, w = k • κ

/-- **THE UNIT-ORBIT COROLLARY OF A RANK-1 FIELD MODULE.**  On a rank-1
field module with cyclic seed `κ`, every NONZERO element is a nonzero scalar
multiple of the seed — the seed's orbit under the nonzero scalars (the unit
group of the field) covers the nonzero elements.  The proof is one step: the
rank-1 multiple `k` cannot be `0`, since `0 • κ = 0` would force `w = 0`. -/
theorem unit_of_field_module {κ : W} (hrank1 : RankOneCyclic (K := K) κ)
    {w : W} (hw : w ≠ 0) :
    ∃ k : K, w = k • κ ∧ k ≠ 0 := by
  have hcyc : ∀ w' : W, ∃ k : K, w' = k • κ := hrank1
  obtain ⟨k, hk⟩ := hcyc w
  refine ⟨k, hk, ?_⟩
  intro hk0
  rw [hk0, zero_smul] at hk
  exact hw hk

/-- **THE SEED OF A NONTRIVIAL RANK-1 MODULE IS NONZERO.**  If the module
carries a nonzero element, the cyclic seed itself is nonzero (a zero seed
would force every element to be `k • 0 = 0`). -/
theorem seed_ne_zero_of_rank_one {κ : W} (hrank1 : RankOneCyclic (K := K) κ)
    (hW : ∃ w : W, w ≠ 0) : κ ≠ 0 := by
  have hcyc : ∀ w' : W, ∃ k : K, w' = k • κ := hrank1
  obtain ⟨w, hw⟩ := hW
  intro hk0
  obtain ⟨k, hk⟩ := hcyc w
  rw [hk0, smul_zero] at hk
  exact hw hk

/-- **THE UNIT FORM OF THE ORBIT COROLLARY.**  Over a field, the covering
multiples are units: every nonzero element of a rank-1 field module is a
UNIT multiple of the seed. -/
theorem unit_of_field_module_units {κ : W} (hrank1 : RankOneCyclic (K := K) κ)
    {w : W} (hw : w ≠ 0) :
    ∃ k : K, IsUnit k ∧ w = k • κ := by
  obtain ⟨k, hk, hk0⟩ := unit_of_field_module hrank1 hw
  exact ⟨k, isUnit_iff_ne_zero.mpr hk0, hk⟩

end AbstractUnitFace

/-- **THE SPAN-LINE FORM OF THE UNIT LAW.**  On the line spanned by a seed
`κ` in a module over a field, every nonzero element is a nonzero multiple of
the seed — the concrete instantiable form of the rank-1 unit corollary (no
subtype bookkeeping: the membership is stated in the ambient module). -/
theorem unit_orbit_of_span_line {K : Type*} [Field K] {M : Type*}
    [AddCommGroup M] [Module K M] {κ x : M}
    (hx : x ∈ Submodule.span K {κ}) (hne : x ≠ 0) :
    ∃ k : K, x = k • κ ∧ k ≠ 0 := by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨k, hk.symm, ?_⟩
  intro hk0
  rw [hk0, zero_smul] at hk
  exact hne hk.symm

/-! ## §5 The diagonal line: the concrete firing of the unit law -/

/-- **THE DIAGONAL LINE UNIT ORBIT.**  On the rational line spanned by the
diagonal seed's class in `H⁰` of the self-product world, the unit law of §4
fires: every nonzero element of the diagonal line is a nonzero rational
multiple of the diagonal class — the finite-point instance of the K3-square
unit content (`E · κ = W`, every nonzero element a unit multiple of
`κ = Ψ(id)`), carried on the diagonal line (the full `H⁰` of the
self-product world has rank `N²` over ℚ and is NOT rank-1; the rank-1
reading lives on the seed's line, exactly as the residual sector `W = Ψ(E)`
is the rank-1 summand of the K3-square fiber). -/
theorem diagonal_line_unit_orbit
    {x : RationalSingularCohomology (finitePointHodgeData (N * N)).analytification (2 * 0)}
    (hx : x ∈ Submodule.span ℚ
      {(finitePointHodgeData (N * N)).cycleClass 0 (diagonalCycle N)})
    (hne : x ≠ 0) :
    ∃ k : ℚ, x = k • (finitePointHodgeData (N * N)).cycleClass 0 (diagonalCycle N) ∧
      k ≠ 0 :=
  unit_orbit_of_span_line hx hne

/-! ## Receipts -/

#check pairIdx
#check pairIdx_injective
#check diagIdx
#check diagIdx_injective
#check diagonalCycle
#check diagonalCycle_class_read
#check diagonalIndicator_apply
#check diagonalCycle_class_pair_read
#check diagonalCycle_class_ne_zero
#check finitePointDiagonalSeed
#check diagonalSeed_ISEED_instance
#check diagonal_letters_id
#check RankOneCyclic
#check unit_of_field_module
#check seed_ne_zero_of_rank_one
#check unit_of_field_module_units
#check unit_orbit_of_span_line
#check diagonal_line_unit_orbit

#print axioms diagonalCycle_class_read
#print axioms diagonalCycle_class_pair_read
#print axioms diagonalCycle_class_ne_zero
#print axioms finitePointDiagonalSeed
#print axioms diagonal_letters_id
#print axioms unit_of_field_module
#print axioms seed_ne_zero_of_rank_one
#print axioms unit_of_field_module_units
#print axioms unit_orbit_of_span_line
#print axioms diagonal_line_unit_orbit

end GSTDiagonalSeedUnit

end -- noncomputable section
