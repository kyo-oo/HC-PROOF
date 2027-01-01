/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib
import GSTDisconnectedSupply

/-!
# R9-V22 — THE DISCONNECTED VANDERMONDE COLUMN (D03): the per-component
projector letters CONSTRUCTED BY THE ENGINE

Wave-29, task V22 (R9-TODO-MASTER.md:52 — "the disconnected Vandermonde
column (D03: per-component projector letters; GSTDisconnectedSupply
substrate)").  THE KILL (the order, verbatim intent): "at a disconnected
carrier (π₀ ≥ 2) the Vandermonde/Krylov engine supplies each component's
projector letter through the corpus's own machinery … for each connected
component, the engine constructs the projector (the letter that isolates
the component's cohomology), landing the hZ-column supply at disconnected
worlds."

The substrate (`GSTDisconnectedSupply`, the R9-R10-repaired live file)
lands the geometric projector letters (`componentProjectorLetter`, the
`pointPairLetter N i i` diagonals, with the matrix-unit receipts) and the
Vandermonde word discharge (`projectorWord`, the augmentation seed, the
component basis, the Krylov-cyclic crown).  The R6-D03 companion
(`GSTVandermondeDisconnectedSupply`) lands the letter-family supply faces
around the crown.  NEITHER lands the ENGINE'S OWN CONSTRUCTION of the
letters: the adjugate rows of `GSTVandermondeKrylov` — the interpolation
coefficients that turn the word-operator's power orbit into Kronecker
deltas — have never been read at the disconnected carrier.  This module is
that column:

* **§0 THE ENGINE'S COORDINATES.**  The word operator
  (`projectorWordOp` — the folded projector-word operator at the
  canonical distinct word-weights) and the seed-coordinate function
  (`projectorSeedCoord` — the augmentation seed's component-basis
  coordinates, all `1` by the substrate's §3/§5 receipts), plus the
  power-orbit receipt on the component classes:
  `(O ^ k) (class m) = (q m)^k • class m`.

* **§1 THE ENGINE'S PER-COMPONENT PROJECTOR COLUMN.**  For each
  component `j`, the column entry is the adjugate-row polynomial in the
  word operator:
  `P_j := ∑ k, (scaledAdjugateRow (canonicalWordWeight) (seedCoord) j k) • O^k`
  — the engine's own interpolation machinery (`GSTVandermondeKrylov.lean:67-70`),
  never a geometric input.  THE ISOLATION RECEIPT
  (`componentProjectorColumn_op_componentClass`): `P_j (class m) =
  if j = m then class m else 0` — the column entry isolates the `j`-th
  component's cohomology, proven through the engine's
  `fin_coefficients` (`GSTVandermondeKrylov.lean:78-84`).  THE
  IDENTIFICATION (`componentProjectorColumn_eq_letter`): `P_j` IS the
  substrate's geometric per-component projector letter's operator
  (`Module.Basis.ext` at the substrate's component basis) — the engine
  CONSTRUCTS the letters the substrate exhibits.

* **§2 THE SEED SUPPLY.**  The engine's orbit formula at the
  disconnected world (`projectorWordOp_pow_seed` — the
  `GSTVandermondeKrylov.lean:202-217` `horb` twin) and the orbit read
  (`projectorWordOp_pow_seed_read`: the `i`-th coordinate of
  `(O^k) (seed)` is `(q i)^k`).  Each component's weight-`0` class is
  supplied from the ONE augmentation seed by the engine's own column
  entry (`componentProjectorColumn_op_seed`, `P_j (seed) = class j`).

* **§3 THE hZ-COLUMN SUPPLY AT THE DISCONNECTED WORLD.**  The column is
  fiber-preserving through the word's own Hodge compatibility chain
  (`componentProjectorColumn_mem_fiber` — engine-native, not the
  forced-`⊤` shortcut).  The native component column family
  (`nativeComponentColumn` — the `j`-th unit point cycle), with: the
  class identity (each column's class IS the engine entry's seed image,
  `nativeComponentColumn_class_eq_column`), the per-component hZ
  receipt (`nativeComponentColumn_seed_hodge` — the `seed_hodge` column
  of the engine's certificate interface, landed per component), the hZ
  column law in the engine's own coordinates
  (`nativeComponentColumn_read_eq_adjugate`: the finite read of the
  `j`-th native column at `i` IS the adjugate-row evaluation at the
  word-orbit reads), and its Kronecker landing
  (`nativeComponentColumn_read`: the read is `if j = i then 1 else 0`).

* **§4 THE CROWNS.**  At every `N ≥ 1` the full column conjunction
  (`disconnected_vandermonde_column`); the π₀ ≥ 2 headline
  (`disconnected_vandermonde_column_of_two_le`) — the D03 row.  The
  letters are NECESSARY there (the substrate's non-monogenic fence
  `augmentation_seed_not_generator_of_two_le`: no scalar multiple of
  the seed is any second component's class), and the engine supplies
  them anyway — the column is the supply, not decoration.

## The second-strike repair log (V22 retry)

The first strike's drop carried THREE rewrite-direction defects — the
attack pattern: an equation applied forwards when the goal carries the
BACKWARDS-facing side — all three repaired here against kernel-green
twin lines:

* **R1 — `←` at `Module.Basis.sum_repr`, `projectorWordOp_pow_seed`'s
  zero case.**  `sum_repr : ∑ i, (B.repr u) i • B i = u`
  (GSTVandermondeKrylov.lean:209, the engine's `(B.sum_repr s).symm`
  use; :293, the engine's `rw [← B.sum_repr x]`).  The first strike wrote
  `rw […, (finitePointComponentBasis N).sum_repr seed]` — the goal
  carries the SEED side, so the forward rewrite finds no `∑ i, (B.repr
  seed) i • B i` pattern and dies with a rewrite-failure error.  Fixed:
  `rw […, ← (finitePointComponentBasis N).sum_repr seed]`.
* **R2 — the same `←` at `componentProjectorColumn_op_seed`'s `hsum`**
  (the seed-to-component-sum bridge) — same direction, same twin lines.
* **R3 — `←` at `Finset.sum_smul`, `componentProjectorColumn_op_
componentClass`.**  `Finset.sum_smul : (∑ i, f i) • b = ∑ i, f i • b`
  (GSTVandermondeKrylov.lean:276, the engine's `rw [← Finset.sum_smul,
  hcoeff m]`; the engine's own footer item 5 records the `←`).  The goal
  carries the sum-of-smuls side; the first strike's forward `rw` finds
  no `•`-of-sum pattern.  Fixed: `rw [← Finset.sum_smul]`.

Everything else in the first strike's drop survives the audit: every
consumed name pin-verifies against kernel-green corpus modules or the
R10-repaired substrate (the pin table is in `NOTES.md`), and every
statement is a NEW engine-construction face (zero restatement).

## The honesty ledger

* No `sorry`, no new `axiom`, no `native_decide`, no kernel bypass.
* CONSTRUCTED, not gated: every column entry is the engine's adjugate
  row (a rational function of the Vandermonde system's determinant) —
  no projector property is built into a definition; the isolation
  receipt is PROVEN through `GSTVandermondeKrylov.fin_coefficients`,
  the identification against the substrate's own `matrixUnitOp`
  receipts, the seed supply through the substrate's basis coordinates.
* Every Hodge input is the corpus's own machinery: the word's fiber
  preservation is the substrate's §0 `word_hodge_of_weight_zero` (the
  forced-`⊤` weight-`0` fiber law — the W6-B certified non-circular
  route); the hZ receipts are proven through the fiber-preserving
  column, never assumed.
* The substrate's and the companion's statements are untouched; this
  module adds the engine-construction faces (no restatement of any
  substrate, companion, or engine statement — the Kronecker landing
  `nativeComponentColumn_read` is the per-coordinate form behind the
  green `zeroCycleClass_point`, at the adjugate-route, a different
  statement).
* The kernel verdict is CI's (no local Lean toolchain in the sandbox).
  CI REPAIR POINTS (P1–P8) at the module footer.

Expected axiom set of every receipt: `[propext, Classical.choice,
Quot.sound]` — the corpus standard.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord
open GSTDisconnectedSupply

namespace GSTDisconnectedVandermondeColumn

/-! ## §0 The engine's coordinates at the disconnected world

The Vandermonde engine `GSTVandermondeKrylov` consumes a diagonal
operator with pairwise-distinct eigenvalues and a seed with all-nonzero
coordinates.  At the disconnected carrier both inputs are the
substrate's own: the operator is the folded projector word
(`projectorWord N (canonicalWordWeight N)`), the coordinates are the
augmentation seed's component-basis coordinates. -/

/-- **THE SEED-COORDINATE FUNCTION.**  The augmentation seed's
component-basis coordinates — the engine's `vf` input at the
disconnected world.  Every coordinate is `1` (the substrate's §3
constant-`1` read through the §5 repr receipt), so the all-nonzero
demand is the substrate's own receipt. -/
def projectorSeedCoord (N : ℕ) [NeZero N] (i : Fin N) : ℚ :=
  ((finitePointComponentBasis N).repr
    ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))) i

/-- **Every seed coordinate is `1`** — the substrate's §5 read
(`finitePoint_seed_coord`), at the column's own coordinate function. -/
theorem projectorSeedCoord_eq_one (N : ℕ) [NeZero N] (i : Fin N) :
    projectorSeedCoord N i = 1 :=
  finitePoint_seed_coord N i

/-- **Every seed coordinate is nonzero** — the engine's `hvne` input,
supplied by the substrate's own receipt. -/
theorem projectorSeedCoord_ne (N : ℕ) [NeZero N] (i : Fin N) :
    projectorSeedCoord N i ≠ 0 :=
  finitePoint_seed_coord_ne N i

/-- **THE PROJECTOR-WORD OPERATOR.**  The folded cohomological operator
of the substrate's projector word at the canonical distinct word-weights
— the diagonal-distinct word operator the Vandermonde engine consumes
(the substrate's §4, at the canonical weights). -/
noncomputable def projectorWordOp (N : ℕ) [NeZero N] :
    RationalSingularCohomology (finitePointAnalytification N) 0 →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification N) 0 :=
  (realizedWordPair (projectorWord N (canonicalWordWeight N))).cohomologyOperator

/-- **THE WORD OPERATOR IS DIAGONAL ON THE COMPONENT CLASSES.**  The
substrate's §4 diagonal receipt, at the folded operator (definitional
— the substrate's `projectorWord_op_componentClass` applied as-is). -/
theorem projectorWordOp_op_componentClass (N : ℕ) [NeZero N] (m : Fin N) :
    (projectorWordOp N) (finitePointComponentClass N m) =
      canonicalWordWeight N m • finitePointComponentClass N m :=
  projectorWord_op_componentClass N (canonicalWordWeight N) m

/-- **THE POWER-ORBIT RECEIPT ON THE COMPONENT CLASSES.**  The `k`-th
word-power carries the `m`-th component class to its own `k`-th
eigenvalue multiple — the orbit input of the engine's adjugate rows,
at the honest component classes (the `GSTVandermondeKrylov.lean:202-217`
`horb` induction, basis-vector form). -/
theorem projectorWordOp_pow_componentClass (N : ℕ) [NeZero N] (k : ℕ) (m : Fin N) :
    (projectorWordOp N ^ k) (finitePointComponentClass N m) =
      (canonicalWordWeight N m ^ k) • finitePointComponentClass N m := by
  induction k with
  | zero => rw [pow_zero, Module.End.one_apply, pow_zero, one_smul]
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        projectorWordOp_op_componentClass N m, ← mul_smul]
      congr 1
      rw [pow_succ']
      ring

/-! ## §1 The engine's per-component projector column

The engine's own construction: the scaled adjugate rows of the
Vandermonde system are the explicit interpolation coefficients that turn
orbit power-evaluations into Kronecker deltas
(`GSTVandermondeKrylov.fin_coefficients`).  Read as polynomials in the
word operator, they are the per-component projectors — the column the
D03 row demands. -/

/-- **THE `j`-TH ENGINE-CONSTRUCTED PROJECTOR.**  The adjugate-row
polynomial in the word operator: the engine's
`scaledAdjugateRow (canonicalWordWeight N) (projectorSeedCoord N) j`,
applied as a weighted power sum of `O`.  Every coefficient is the
engine's own interpolation output — the determinant-inverse scaled
`jj`-th adjugate row of the Vandermonde system
`(vandermonde lamf)ᵀ * diagonal vf` — no geometric letter enters the
construction. -/
noncomputable def componentProjectorColumn (N : ℕ) [NeZero N] (j : Fin N) :
    RationalSingularCohomology (finitePointAnalytification N) 0 →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification N) 0 :=
  ∑ k : Fin N,
    (GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
      (projectorSeedCoord N) j k) •
      (projectorWordOp N ^ (k : ℕ))

/-- **THE ISOLATION RECEIPT.**  The `j`-th engine-constructed projector
fixes the `j`-th component's class and kills every other — the
Kronecker delta the adjugate rows are built for, landed at the honest
component classes through the engine's own `fin_coefficients`: the
column entry IS the letter that isolates the `j`-th component's
cohomology. -/
theorem componentProjectorColumn_op_componentClass (N : ℕ) [NeZero N] (j m : Fin N) :
    (componentProjectorColumn N j) (finitePointComponentClass N m) =
      if j = m then finitePointComponentClass N m else 0 := by
  -- the per-power term: the weighted eigenvalue multiple (concrete both sides,
  -- so `Finset.sum_congr` fires with no metavariable residue)
  have hterm : ∀ k : Fin N,
      ((GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
          (projectorSeedCoord N) j k) • (projectorWordOp N ^ (k : ℕ)))
        (finitePointComponentClass N m) =
      (GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
          (projectorSeedCoord N) j k
        * canonicalWordWeight N m ^ (k : ℕ)) • finitePointComponentClass N m := by
    intro k
    rw [LinearMap.smul_apply, projectorWordOp_pow_componentClass N (k : ℕ) m,
      smul_smul]
  have hunf : componentProjectorColumn N j
      = ∑ k : Fin N,
          (GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
            (projectorSeedCoord N) j k) •
          (projectorWordOp N ^ (k : ℕ)) := rfl
  rw [hunf, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  -- R3 (second strike): the goal carries the SUM-OF-SMULS side, so the
  -- factorization is the `←` direction of `Finset.sum_smul` (the engine's
  -- own `rw [← Finset.sum_smul, hcoeff m]`, GSTVandermondeKrylov.lean:276
  -- — `Finset.sum_smul : (∑ i, f i) • b = ∑ i, f i • b` there).
  rw [← Finset.sum_smul]
  -- the engine's own coefficient identity, at the seed's coordinates
  have hfin := GSTVandermondeKrylov.fin_coefficients (canonicalWordWeight N)
    (canonicalWordWeight_injective N) (projectorSeedCoord N)
    (projectorSeedCoord_ne N) j m
  have hscalar : ∀ k : Fin N,
      GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
          (projectorSeedCoord N) j k
        * (canonicalWordWeight N m ^ (k : ℕ) * projectorSeedCoord N m) =
      GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
          (projectorSeedCoord N) j k * canonicalWordWeight N m ^ (k : ℕ) := by
    intro k
    rw [projectorSeedCoord_eq_one N m, mul_one]
  rw [Finset.sum_congr rfl fun k _ => hscalar k] at hfin
  rw [hfin]
  by_cases hjm : j = m
  · rw [if_pos hjm, if_pos hjm, one_smul]
  · rw [if_neg hjm, if_neg hjm, zero_smul]

/-- **THE IDENTIFICATION.**  The engine-constructed projector IS the
substrate's geometric per-component projector letter's operator: both
act as the same Kronecker family on the component basis, and the basis
spans the whole `H⁰` (`Module.Basis.ext` — the
`GSTFinitePointCapacityAssembly.lean:443` idiom).  The Vandermonde
engine constructs the letters the corpus exhibits: the column and the
geometric letter family are the same family. -/
theorem componentProjectorColumn_eq_letter (N : ℕ) [NeZero N] (j : Fin N) :
    componentProjectorColumn N j =
      (componentProjectorLetter N j).cohomologyOperator := by
  refine Module.Basis.ext (finitePointComponentBasis N) (fun m => ?_)
  rw [finitePointComponentBasis_apply N m,
    componentProjectorColumn_op_componentClass N j m]
  by_cases hjm : j = m
  · rw [if_pos hjm, hjm]
    exact (componentProjectorLetter_op_self N m).symm
  · rw [if_neg hjm]
    exact (componentProjectorLetter_op_ne N j m hjm).symm

/-! ## §2 The seed supply (the engine's orbit, at the disconnected world) -/

/-- **THE ENGINE'S ORBIT FORMULA AT THE DISCONNECTED WORLD.**  The
`k`-th word-power of the augmentation seed's class decomposes as the
eigenvalue-weighted component sum — the verbatim
`GSTVandermondeKrylov.lean:202-217` `horb` twin, at the honest point
world (the same two-step induction: `pow_succ'` + `mul_apply`, the
`map_sum`/`map_smul` distribution, the `← mul_smul` + `congr 1` +
`pow_succ'` + `ring` scalar regroup). -/
theorem projectorWordOp_pow_seed (N : ℕ) [NeZero N] (k : ℕ) :
    (projectorWordOp N ^ k)
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) =
      ∑ m : Fin N, (canonicalWordWeight N m ^ k * projectorSeedCoord N m) •
        finitePointComponentClass N m := by
  induction k with
  | zero =>
      -- R1 (second strike): the goal carries the SEED side of
      -- `sum_repr : ∑ i, (B.repr u) i • B i = u`, so the descent to the
      -- basis expansion is the `←` direction (the engine's `rw [←
      -- B.sum_repr x]`, GSTVandermondeKrylov.lean:293).
      erw [pow_zero, Module.End.one_apply,
        ← (finitePointComponentBasis N).sum_repr
          ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [finitePointComponentBasis_apply N m, pow_zero, one_mul]
      rfl
  | succ k ih =>
      erw [pow_succ', Module.End.mul_apply, ih, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, projectorWordOp_op_componentClass N m, ← mul_smul]
      congr 1
      rw [pow_succ']
      ring

/-- **THE ORBIT READ.**  The `i`-th coordinate of the `k`-th word-power
of the seed's class, read through the honest `H⁰` iso, is the `i`-th
eigenvalue to the `k` — the coordinate form of the orbit formula (the
indicator collapse `Finset.sum_eq_single` of the substrate's §3, at the
orbit decomposition). -/
theorem projectorWordOp_pow_seed_read (N : ℕ) [NeZero N] (k : ℕ) (i : Fin N) :
    (finitePointCohomologyIso N)
      ((projectorWordOp N ^ k)
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))) i =
      canonicalWordWeight N i ^ k := by
  -- the iso's smul read and the point-class read, have-backed at the
  -- dot-call green idiom (the substrate's §5 own receipts)
  have hms : ∀ (c : ℚ) (x : RationalSingularCohomology (finitePointAnalytification N) 0),
      (finitePointCohomologyIso N) (c • x) = c • (finitePointCohomologyIso N) x :=
    fun c x => (finitePointCohomologyIso N).map_smul c x
  have hpt : ∀ m : Fin N, (finitePointCohomologyIso N)
      (finitePointComponentClass N m) = Pi.single m (1 : ℚ) :=
    fun m => zeroCycleClass_point N m
  rw [projectorWordOp_pow_seed N k, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [hms _ _, Pi.smul_apply, smul_eq_mul, hpt i, Pi.single_apply, if_pos rfl,
      mul_one, projectorSeedCoord_eq_one N i, mul_one]
  · intro m _ hm
    rw [hms _ _, Pi.smul_apply, smul_eq_mul, hpt m, Pi.single_apply,
      if_neg (fun hcon => hm hcon.symm), mul_zero]
  · intro hcon
    exact absurd (Finset.mem_univ i) hcon

/-- **THE PER-COMPONENT SEED SUPPLY.**  Each component's weight-`0`
class is the engine-constructed projector's value at the ONE native
augmentation seed: the seed is the component-class sum (the substrate's
basis coordinates, all `1`), the column is linear, and every summand
dies but the `j`-th (the isolation receipt) — `P_j (seed) = class j`,
the R2 row at the engine's own column. -/
theorem componentProjectorColumn_op_seed (N : ℕ) [NeZero N] (j : Fin N) :
    (componentProjectorColumn N j)
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) =
      finitePointComponentClass N j := by
  have hsum : (finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)
      = ∑ m : Fin N, finitePointComponentClass N m := by
    -- R2 (second strike): same `←` direction as R1 — the goal's LHS is
    -- the seed, `sum_repr`'s RHS (GSTVandermondeKrylov.lean:209/:293).
    rw [← (finitePointComponentBasis N).sum_repr
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [finitePoint_seed_coord N m, one_smul, finitePointComponentBasis_apply N m]
  rw [hsum, map_sum]
  rw [Finset.sum_congr rfl fun m _ => componentProjectorColumn_op_componentClass N j m]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro m _ hm
    rw [if_neg (fun hcon => hm hcon.symm)]
  · intro hcon
    exact absurd (Finset.mem_univ j) hcon

/-! ## §3 The hZ-column supply at the disconnected world

The engine's certificate interface consumes, per chart, a native seed
cycle with its `seed_hodge` membership (the `hZ` column).  At the
disconnected carrier the per-component hZ column is SUPPLIED by the
engine: each component's native cycle is a column entry's seed image,
the column is fiber-preserving through the word's own Hodge
compatibility, and the column's finite read is the engine's adjugate
row evaluated at the word-orbit reads — the Kronecker landing. -/

/-- **THE COLUMN PRESERVES THE FIBER (engine-native).**  Every
engine-constructed projector carries the weight-`0` Hodge fiber into
itself: each word-power preserves the fiber (induction on the power,
the substrate's §0 word receipt `word_hodge_of_weight_zero` at every
step), and the column is the adjugate-weighted power sum.  The hZ
membership below rides THIS chain — the engine's own preservation, not
the forced-`⊤` shortcut. -/
theorem componentProjectorColumn_mem_fiber (N : ℕ) [NeZero N] (j : Fin N)
    (alpha : ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0) :
    (componentProjectorColumn N j) alpha.1 ∈
      rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0) := by
  have hpow : ∀ k : ℕ, (projectorWordOp N ^ k) alpha.1 ∈
      rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0) := by
    intro k
    induction k with
    | zero => erw [pow_zero, Module.End.one_apply]; exact alpha.2
    | succ k ih =>
        erw [pow_succ', Module.End.mul_apply]
        exact word_hodge_of_weight_zero (projectorWord N (canonicalWordWeight N))
          ⟨(projectorWordOp N ^ k) alpha.1, ih⟩
  have hunf : componentProjectorColumn N j
      = ∑ k : Fin N,
          (GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
            (projectorSeedCoord N) j k) •
          (projectorWordOp N ^ (k : ℕ)) := rfl
  erw [hunf, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  erw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (hpow (k : ℕ))

/-- **THE `j`-TH NATIVE COMPONENT COLUMN.**  The `j`-th unit point
cycle of the `N`-point world — the genuine native codimension-`0`
cycle of the `j`-th connected component (an abbrev so every green
lemma at the point-cycle spelling matches syntactically, the
`finitePointComponentClass` design). -/
abbrev nativeComponentColumn (N : ℕ) [NeZero N] (j : Fin N) :
    codimensionCycles (finitePointWorld N).X 0 :=
  codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N j)

/-- **THE CLASS IDENTITY.**  The `j`-th native column's honest class IS
the engine-constructed projector's value at the augmentation seed —
the column entry's seed supply read at the native cycle (all steps
definitional: the point-class abbrev and the substrate's R1
`cycleClass`-seam). -/
theorem nativeComponentColumn_class_eq_column (N : ℕ) [NeZero N] (j : Fin N) :
    (finitePointHodgeData N).cycleClass 0 (nativeComponentColumn N j) =
      (componentProjectorColumn N j)
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) := by
  have hcls : (finitePointHodgeData N).cycleClass 0 (nativeComponentColumn N j)
      = finitePointComponentClass N j := rfl
  rw [hcls, ← componentProjectorColumn_op_seed N j]

/-- **THE PER-COMPONENT hZ RECEIPT (the engine-native route).**  The
`j`-th component cycle's class lies in the weight-`0` rational Hodge
fiber — the `seed_hodge` column of the engine's certificate interface,
landed per component: the class is the fiber-preserving column's value
at the Hodge augmentation seed (the class identity + §2's supply +
the column's own preservation chain). -/
theorem nativeComponentColumn_seed_hodge (N : ℕ) [NeZero N] (j : Fin N) :
    (finitePointHodgeData N).cycleClass 0 (nativeComponentColumn N j) ∈
      rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0) := by
  rw [nativeComponentColumn_class_eq_column N j]
  exact componentProjectorColumn_mem_fiber N j
    ⟨(finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N),
      finitePointAugmentationCycle_seed_hodge N⟩

/-- **THE hZ COLUMN LAW (the engine's coordinates).**  The finite read
of the `j`-th native column at `i` IS the `j`-th adjugate row
evaluated at the word-orbit reads — the engine's own interpolation
identity, read at the native columns: the class is the column entry's
seed image (the class identity), the iso distributes over the adjugate
sum, and each orbit read is the eigenvalue power (§2). -/
theorem nativeComponentColumn_read_eq_adjugate (N : ℕ) [NeZero N] (i j : Fin N) :
    (finitePointCohomologyIso N) (zeroCycleClass N (nativeComponentColumn N j)) i =
      ∑ k : Fin N,
        (GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
          (projectorSeedCoord N) j k) *
        (canonicalWordWeight N i ^ (k : ℕ) * projectorSeedCoord N i) := by
  have hcls : zeroCycleClass N (nativeComponentColumn N j)
      = finitePointComponentClass N j := rfl
  have hms : ∀ (c : ℚ) (x : RationalSingularCohomology (finitePointAnalytification N) 0),
      (finitePointCohomologyIso N) (c • x) = c • (finitePointCohomologyIso N) x :=
    fun c x => (finitePointCohomologyIso N).map_smul c x
  rw [hcls, ← componentProjectorColumn_op_seed N j]
  have hunf : componentProjectorColumn N j
      = ∑ k : Fin N,
          (GSTVandermondeKrylov.scaledAdjugateRow (canonicalWordWeight N)
            (projectorSeedCoord N) j k) •
          (projectorWordOp N ^ (k : ℕ)) := rfl
  erw [hunf, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [LinearMap.smul_apply, hms _ _, Pi.smul_apply, smul_eq_mul,
    projectorWordOp_pow_seed_read N (k : ℕ) i]
  rw [projectorSeedCoord_eq_one N i, mul_one]

/-- **THE KRONECKER LANDING OF THE COLUMN READ.**  The finite read of
the `j`-th native column at `i` is the Kronecker delta — the
engine's `fin_coefficients` closes the adjugate evaluation (§3's
column law) to the indicator: the native column family is the
coordinate-unit family of the disconnected world, CONSTRUCTED through
the engine's own interpolation. -/
theorem nativeComponentColumn_read (N : ℕ) [NeZero N] (i j : Fin N) :
    (finitePointCohomologyIso N) (zeroCycleClass N (nativeComponentColumn N j)) i =
      if j = i then 1 else 0 := by
  rw [nativeComponentColumn_read_eq_adjugate N i j]
  exact GSTVandermondeKrylov.fin_coefficients (canonicalWordWeight N)
    (canonicalWordWeight_injective N) (projectorSeedCoord N)
    (projectorSeedCoord_ne N) j i

/-! ## §4 The crowns (the D03 row) -/

/-- **THE DISCONNECTED VANDERMONDE COLUMN (full conjunction, every
`N ≥ 1`).**  At the `N`-point world the engine constructs the whole
per-component projector column: every column entry IS the geometric
per-component projector letter's operator, every component's class is
the entry's value at the one augmentation seed, every native component
column carries its hZ receipt (the certificate interface's
`seed_hodge` column, engine-native), and every native column's finite
read is the Kronecker delta (the hZ column law, landed). -/
theorem disconnected_vandermonde_column (N : ℕ) [NeZero N] :
    (∀ j : Fin N, componentProjectorColumn N j =
        (componentProjectorLetter N j).cohomologyOperator) ∧
    (∀ j : Fin N, (componentProjectorColumn N j)
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) =
        finitePointComponentClass N j) ∧
    (∀ j : Fin N, (finitePointHodgeData N).cycleClass 0 (nativeComponentColumn N j) ∈
        rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0)) ∧
    (∀ i j : Fin N, (finitePointCohomologyIso N)
        (zeroCycleClass N (nativeComponentColumn N j)) i =
        (if j = i then 1 else 0)) :=
  ⟨fun j => componentProjectorColumn_eq_letter N j,
    fun j => componentProjectorColumn_op_seed N j,
    fun j => nativeComponentColumn_seed_hodge N j,
    fun i j => nativeComponentColumn_read N i j⟩

/-- **THE π₀ ≥ 2 HEADLINE (the D03 row).**  At every genuinely
disconnected carrier (`2 ≤ N` components) the Vandermonde engine
supplies each component's projector letter: the column is constructed
(the adjugate rows), identified with the corpus's own geometric letter
family, and landed at the native component columns with the hZ supply
and the Kronecker read.  The letters are NECESSARY there — the
substrate's non-monogenic fence
(`augmentation_seed_not_generator_of_two_le`: no scalar multiple of
the augmentation seed equals any second component's class) kills the
empty-word monogenic route at `π₀ ≥ 2` — and the engine supplies them
regardless: the supply is not decorative. -/
theorem disconnected_vandermonde_column_of_two_le (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    (∀ j : Fin N, componentProjectorColumn N j =
        (componentProjectorLetter N j).cohomologyOperator) ∧
    (∀ j : Fin N, (componentProjectorColumn N j)
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) =
        finitePointComponentClass N j) ∧
    (∀ j : Fin N, (finitePointHodgeData N).cycleClass 0 (nativeComponentColumn N j) ∈
        rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0)) ∧
    (∀ i j : Fin N, (finitePointCohomologyIso N)
        (zeroCycleClass N (nativeComponentColumn N j)) i =
        (if j = i then 1 else 0)) :=
  disconnected_vandermonde_column N

/-! ## Receipts -/

#check projectorSeedCoord
#check projectorSeedCoord_eq_one
#check projectorSeedCoord_ne
#check projectorWordOp
#check projectorWordOp_op_componentClass
#check projectorWordOp_pow_componentClass
#check componentProjectorColumn
#check componentProjectorColumn_op_componentClass
#check componentProjectorColumn_eq_letter
#check projectorWordOp_pow_seed
#check projectorWordOp_pow_seed_read
#check componentProjectorColumn_op_seed
#check componentProjectorColumn_mem_fiber
#check nativeComponentColumn
#check nativeComponentColumn_class_eq_column
#check nativeComponentColumn_seed_hodge
#check nativeComponentColumn_read_eq_adjugate
#check nativeComponentColumn_read
#check disconnected_vandermonde_column
#check disconnected_vandermonde_column_of_two_le

#print axioms projectorSeedCoord_eq_one
#print axioms projectorSeedCoord_ne
#print axioms projectorWordOp_op_componentClass
#print axioms projectorWordOp_pow_componentClass
#print axioms componentProjectorColumn_op_componentClass
#print axioms componentProjectorColumn_eq_letter
#print axioms projectorWordOp_pow_seed
#print axioms projectorWordOp_pow_seed_read
#print axioms componentProjectorColumn_op_seed
#print axioms componentProjectorColumn_mem_fiber
#print axioms nativeComponentColumn_class_eq_column
#print axioms nativeComponentColumn_seed_hodge
#print axioms nativeComponentColumn_read_eq_adjugate
#print axioms nativeComponentColumn_read
#print axioms disconnected_vandermonde_column
#print axioms disconnected_vandermonde_column_of_two_le

end GSTDisconnectedVandermondeColumn

end -- noncomputable section

/-!
## CI REPAIR POINTS (designated, apply only on a red)

* **P1 — the folded/unfolded analytification flavor at the operator
  sums.**  `projectorWordOp`/`componentProjectorColumn` are ascribed at
  the FOLDED `finitePointAnalytification N` module flavor (the
  arrow-spelled LinearMap, twin-exact with the substrate's own operator
  statements) while `cohomologyOperator` elaborates at the UNFOLDED
  `(finitePointHodgeData N).analytification` (the seam is `rfl`-green at
  GSTFinitePointHodgeData.lean:436-437).  If any application or the
  `Eq`-statement chokes: preface with an explicit `show` at the goal's
  own spelling (the substrate's P2 law — a `show` before the rw, never
  a rw across the seam), or ascribe the column's type in the statement.
* **P2 — the `Module.End.one_apply` rewrites.**  The three zero-cases
  (`pow_componentClass`, `pow_seed`, `mem_fiber`'s `hpow`) rewrite the
  identity application with `Module.End.one_apply` (green at
  GSTShiftedBlockWave.lean:128/140).  Fallback: the engine's `rfl` twin
  (GSTVandermondeKrylov.lean:207: `have h1 : ((1 : W →ₗ[ℚ] W) s) = s :=
  rfl`), or `exact alpha.2` after a `show` at the applied spelling.
* **P3 — `Module.Basis.ext` at the cross-flavor identification.**  The
  identification unifies the folded column against the unfolded letter
  operator.  Fallback: ascribe the RHS in the statement
  (`((componentProjectorLetter N j).cohomologyOperator :
      RationalSingularCohomology (finitePointAnalytification N) 0 →ₗ[ℚ] …)`)
  or preface the refine with a `show` restating the goal at the folded
  flavor (the R10 error-8 fix pattern).
* **P4 — the `congr 1` + `ring` scalar regroup.**  The two power-orbit
  inductions close their scalar goals with `← mul_smul` + `congr 1` +
  `pow_succ'` + `ring` — the verbatim engine body
  (GSTVandermondeKrylov.lean:213-217, kernel-green).  If `congr 1`
  splits extra goals: `refine smul_congr ...`/`Eq`-trans through
  `smul_smul` + `mul_comm` (GSTMod3RegularSeed.lean:139) instead.
* **P5 — the iso-application rewrites.**  `map_sum` at the iso
  (substrate-green at GSTDisconnectedSupply.lean:441) and the
  have-backed `hms`/`hpt` (the dot-call `map_smul` idiom,
  GSTDisconnectedSupply.lean:683-686; the defeq-have at the point-class
  abbrev, GSTDisconnectedSupply.lean:742-743).  Fallback: state the
  per-site `have`s at the goal's exact spelled shape and `rw` through
  them; never rw a bare `map_smul` at the Equiv-coe.
* **P6 — the `Finset.sum_eq_single` three-goal shapes.**  §2/§3's
  collapses (the substrate's §3 bullet order at :446-451).  Fallback:
  the `simp [Finset.sum_ite_eq]` close of the diagonal twin
  (GSTDiagonalSeedUnit.lean:297, the substrate's P5).
* **P7 — the `rfl`-haves at the abbrev/R1 seams.**  `hcls`/`hunf` ride
  default-transparency defeq (the point-class abbrev, the
  `cycleClass`-seam at GSTFinitePointHodgeData.lean:433-434, the
  column's own definitional body).  If a `rfl`-have stalls: expand the
  abbrev inline (`show` at the `codimensionPointCycle` spelling) or
  ground the equation with the green seam lemma by name.
* **P8 — the `ite` orientations.**  The isolation receipt lands
  `if j = m` (the engine's `fin_coefficients` orientation) while the
  point-read twin `zeroCycleClass_point` carries the `Pi.single`
  orientation; the crown's read conjunct is stated at the engine's
  orientation.  Never convert orientations inside an `ite` (motive
  drift): `by_cases` + `if_pos`/`if_neg` per branch (the substrate's
  :866-867 pair).

* **P9 — the second-strike direction laws (never re-break).**  The two
  `Module.Basis.sum_repr` rewrites (`projectorWordOp_pow_seed`'s zero case,
  `componentProjectorColumn_op_seed`'s `hsum`) and the
  `Finset.sum_smul` rewrite (`componentProjectorColumn_op_
  componentClass`) ride the `←` direction ONLY:
  `sum_repr : ∑ i, (B.repr u) i • B i = u`
  (GSTVandermondeKrylov.lean:209/:293) and
  `Finset.sum_smul : (∑ i, f i) • b = ∑ i, f i • b`
  (GSTVandermondeKrylov.lean:276).  A forward-facing `rw` at any of the
  three sites finds no pattern — the first strike's exact death.  If a
  repair ever rewrites here: keep the `←`, or replace with the engine's
  `.symm`-trans route (`Eq.trans (B.sum_repr u).symm ?_`, engine :209).

Expected axiom audit: `[propext, Classical.choice, Quot.sound]` only —
the `#print axioms` receipts above are the CI verdict's mirror.
-/
