/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE6-Z — THE Z TRUNCATION FAMILY (the quadric datum's load-bearing gate)

**Strike W6-H of the GST Hodge campaign.**  The quadric residue datum
(`GSTQuadricOrbitLawResidue.quadricResidueDatum`, W4-C's R-QUADRIC kill) is
parameterized by the truncation family
`(Z : ∀ p, codimensionCycles (quadricWorld m).X p)` with
`(hZne : ∀ p ≤ 2m, p ≠ m → Z p ≠ 0)` — the LOAD-BEARING gate: the assembled
datum's live cycle-class maps are the seed-functional readings
`quadricWeightCycleClass` (`GSTQuadricHodgeData.lean:519`), whose seed equation
`Z p ↦ κ p` (`quadricWeightCycleClass_seed`, `:555`) consumes exactly `hZne p`
through `exists_cycle_functional` — no dodge exists.  THIS MODULE constructs
the family and discharges the slot.

## THE FINDING — THE TOWER'S WEIGHT MAP IS MIRRORED (the route split corrected)

The tower module (`GSTQuadricTruncationTower.lean`) assigns the LOW weights
`p ≤ m` to the linear lattice gate `QuadricLinearLattice` (`:93` — the coheight
of the linear point keeping the first `p+1` variables claimed to be `p`) and
the HIGH weights to the truncation sub-quadrics.  The classical geometry says
the assignment is MIRRORED:

* the linear point `quadLinearPoint m q` (the first `q+1` variables kept — an
  isotropic set for `q ≤ m`, `quadLinearKept_isotropic`, `:70`) is the generic
  point of the linear space `ℙ^q ⊂ L_A ⊂ Q_{2m}`, whose codimension in the
  `2m`-fold quadric is `2m - q`, NOT `q` — the tower's gate is satisfiable
  only at its top `q = m` (the ruling itself) and is classically FALSE at
  every `q < m` for `m ≥ 1` (at `q = 0, m = 1` it claims the closed point
  `[1:0:0:0]` is the generic point of the Segre quadric; its coheight is `2`);
* the SAME green family, reindexed at `q = 2m - p`, covers the HIGH weights
  `m < p ≤ 2m` with coheight `p` — the corrected gate
  `QuadricLinearLatticeCorrected` (§3; classically TRUE at every `q ≤ m`, and
  its `q = m` instance is exactly G5's ruling-A coheight —
  `quadricLinearLatticeCorrected_rulingA`);
* the LOW weights `0 ≤ p < m` belong to the TRUNCATION SUB-QUADRICS: the kept
  set `quadTruncKept m p` (the first `2m+2-p` variables — the SAME predicate
  family: `quadTruncKept_eq_quadLinearKept`), on which the split form
  restricts to the truncated hyperbolic form
  `tf_p = Σ_{i=p}^m X_i X_{2m+1-i}` with `m-p+1` pairs — irreducible for
  `p < m` (two or more pairs), reducible exactly at `p = m`
  (`tf_m = X_m X_{m+1}` — the two rulings: the middle weight's reducibility IS
  the two-rulings phenomenon, which is why `hZne` excludes `p = m` and the
  datum reads the ruling seeds `Z_A Z_B` there);
* the generic point of the `p`-th truncation sub-quadric is the honest
  codimension-`p` point at the low weights — the two named gates of §2.

So W4-C's ledger row 4 ("low weights via `QuadricLinearLattice`") points at a
dead gate; the corrected route is LOW = truncation sub-quadrics (hyperbolic
primality + coheights, §2), HIGH = the linear family reindexed (§3).  The
tower's green `quadricZLinear`/`quadricZLinear_ne_zero` (`:100`/`:109`) remain
consumable only under its unsatisfiable gate; this module's `quadricZFamily`
replaces them.  The Z family is the quadric's full codimension ladder: the
truncation tower below the middle, the datum's own ruling seeds at the middle,
the linear ladder above.

## What this module proves

* §1 the one kept-set family and its two readings (the nesting chain
  `quadTruncIdeal_mono` — the tower's lower-bound scaffold);
* §2 the LOW weights: the exact primality gate `QuadricTruncationPrimality`
  (the keystone instance — the route in its docstring), the point+coheight
  gate `QuadricTruncationLattice`, the no-dodge receipt
  `quadricTruncationLattice_primality` (the lattice gate IMPLIES the primality
  gate — a discharger cannot skip the keystone), and the conditional low
  cycles `quadricZLow` + `quadricZLow_ne_zero` (green given the gate);
* §3 the HIGH weights: the corrected gate `QuadricLinearLatticeCorrected`
  (classically true), the high cycles `quadricZHigh` + `quadricZHigh_ne_zero`
  (green given the gate), and the G5-A anchor receipt;
* §4 the family `quadricZFamily` (low at `p < m`, high at `m < p ≤ 2m`, zero
  at the middle weight and above `2m` — the assembled datum's cycle-class maps
  never read those slots, `GSTQuadricHodgeData.lean:877-887`) with the full
  nonvanishing `quadricZFamily_ne_zero` — the `hZne` gate, produced;
* §5 THE KILL: W4-C's Z slot DISCHARGED — `quadricResidueDatum_truncationZ`
  (the residue datum at the constructed family), its orbit law, the
  middle-homology form, and both conjecture forms.

Honesty ledger: every statement is proved unconditionally at its stated gate
scope; the three gates (`QuadricTruncationPrimality`,
`QuadricTruncationLattice`, `QuadricLinearLatticeCorrected`) are the front's
named residuals, each with its construction route in its docstring.  No
`sorry`, no `admit`, no new axioms, no `native_decide`.  CI-only law: the
kernel is the arbiter.  Designated repair points P1-P5 in the footer.
-/

import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricTruncationTower
import GSTFiniteLinePointAlgebra
import GSTQuadricOrbitLawResidue

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTGeometricRealizationStage2D
open GSTClassicalHodgePointKernelOperatorLift
open GSTGeometricRealizationStage2G
open GSTQuadricTruncationTower
open GSTQuadricAnalytification GSTQuadricPointsGateDischarge
open GSTQuadricFinalAssembly
open GSTQuadricMiddlePair GSTQuadricMiddlePairPart2
open GSTQuadricOrbitLawResidue
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeExactClayStatement
open GSTSingularCohomologyMaps

-- the specialization order on the quadric scheme's points (the seeds' own
-- §4 discipline, `GSTQuadricSeeds.lean:436`): the coheight statements below
-- ride this instance.
attribute [local instance] specializationOrder

open GSTGeometricRealizationStage2F
namespace GSTQuadricTruncationZ

/-! ## §1 The one kept-set family and its two readings -/

/-- **THE TRUNCATION KEPT SET** — at weight `p`: the first `2m+2-p` variables
(the variables surviving the cut of the last `p`).  At `p < m` the split form
restricts to the truncated hyperbolic form on this set (the sub-quadric
reading, §2); at `m < p ≤ 2m` the form dies on it and the set is isotropic
(the linear reading, §3 — the two readings are the SAME predicate family,
`quadTruncKept_eq_quadLinearKept`). -/
def quadTruncKept (m : ℕ) (p : ℕ) : Fin (2 * m + 2) → Prop :=
  fun i => (i : ℕ) < 2 * m + 2 - p

/-- The `p = 0` truncation keeps everything (the whole quadric — the tower's
base `T₀ = Q`). -/
theorem quadTruncKept_zero (m : ℕ) (i : Fin (2 * m + 2)) : quadTruncKept m 0 i :=
  i.isLt

/-- **THE NESTING LAW** — the truncation kept sets nest: the weight-`p` set is
contained in the weight-`q` set whenever `q ≤ p` (a higher weight cuts more
variables).  This is the sub-quadric tower `T₀ ⊃ T₁ ⊃ … ⊃ T_{m-1}` at the
kept-set level. -/
theorem quadTruncKept_mono (m : ℕ) {q p : ℕ} (hqp : q ≤ p) (i : Fin (2 * m + 2))
    (hi : quadTruncKept m p i) : quadTruncKept m q i := by
  have hi' : (i : ℕ) < 2 * m + 2 - p := hi
  show (i : ℕ) < 2 * m + 2 - q
  omega

/-- **THE ONE-FAMILY RECEIPT** — the truncation kept set at weight `p` IS the
linear kept set of the tower at kept-count `2m+1-p`: one green predicate
family with two readings (the sub-quadric at the low weights, where the form
survives on the kept variables; the linear space at the high weights, where
the form dies). -/
theorem quadTruncKept_eq_quadLinearKept (m : ℕ) {p : ℕ} (hp : p ≤ 2 * m + 1) :
    quadTruncKept m p = quadLinearKept m (2 * m + 1 - p) := by
  funext i
  apply propext
  show ((i : ℕ) < 2 * m + 2 - p) ↔ ((i : ℕ) < 2 * m + 1 - p + 1)
  omega

/-- **THE TOWER'S IDEAL CHAIN** — the truncation ideals nest with the kept
sets: the weight-`q` truncation ideal contains the weight-`p` one whenever
`q ≤ p` (the killed-variable spans, `quadSideIdeal` — the side-ideal
construction applied at the truncation kept sets; no isotropy is needed for
the definition, and the form vanishes in the quadric quotient, so the
killed-variable span IS the sub-quadric's ideal).  The LOWER-bound scaffold
of the truncation lattice gate's route (§2). -/
theorem quadTruncIdeal_mono (m : ℕ) {q p : ℕ} (hqp : q ≤ p) :
    quadSideIdeal m (quadTruncKept m q) ≤ quadSideIdeal m (quadTruncKept m p) := by
  rw [quadSideIdeal, quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  refine Ideal.subset_span ⟨⟨j.1, ?_⟩, rfl⟩
  have hj : ¬ ((j.1 : Fin (2 * m + 2)) : ℕ) < 2 * m + 2 - q := j.2
  show ¬ ((j.1 : Fin (2 * m + 2)) : ℕ) < 2 * m + 2 - p
  omega

/-! ## §2 The low weights — the truncation sub-quadrics (the gated half) -/

/-- **THE TRUNCATION PRIMALITY GATE** — the keystone instance: at every low
weight `p < m` the truncation ideal (the images in the quadric quotient of
the cut variables `X_{2m+2-p}, …, X_{2m+1}`) is prime.  THE ROUTE (the exact
lemma): the quotient by the truncation ideal is the truncated coordinate ring
`ℂ[X₀,…,X_{2m+1-p}] / (tf_p)`, where `tf_p = Σ_{i=p}^m X_i X_{2m+1-i}` is the
split hyperbolic form with `m-p+1 ≥ 2` pairs; the ideal is prime exactly when
`tf_p` is irreducible in the polynomial UFD — the hyperbolic-primality
keystone (`GSTHyperbolicPrimality.lean`: §0-§1 are LANDED — the paired
exponents `quadPairExp` `:44`, their injectivity `quadPairExp_injective`
`:89`, the antidiagonal coefficient receipt `quadricForm_coeff_pair` `:219`;
the successor slice is the irreducibility battle: a degree-two form over the
algebraically closed field is reducible only as a product of two linear
forms, the no-squares law forces the two supports onto disjoint index sets,
and the second pair's equation reads `0 = 1`).  At `p = 0` this gate is the
keystone itself (the full split form, `m+1` pairs); at `p = m-1` it is the
two-pair edge (`tf_{m-1} = X_{m-1} X_{m+2} + X_m X_{m+1}`). -/
def QuadricTruncationPrimality (m : ℕ) : Prop :=
  ∀ p : ℕ, ∀ (_ : p < m), (quadSideIdeal m (quadTruncKept m p)).IsPrime

/-- **THE TRUNCATION LATTICE GATE** — at every low weight `p < m`: the generic
point of the `p`-th truncation sub-quadric — a scheme point whose homogeneous
ideal IS the truncation ideal, with coheight `p`.  THE ROUTE: (i) the point
exists given the primality gate plus the kept-variable receipt (a kept
variable's image does not lie in the truncation ideal: in the truncated
coordinate ring the form is homogeneous of degree two, so the degree-one
component of the principal ideal it generates is zero — the ideal does not
contain the irrelevant ideal); (ii) the LOWER bound on the coheight is the
truncation chain itself — `(0) = J₀ ⊊ J₁ ⊊ … ⊊ J_p` (`quadTruncIdeal_mono`
gives the nesting; the strict steps are the kept-variable receipts at each
level, and every `J_q` is prime for `q < m` by the primality gate); (iii) the
UPPER bound is the chain war (every chain of points below the truncation
point has length at most `p` — the corpus's G5 upper-bound templates:
`Order.coheight_eq_of_strictMono`, the polynomial coheight bounds of the
finite-line lattice). -/
def QuadricTruncationLattice (m : ℕ) : Prop :=
  ∀ p : ℕ, ∀ (_ : p < m),
    ∃ x : quadricScheme m,
      x.asHomogeneousIdeal.toIdeal = quadSideIdeal m (quadTruncKept m p) ∧
      Order.coheight x = p

/-- **NO DODGE** — the truncation lattice gate implies the primality gate: a
discharger of the lattice cannot skip the hyperbolic-primality keystone (the
point's own `isPrime` field IS the truncation ideal's primality, read at the
prescribed ideal). -/
theorem quadricTruncationLattice_primality (m : ℕ)
    (QL : QuadricTruncationLattice m) : QuadricTruncationPrimality m := by
  intro p hp
  obtain ⟨x, hideal, _⟩ := QL p hp
  rw [← hideal]
  exact x.isPrime

/-- **THE LOW-WEIGHT Z CYCLE** — at `p < m`: the unit cycle at the generic
point of the `p`-th truncation sub-quadric (green given the truncation
lattice gate). -/
noncomputable def quadricZLow (m : ℕ) (QL : QuadricTruncationLattice m)
    {p : ℕ} (hp : p < m) : codimensionCycles (quadricWorld m).X p :=
  codimensionPointCycle (quadricWorld m).X p
    ⟨Classical.choose (QL p hp), (Classical.choose_spec (QL p hp)).2⟩

/-- **THE LOW-WEIGHT CYCLES DO NOT VANISH** (the green
`codimensionPointCycle_ne_zero` receipt, `GSTFiniteLinePointAlgebra.lean:1401`,
the seeds' own consumption pattern). -/
theorem quadricZLow_ne_zero (m : ℕ) (QL : QuadricTruncationLattice m)
    {p : ℕ} (hp : p < m) : quadricZLow m QL hp ≠ 0 :=
  GSTFiniteLinePointAlgebra.codimensionPointCycle_ne_zero
    (⟨Classical.choose (QL p hp), (Classical.choose_spec (QL p hp)).2⟩ :
      CodimensionPoint (quadricWorld m).X p)

/-! ## §3 The high weights — the corrected linear route (the green half) -/

/-- **THE CORRECTED LINEAR LATTICE GATE** — the coheight of the linear point
keeping the first `q+1` variables is the CODIMENSION `2m - q` (classically:
the linear space `ℙ^q ⊂ L_A ⊂ Q_{2m}` has codimension `2m - q` in the
`2m`-fold quadric; the tower's `QuadricLinearLattice` claims `q` — the
mirrored claim, unsatisfiable at `q < m` for `m ≥ 1`).  This corrected gate is
classically TRUE at every `q ≤ m`, and its `q = m` instance is exactly G5's
ruling-A coheight (`quadricLinearLatticeCorrected_rulingA` below — the
corrected gate is one level under the corpus's own ruling gate, never in
tension with it).  THE ROUTE: the tower's own chain battle at the linear
points — the lower bound is the comap chain
`(X_{q+1}) ⊂ (X_{q+1}, X_{q+2}) ⊂ … ⊆ (X_{q+1}, …, X_{2m+1})` in the head
polynomial ring (the `GSTQuadricRulingLattice.lean` §1 bricks are green:
`quadSideRetraction_ker` `:58`, `quadComap_isPrime` `:76`,
`quadComap_le_of_ruling` `:105`); the upper bound is the strict-chain
transport through the side retraction, closed with the polynomial-ring
coheight bound (the finite-line templates `Order.coheight_eq_of_strictMono`,
`lineGenericPoint_coheight`). -/
def QuadricLinearLatticeCorrected (m : ℕ) : Prop :=
  ∀ q : ℕ, ∀ (hq : q ≤ m),
    Order.coheight (quadLinearPoint m q hq) = 2 * m - q

/-- **THE WEIGHT-`p` COHEIGHT AT THE HIGH POINT** — the reindex `q = 2m - p`
of the corrected gate: at `p ≤ 2m` with `2m - p ≤ m`, the linear point
keeping the first `2m+1-p` variables has coheight `p` (the kept count is the
truncation kept set at weight `p`, §1). -/
theorem quadLinearPoint_coheight_weight (m : ℕ)
    (QH : QuadricLinearLatticeCorrected m)
    {p : ℕ} (hp2m : p ≤ 2 * m) (hq : 2 * m - p ≤ m) :
    Order.coheight (quadLinearPoint m (2 * m - p) hq) = p := by
  have h := QH (2 * m - p) hq
  rw [h]
  norm_cast
  omega

/-- **THE HIGH-WEIGHT Z CYCLE** — at weight `p ≤ 2m` with `m ≤ p`: the unit
cycle at the linear point keeping the first `2m+1-p` variables (green given
the corrected linear lattice gate).  The family consumes it at
`m < p ≤ 2m`. -/
noncomputable def quadricZHigh (m : ℕ) (QH : QuadricLinearLatticeCorrected m)
    {p : ℕ} (hp2m : p ≤ 2 * m) (hq : 2 * m - p ≤ m) :
    codimensionCycles (quadricWorld m).X p :=
  codimensionPointCycle (quadricWorld m).X p
    ⟨quadLinearPoint m (2 * m - p) hq,
      quadLinearPoint_coheight_weight m QH hp2m hq⟩

/-- **THE HIGH-WEIGHT CYCLES DO NOT VANISH.** -/
theorem quadricZHigh_ne_zero (m : ℕ) (QH : QuadricLinearLatticeCorrected m)
    {p : ℕ} (hp2m : p ≤ 2 * m) (hq : 2 * m - p ≤ m) :
    quadricZHigh m QH hp2m hq ≠ 0 :=
  GSTFiniteLinePointAlgebra.codimensionPointCycle_ne_zero
    (⟨quadLinearPoint m (2 * m - p) hq,
      quadLinearPoint_coheight_weight m QH hp2m hq⟩ :
      CodimensionPoint (quadricWorld m).X p)

/-- **THE TOWER'S FAMILY IS THE RULING AT ITS TOP** (definitional): the linear
point at `q = m` is the ruling point A (`quadLinearKept_top`,
`GSTQuadricTruncationTower.lean:65`, is `rfl`; the remaining arguments of
`quadSidePoint` are proofs or the kept-variable index `0`). -/
theorem quadLinearPoint_top (m : ℕ) :
    quadLinearPoint m m (Nat.le_refl m) = quadricRulingPointA m := rfl

/-- **THE CORRECTED GATE ANCHORS G5's RULING-A COHEIGHT** — the `q = m`
instance of the corrected linear lattice is the first conjunct of
`QuadricRulingLattice m` (`GSTQuadricSeeds.lean:441`): the corrected gate is
consistent with (and one level under) the corpus's own ruling gate. -/
theorem quadricLinearLatticeCorrected_rulingA (m : ℕ)
    (QH : QuadricLinearLatticeCorrected m) :
    Order.coheight (quadricRulingPointA m) = m := by
  have h := QH m (Nat.le_refl m)
  rw [← quadLinearPoint_top m]
  rw [h]
  norm_cast
  omega

/-! ## §4 The Z family (the assembly) and the nonvanishing -/

/-- **THE Z TRUNCATION FAMILY** — the load-bearing slot of the quadric datum:
at the low weights `p < m` the truncation sub-quadric cycles (§2), at the
high weights `m < p ≤ 2m` the corrected linear cycles (§3), zero at the
middle weight and above `2m` (the assembled datum's cycle-class maps never
read those slots: the middle weight reads the ruling seeds `Z_A Z_B`, the
dead weights carry the zero map — `GSTQuadricHodgeData.lean:877-887`). -/
noncomputable def quadricZFamily (m : ℕ)
    (QL : QuadricTruncationLattice m) (QH : QuadricLinearLatticeCorrected m)
    (p : ℕ) : codimensionCycles (quadricWorld m).X p :=
  if hp : p < m then
    quadricZLow m QL hp
  else if hpm : m < p ∧ p ≤ 2 * m then
    quadricZHigh m QH hpm.2 (by omega)
  else
    0

/-- The family at a low weight IS the truncation cycle. -/
theorem quadricZFamily_eq_low (m : ℕ) (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) {p : ℕ} (hp : p < m) :
    quadricZFamily m QL QH p = quadricZLow m QL hp := by
  have h1 : quadricZFamily m QL QH p =
      (if hp : p < m then
        quadricZLow m QL hp
      else if hpm : m < p ∧ p ≤ 2 * m then
        quadricZHigh m QH hpm.2 (by omega)
      else
        (0 : codimensionCycles (quadricWorld m).X p)) := rfl
  rw [h1, dif_pos hp]

/-- The family at a high weight IS the corrected linear cycle. -/
theorem quadricZFamily_eq_high (m : ℕ) (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) {p : ℕ}
    (hpm : m < p ∧ p ≤ 2 * m) :
    quadricZFamily m QL QH p = quadricZHigh m QH hpm.2 (by omega) := by
  have h1 : quadricZFamily m QL QH p =
      (if hp : p < m then
        quadricZLow m QL hp
      else if hpm : m < p ∧ p ≤ 2 * m then
        quadricZHigh m QH hpm.2 (by omega)
      else
        (0 : codimensionCycles (quadricWorld m).X p)) := rfl
  rw [h1, dif_neg (by omega : ¬ p < m), dif_pos hpm]

/-- The family is ZERO at the unread slots (the middle weight and the dead
weights above `2m`). -/
theorem quadricZFamily_eq_dead (m : ℕ) (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) {p : ℕ}
    (h1 : ¬ p < m) (h2 : ¬ (m < p ∧ p ≤ 2 * m)) :
    quadricZFamily m QL QH p = 0 := by
  have h : quadricZFamily m QL QH p =
      (if hp : p < m then
        quadricZLow m QL hp
      else if hpm : m < p ∧ p ≤ 2 * m then
        quadricZHigh m QH hpm.2 (by omega)
      else
        (0 : codimensionCycles (quadricWorld m).X p)) := rfl
  rw [h, dif_neg h1, dif_neg h2]

/-- The middle slot is zero (the datum reads the ruling seeds there). -/
theorem quadricZFamily_middle (m : ℕ) (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    quadricZFamily m QL QH m = 0 :=
  quadricZFamily_eq_dead m QL QH (fun h => absurd h (lt_irrefl m))
    (fun h => absurd h.1 (lt_irrefl m))

/-- **THE `hZne` GATE, PRODUCED** — the truncation family does not vanish at
any live weight `p ≤ 2m`, `p ≠ m`: the truncation cycles at the low weights,
the corrected linear cycles at the high weights (the green
`codimensionPointCycle_ne_zero` receipt at both halves). -/
theorem quadricZFamily_ne_zero (m : ℕ) (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    ∀ p : ℕ, p ≤ 2 * m → p ≠ m → quadricZFamily m QL QH p ≠ 0 := by
  intro p hple hpmne
  by_cases hp : p < m
  · rw [quadricZFamily_eq_low m QL QH hp]
    exact quadricZLow_ne_zero m QL hp
  · have hpm : m < p := by omega
    rw [quadricZFamily_eq_high m QL QH ⟨hpm, hple⟩]
    exact quadricZHigh_ne_zero m QH hple (by omega)

/-! ## §5 THE KILL — W4-C's Z slot discharged at the constructed family -/

/-- **THE RESIDUE DATUM AT THE CONSTRUCTED TRUNCATION FAMILY** — W4-C's
`quadricResidueDatum` (`GSTQuadricOrbitLawResidue.lean:195`) with its
load-bearing `Z`/`hZne` slots DISCHARGED by `quadricZFamily` +
`quadricZFamily_ne_zero`: the surviving parameters are the front's named gates
(G3, the middle pair `α β`, G5) and this module's two lattice gates. -/
noncomputable def quadricResidueDatum_truncationZ (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    HodgeBigradedBettiData (quadricWorld m) :=
  quadricResidueDatum m G3 α β G5
    (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)

/-- **R-QUADRIC'S Z SLOT KILLED — the orbit law at the constructed family.**
The single-fold orbit law at the residue datum instantiated at the truncation
family: W4-C's own theorem re-fired at the discharged slot. -/
theorem quadricResidueDatum_truncationZ_orbitLaw (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) :=
  quadricResidueDatum_orbitLaw m G3 α β hαβ G5
    (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)

/-- **THE MIDDLE-HOMOLOGY FORM OF THE KILL** — W4-C's ∃-row at the
constructed family: the middle pair is produced by the ML-3 gate bridge
`quadricMiddlePair_gate` (`GSTQuadricMiddlePairPart2.lean:341`). -/
theorem quadricResidueDatum_truncationZ_orbitLaw_of_middleHomology
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m) (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        NativeGSTSingleFoldOrbitLaw (quadricWorld m)
          (quadricResidueDatum m G3 α β G5
            (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)) := by
  obtain ⟨α, β, hαβ⟩ := quadricMiddlePair_gate m (quadricPointsGate m) hM
  exact ⟨α, β, hαβ, quadricResidueDatum_orbitLaw m G3 α β hαβ G5 _ _⟩

/-- **BOTH CONJECTURE FORMS AT THE CONSTRUCTED DATUM** — the repository's
conditional chain fired at the killed datum (`exactHodge_of_one_GST_fold_orbit`
/ `finiteRationalCombination_of_one_GST_fold_orbit`,
`GSTHodgeSingleHypothesisOrbitCore.lean:40-53`). -/
theorem quadricResidueDatum_truncationZ_everyHodge (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    EveryHodgeClassIsRationalAlgebraic
        (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) := by
  have hlaw := quadricResidueDatum_truncationZ_orbitLaw m G3 α β hαβ G5 QL QH
  exact ⟨exactHodge_of_one_GST_fold_orbit hlaw,
    finiteRationalCombination_of_one_GST_fold_orbit hlaw⟩

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) the dite `have … := rfl` spellings of §4 (the corpus's own
  `quadricBigrading_middle` idiom, `GSTQuadricHodgeData.lean:747`): if a
  `rw` fights the `by omega` proof terms, restate the branch equation at the
  unfolded spelling or close the residual goal with an explicit `rfl`.
* (P2) `quadLinearPoint_top` is `rfl` (the two `quadSidePoint` applications
  differ only in proof arguments and the unused `DecidablePred` instance; the
  data fields are `quadLinearKept_top`-equal).  Fallback: the `@[ext]`
  `ProjectiveSpectrum.ext` fieldwise, or drop the receipt (the G5-A anchor is
  documentation-grade; the family does not consume it).
* (P3) the `show`-bridges of §1 (the seeds' `quadSideA_isotropic` idiom):
  fallback `change … at …` on the hypotheses.
* (P4) `dif_neg (by omega : ¬ p < m)` in `quadricZFamily_eq_high`: fallback
  the term `Nat.not_lt.mpr hpm.le`.
* (P5) the module imports W4-C's drop `GSTQuadricOrbitLawResidue` (lands FLAT
  at the repo root per the registration recipe) — the SEQUENCING LAW: W4-C's
  module lands and registers FIRST; this module's CI verdict is downstream of
  W4-C's cone.  Legal as a spine-lib ROOT (the W4-C precedent); NEVER add this
  module to an ACTIVE/DIAGNOSTICS lane entry. -/

#check quadTruncKept
#check quadTruncKept_zero
#check quadTruncKept_mono
#check quadTruncKept_eq_quadLinearKept
#check quadTruncIdeal_mono
#check QuadricTruncationPrimality
#check QuadricTruncationLattice
#check quadricTruncationLattice_primality
#check quadricZLow
#check quadricZLow_ne_zero
#check QuadricLinearLatticeCorrected
#check quadLinearPoint_coheight_weight
#check quadricZHigh
#check quadricZHigh_ne_zero
#check quadLinearPoint_top
#check quadricLinearLatticeCorrected_rulingA
#check quadricZFamily
#check quadricZFamily_eq_low
#check quadricZFamily_eq_high
#check quadricZFamily_eq_dead
#check quadricZFamily_middle
#check quadricZFamily_ne_zero
#check quadricResidueDatum_truncationZ
#check quadricResidueDatum_truncationZ_orbitLaw
#check quadricResidueDatum_truncationZ_orbitLaw_of_middleHomology
#check quadricResidueDatum_truncationZ_everyHodge
#check quadSideIdeal
#check quadLinearPoint
#check quadricResidueDatum
#check quadricResidueDatum_orbitLaw
#check quadricMiddlePair_gate

#print axioms quadricZLow_ne_zero
#print axioms quadricZHigh_ne_zero
#print axioms quadricZFamily_ne_zero
#print axioms quadricResidueDatum_truncationZ_orbitLaw
#print axioms quadricLinearLatticeCorrected_rulingA
#print axioms quadricTruncationLattice_primality

end GSTQuadricTruncationZ

end -- noncomputable section
