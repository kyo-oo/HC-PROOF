/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib
import GSTWeightZeroVandermondeDischarge
import GSTFinitePointShiftWord

/-!
# G5-7 — THE DISCONNECTED-CARRIER SUPPLY: THE π₀ ≥ 2 LETTERS

Wave-25, group 5, task 7 (SWARM-G5.md:10).  The named increment of
`GSTWeightZeroUniversalDischarge.lean:28-32` — the multi-component
weight-`0` case is there declared NOT CLAIMED and deferred to "the
per-component projector letters (reduced component diagonals carrying
distinct rational word-weights) together with the Vandermonde orbit-span
engine".  This module is that supply, at the corpus's canonical
disconnected carrier:

* **§0 THE HODGE-COMPATIBILITY RECEIPTS (arbitrary `V`, arbitrary datum).**
  At weight `0` the rational Hodge fiber is FORCED `⊤` for EVERY datum
  (`rationalHodgeSubspace_eq_top_of_degree_zero`), so EVERY realized
  closed-correspondence letter — and every realized word — is
  Hodge-compatible, unconditionally (`hodgeCompatible_of_weight_zero`,
  `word_hodge_of_weight_zero`).  The compatibility gate on the disconnected
  supply EVAPORATES; the whole remaining content is the letters and the
  spanning.  This is the audit-certified purity-free route
  (AUDIT-W4I §2.4 target-5; the W6-B certified verdict).

* **§1 THE WORD-FORM VANDERMONDE DISCHARGE (the G4-3 coordination).**
  The committed engine module `GSTWeightZeroVandermondeDischarge` consumes
  ONE letter acting diagonally with distinct eigenvalues.  At a genuine
  disconnected carrier the single-letter shape is too rigid (a closed
  correspondence's point action has `0/1`-subset-indicator columns at the
  reduced point world), and the corpus's own design phrase — "distinct
  rational WORD-WEIGHTS" — lives at the word level: the diagonal-distinct
  operator is the FOLD of a family of per-component projector letters with
  distinct rational weights.  This section generalizes the committed
  engine's certificate/orbit-bridge/transport verbatim from one letter to
  an arbitrary realized word
  (`exists_cyclic_certificate_of_vandermonde_word_weight_zero`), together
  with the ∃-interface `HasVandermondeWeightZeroWordChart` and the family
  slice.  G4-3's components lane consumes this interface.

* **§2 THE PER-COMPONENT PROJECTOR LETTERS.**  At the `N`-point world
  (`π₀ = N`) the `i`-th diagonal point-pair letter
  `pointPairLetter N i i` (the corpus's genuine closed correspondence on
  the reduced component diagonal `(pᵢ, pᵢ)`, CI-green in
  `GSTFinitePointShiftWord`) IS the `i`-th per-component projector: its
  operator fixes the `i`-th component class and kills every other
  (`componentProjectorLetter_op_self`, `componentProjectorLetter_op_ne`),
  and it is Hodge-compatible for free (§0).

* **§3 THE AUGMENTATION SEED.**  The all-component cycle
  `finitePointAugmentationCycle N = ∑ i, [pᵢ]` — the point-world form of
  the fundamental component cycle — whose honest degree-map class reads
  as the constant-`1` function: EVERY basis coordinate of its class is
  `1 ≠ 0`, the exact "augmentation input" the Vandermonde engine demands.

* **§4 THE PROJECTOR VANDERMONDE WORD.**  The weighted word
  `projectorWord N q` — one diagonal letter `(i, i, q i)` per component,
  built by the corpus's own downward recursion discipline — whose folded
  cohomological operator acts on the component classes DIAGONALLY:
  `wordOp (class i) = q i • class i` (`projectorWord_op_componentClass`),
  proven by the corpus's two-elementary-k-induction pattern (the
  shift-module twin: the kill-beyond-level induction and the
  diagonal-within-level induction).  With INJECTIVE `q` (the canonical
  `canonicalWordWeight N i = (i.val : ℚ)`) this is the diagonal-distinct
  letter family of the engine.

* **§5 THE COMPONENT BASIS.**  The point-class basis of the ambient `H⁰`
  of the `N`-point world (`finitePointComponentBasis`), constructed by the
  corpus's anonymous repr-structure discipline (the `corePointClassBasis`
  twin: the honest `H⁰` iso composed with the finite-support bridge, made
  bijective by hand), with the basis-vector receipt (`B i = class i`) and
  the repr receipt (`(B.repr x) j = iso x j`) — the engine's coordinate
  access.  The augmentation seed's coordinates are all `1`
  (`finitePoint_seed_coord`).

* **§6 THE DISCHARGE (the crown).**  The engine fires:
  `HasVandermondeWeightZeroWordChart (finitePointWorld N)
  (finitePointHodgeData N)` holds at EVERY `N ≥ 1`, and the weight-`0`
  chart of the honest datum at the disconnected carrier is
  KRYLOV-CYCLIC through the per-component projector letters and G4-3's
  Vandermonde engine
  (`exists_cyclic_certificate_of_disconnected_projector_vandermonde`) —
  at every `N ≥ 2` in the π₀-headline form
  (`disconnected_weightZero_cyclic_of_two_le`).  THE NON-MONOGENIC FENCE:
  at `N ≥ 2` no scalar multiple of the augmentation seed equals any
  second component's class (`augmentation_seed_not_generator`), so the
  empty-word monogenic route of the universal discharge is dead there
  and the projector letters are NECESSARY — the supply is not decorative.

## The honesty ledger

* No `sorry`, no new `axiom`, no `native_decide`, no kernel bypass.
* The letters are CONSTRUCTED, not gated: `componentProjectorLetter` is a
  projection of the corpus's CI-green `pointPairLetter`; the word is the
  corpus's own `lettersOf` fold; the operator equation
  (`projectorWord_op_componentClass`) is PROVEN by induction against the
  independently-defined basis — never built into the definitions.
* `HodgeCompatible` at weight `0` is the corpus's own forced-`⊤` fiber
  law — no G0-D purity row consumed, no circularity (the W6-B certified
  verdict).
* The one-letter shape of the committed engine interface is left
  untouched; the word-form §1 is an extension whose one-letter
  specialization is the committed shape (no statement is restated as a
  gate — law 5).
* The kernel verdict is CI's (no local Lean toolchain in the sandbox).
  CI REPAIR POINTS (P1–P7) at the module footer.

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

namespace GSTDisconnectedSupply

/-! ## §0 The weight-`0` Hodge-compatibility receipts (arbitrary `V`, arbitrary datum) -/

/-- **EVERY REALIZED LETTER AT WEIGHT `0` IS HODGE-COMPATIBLE.**  The
weight-`2·0` bigrading has the single `(0,0)` slot, forced to span by the
`spans` field, so the rational Hodge fiber is the whole `H⁰` for ANY
datum (`rationalHodgeSubspace_eq_top_of_degree_zero`) — and membership in
a `⊤` submodule is free.  The per-component projector letters below are
Hodge-compatible operators at weight `0` by THIS theorem, whatever the
bigrading field is (the `hodgeCompatible_of_fiber_top` /
`liaisonAt_weight_zero` row of the corpus, at the weight-`0` special). -/
theorem hodgeCompatible_of_weight_zero
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (R : RealizedFiniteClosedCorrespondence V H 0) :
    R.HodgeCompatible := by
  intro alpha
  rw [rationalHodgeSubspace_eq_top_of_degree_zero H]
  exact Submodule.mem_top

/-- **EVERY REALIZED WORD AT WEIGHT `0` PRESERVES THE FIBER.**  The
word-level form: the folded operator of any realized correspondence word
at weight `0` lands in the rational Hodge subspace, because the subspace
is `⊤`.  This discharges the certificate's `word_hodge` field at every
weight-`0` chart for free — the letters need no individual purity input. -/
theorem word_hodge_of_weight_zero
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (W : RealizedCorrespondenceWord V H 0) (alpha : ClassicalHodgeFiber V H 0) :
    (realizedWordPair W).cohomologyOperator alpha.1 ∈
      rationalHodgeSubspace (H.hodgeBigrading 0) := by
  rw [rationalHodgeSubspace_eq_top_of_degree_zero H]
  exact Submodule.mem_top

/-! ## §1 The word-form Vandermonde discharge (the G4-3 engine coordination)

The committed engine `GSTWeightZeroVandermondeDischarge` carries the
one-letter certificate (`oneLetterVandermondeCertificate`), the one-letter
orbit bridge (`oneLetter_hodgeOrbit_eq_krylov`) and the one-letter
transport (`exists_cyclic_certificate_of_vandermonde_weight_zero`).  The
disconnected supply folds a FAMILY of projector letters with distinct
rational word-weights — the exact shape the corpus's deferral note names
— so the engine is generalized verbatim from `R.cohomologyOperator` to
the word operator `(realizedWordPair W).cohomologyOperator`.  Every proof
body is the committed module's body with the one substitution. -/

/-- **THE VANDERMONDE WORD CERTIFICATE.**  Any realized word at weight
`0` whose folded operator preserves the fiber, with any genuine native
seed whose class is Hodge, is a Krylov certificate — the word-form twin
of `oneLetterVandermondeCertificate` (the word is carried as-is; the
preservation hypothesis is the certificate's `word_hodge` field). -/
noncomputable def vandermondeWordCertificate
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (W : RealizedCorrespondenceWord V H 0)
    (hWhodge : ∀ alpha : ClassicalHodgeFiber V H 0,
      (realizedWordPair W).cohomologyOperator alpha.1 ∈
        rationalHodgeSubspace (H.hodgeBigrading 0))
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0)) :
    RealizedCorrespondenceKrylovCertificate V H 0 where
  word := W
  word_hodge := hWhodge
  seedCycle := Z
  seed_hodge := hZ

/-- **THE WORD-FORM ORBIT BRIDGE.**  The Hodge orbit of the word
certificate IS the ambient Krylov power orbit of the seed class under
the word's folded operator — the `oneLetter_hodgeOrbit_eq_krylov` twin at
the word shape (the certificate's `hodgeOperator` acts by the folded word
operator definitionally). -/
theorem vandermondeWordCertificate_hodgeOrbit_eq_krylov
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (W : RealizedCorrespondenceWord V H 0)
    (hWhodge : ∀ alpha : ClassicalHodgeFiber V H 0,
      (realizedWordPair W).cohomologyOperator alpha.1 ∈
        rationalHodgeSubspace (H.hodgeBigrading 0))
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0))
    (k : Nat) :
    ((vandermondeWordCertificate W hWhodge Z hZ).hodgeOrbit k).1 =
      ((realizedWordPair W).cohomologyOperator ^ k) (H.cycleClass 0 Z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show (realizedWordPair W).cohomologyOperator
          ((vandermondeWordCertificate W hWhodge Z hZ).hodgeOrbit k).1
        = ((realizedWordPair W).cohomologyOperator ^ (k + 1)) (H.cycleClass 0 Z)
      rw [ih, pow_succ']
      exact (Module.End.mul_apply _ _ _).symm

/-- **THE WORD-FORM VANDERMONDE DISCHARGE (the G4-3 engine).**  Given a
finite basis of the ambient `H⁰`, ONE realized word whose folded operator
acts diagonally on the basis with pairwise-distinct rational eigenvalues
(the projector-family fold with distinct word-weights), and a genuine
native seed whose basis coordinates are all nonzero (the augmentation
input), the word certificate is Krylov-cyclic.  The proof consumes
`GSTVandermondeKrylov.krylov_span_eq_top_of_basis_diagonal` and transports
the ambient saturation down to the fiber subtype — the committed
one-letter transport with the word operator. -/
theorem exists_cyclic_certificate_of_vandermonde_word_weight_zero
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    {ι : Type} [Fintype ι]
    (B : Module.Basis ι ℚ (RationalSingularCohomology H.analytification 0))
    (W : RealizedCorrespondenceWord V H 0)
    (hWhodge : ∀ alpha : ClassicalHodgeFiber V H 0,
      (realizedWordPair W).cohomologyOperator alpha.1 ∈
        rationalHodgeSubspace (H.hodgeBigrading 0))
    (lam : ι → ℚ)
    (hdist : ∀ i j : ι, lam i = lam j → i = j)
    (hdiag : ∀ i : ι,
      (realizedWordPair W).cohomologyOperator (B i) = lam i • B i)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0))
    (hseed : ∀ i : ι, (B.repr (H.cycleClass 0 Z)) i ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic := by
  refine ⟨vandermondeWordCertificate W hWhodge Z hZ, ?_⟩
  show Submodule.span ℚ
      (Set.range (vandermondeWordCertificate W hWhodge Z hZ).hodgeOrbit) = ⊤
  apply top_unique
  intro x _
  have hspan : Submodule.span ℚ
      (Set.range fun k : ℕ =>
        ((realizedWordPair W).cohomologyOperator ^ k) (H.cycleClass 0 Z)) = ⊤ :=
    GSTVandermondeKrylov.krylov_span_eq_top_of_basis_diagonal B
      (realizedWordPair W).cohomologyOperator lam hdist hdiag (H.cycleClass 0 Z) hseed
  have hx1 : x.1 ∈ Submodule.span ℚ
      (Set.range fun k : ℕ =>
        ((realizedWordPair W).cohomologyOperator ^ k) (H.cycleClass 0 Z)) := by
    rw [hspan]
    exact Submodule.mem_top
  have key : ∀ w : RationalSingularCohomology H.analytification 0,
      w ∈ Submodule.span ℚ
        (Set.range fun k : ℕ =>
          ((realizedWordPair W).cohomologyOperator ^ k) (H.cycleClass 0 Z)) →
      ∃ z : ClassicalHodgeFiber V H 0,
        z.1 = w ∧ z ∈ Submodule.span ℚ
          (Set.range (vandermondeWordCertificate W hWhodge Z hZ).hodgeOrbit) := by
    intro w hw
    refine Submodule.span_induction
      (p := fun y _ => ∃ z : ClassicalHodgeFiber V H 0,
        z.1 = y ∧ z ∈ Submodule.span ℚ
          (Set.range (vandermondeWordCertificate W hWhodge Z hZ).hodgeOrbit))
      ?_ ?_ ?_ ?_ hw
    · intro y hy
      obtain ⟨k, hk⟩ := Set.mem_range.1 hy
      exact ⟨(vandermondeWordCertificate W hWhodge Z hZ).hodgeOrbit k,
        by
          rw [vandermondeWordCertificate_hodgeOrbit_eq_krylov W hWhodge Z hZ k]
          exact hk,
        Submodule.subset_span ⟨k, rfl⟩⟩
    · exact ⟨0, rfl, Submodule.zero_mem _⟩
    · intro u v _ _ hp hq
      obtain ⟨zp, hzp1, hzp2⟩ := hp
      obtain ⟨zq, hzq1, hzq2⟩ := hq
      exact ⟨zp + zq,
        by
          show zp.1 + zq.1 = u + v
          rw [hzp1, hzq1],
        Submodule.add_mem _ hzp2 hzq2⟩
    · intro q y _ hp
      obtain ⟨zp, hzp1, hzp2⟩ := hp
      exact ⟨q • zp,
        by
          show q • zp.1 = q • y
          rw [hzp1],
        Submodule.smul_mem _ q hzp2⟩
  obtain ⟨z, hz1, hzmem⟩ := key x.1 hx1
  have hzx : z = x := Subtype.ext hz1
  subst hzx
  exact hzmem

/-- The full named-input configuration of the word-form Vandermonde
weight-`0` discharge at one chart — the word-form twin of the committed
`HasVandermondeWeightZeroChart`.  This is the interface G4-3's
components lane feeds. -/
def HasVandermondeWeightZeroWordChart
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) : Prop :=
  ∃ ι : Type, ∃ hι : Fintype ι,
    ∃ B : Module.Basis ι ℚ (RationalSingularCohomology H.analytification 0),
    ∃ W : RealizedCorrespondenceWord V H 0,
    ∃ lam : ι → ℚ,
      (∀ i j : ι, lam i = lam j → i = j) ∧
      (∀ alpha : ClassicalHodgeFiber V H 0,
        (realizedWordPair W).cohomologyOperator alpha.1 ∈
          rationalHodgeSubspace (H.hodgeBigrading 0)) ∧
      (∀ i : ι,
        (realizedWordPair W).cohomologyOperator (B i) = lam i • B i) ∧
      ∃ Z : codimensionCycles V.X 0,
        (H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0)) ∧
        (∀ i : ι, (B.repr (H.cycleClass 0 Z)) i ≠ 0)

/-- **THE FAMILY WEIGHT-`0` SLICE (word form).**  If every carrier of the
data family carries the word-form Vandermonde weight-`0` configuration,
then every weight-`0` chart of the family closes — pure ∀-introduction
through the engine (the committed `weight_zero_vandermonde_family_slice`
twin). -/
theorem weight_zero_vandermonde_word_family_slice
    (data : ∀ V : SmoothProjectiveComplexScheme, HodgeBigradedBettiData V)
    (h : ∀ V : SmoothProjectiveComplexScheme,
        HasVandermondeWeightZeroWordChart V (data V)) :
    ∀ V : SmoothProjectiveComplexScheme,
      ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) 0, C.IsKrylovCyclic := by
  intro V
  obtain ⟨ι, hι, B, W, lam, hdist, hWhodge, hdiag, Z, hZ, hseed⟩ := h V
  exact @exists_cyclic_certificate_of_vandermonde_word_weight_zero V (data V) ι hι B W
    hWhodge lam hdist hdiag Z hZ hseed

/-! ## §2 The per-component projector letters at the finite-point world

The `N`-point world is the corpus's canonical disconnected carrier
(`π₀ = N`; the components ARE the points, and the honest datum
`finitePointHodgeData N` separates their classes).  The `i`-th diagonal
point-pair letter — the reduced component diagonal on `(pᵢ, pᵢ)` — is
the per-component projector. -/

/-- The `i`-th component class of the `N`-point world: the class of the
`i`-th unit point cycle under the honest degree map (an abbrev so every
green lemma at the `(finitePointPt N) i` spelling matches syntactically). -/
abbrev finitePointComponentClass (N : ℕ) [NeZero N] (i : Fin N) :
    RationalSingularCohomology (finitePointAnalytification N) 0 :=
  zeroCycleClass N (codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N i))

/-- **THE `i`-th PER-COMPONENT PROJECTOR LETTER.**  The diagonal
point-pair letter at `(pᵢ, pᵢ)` — the corpus's genuine closed
correspondence `Spec ℂ ⟶ X ×_ℂ X` on the reduced component diagonal,
CI-green as `pointPairLetter N i i` — as a realized closed correspondence
of the honest datum at weight `0`. -/
noncomputable def componentProjectorLetter (N : ℕ) [NeZero N] (i : Fin N) :
    RealizedFiniteClosedCorrespondence (finitePointWorld N) (finitePointHodgeData N) 0 :=
  pointPairLetter N i i

/-- **THE PROJECTOR LETTER IS HODGE-COMPATIBLE — FREE AT WEIGHT `0`.**
Through §0: the weight-`0` fiber is `⊤` for every datum, so the
per-component projector enters the Hodge-compatible operator family with
no purity input (the W6-B-certified non-circular route). -/
theorem componentProjectorLetter_hodgeCompatible (N : ℕ) [NeZero N] (i : Fin N) :
    (componentProjectorLetter N i).HodgeCompatible :=
  hodgeCompatible_of_weight_zero _

/-- **THE PROJECTOR FIXES ITS OWN COMPONENT CLASS.**  The letter's
cohomological operator carries the `i`-th component class to itself —
the matrix-unit receipt `matrixUnitOp_ptClass_eq` at the diagonal
(`E_{i,i} · e_i = e_i`). -/
theorem componentProjectorLetter_op_self (N : ℕ) [NeZero N] (i : Fin N) :
    (componentProjectorLetter N i).cohomologyOperator (finitePointComponentClass N i) =
      finitePointComponentClass N i := by
  -- R6-D03 completion (the W6-B/W2-D spelling law): the have rides the
  -- GOAL'S OWN def-head `componentProjectorLetter` (delta-equal to
  -- `pointPairLetter N i i`, but `rw` matches at the syntactic head — the
  -- pointPairLetter-spelled pattern can never fire against this goal).
  have hop : (componentProjectorLetter N i).cohomologyOperator = matrixUnitOp N i i := rfl
  rw [hop]
  exact matrixUnitOp_ptClass_eq N i i i rfl

/-- **THE PROJECTOR KILLS EVERY OTHER COMPONENT CLASS.**  Off its own
component the letter's operator is zero (`E_{i,i} · e_j = 0` for
`i ≠ j`) — the off-diagonal vanishing that makes the family a projector
family. -/
theorem componentProjectorLetter_op_ne (N : ℕ) [NeZero N] (i j : Fin N) (hij : i ≠ j) :
    (componentProjectorLetter N i).cohomologyOperator (finitePointComponentClass N j) = 0 := by
  -- R6-D03 completion (the W6-B/W2-D spelling law): same head-repair as
  -- `componentProjectorLetter_op_self`.
  have hop : (componentProjectorLetter N i).cohomologyOperator = matrixUnitOp N i i := rfl
  rw [hop]
  exact matrixUnitOp_ptClass_eq_zero N i i j hij

/-! ## §3 The augmentation seed

The engine's seed input: a genuine native codimension-`0` cycle whose
basis coordinates are ALL NONZERO.  The canonical choice at a
disconnected carrier is the all-component cycle — the point-world form
of `codimensionZeroFundamentalCycle` — whose honest degree-map class is
the constant-`1` function (the `diagonalCycle_class_read` construction
twin, at the diagonal of the component set). -/

/-- **THE AUGMENTATION CYCLE.**  The sum of ALL unit component cycles of
the `N`-point world — a genuine native codimension-`0` cycle (each
summand is a `codimensionPointCycle` at a genuine coheight-`0` point,
the sum performed inside the cycle submodule — the `diagonalCycle`
construction twin). -/
noncomputable def finitePointAugmentationCycle (N : ℕ) [NeZero N] :
    codimensionCycles (finitePointWorld N).X 0 :=
  ∑ i : Fin N, codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N i)

/-- **THE AUGMENTATION READ.**  The class of the augmentation cycle under
the honest datum's degree map, read through the honest `H⁰` iso, is the
constant-`1` function: every component coordinate of the seed class is
`1`.  Proof: the linear read distributes over the cycle sum
(`map_sum`), each unit point cycle reads as its indicator
(`zeroCycleClass_point`), and exactly one indicator survives at every
coordinate (`Finset.sum_eq_single` — the `diagonalCycle_class_read` +
`diagonalIndicator_apply` twins in one body). -/
theorem finitePointAugmentationCycle_class_read (N : ℕ) [NeZero N] :
    (finitePointCohomologyIso N)
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) =
      fun j => (1 : ℚ) := by
  have hstep1 : (finitePointCohomologyIso N)
      (zeroCycleClass N (∑ i : Fin N, codimensionPointCycle (finitePointWorld N).X 0
        (finitePointPt N i))) =
      fun j => (1 : ℚ) := by
    have hsum : (finitePointCohomologyIso N)
        (zeroCycleClass N (∑ i : Fin N, codimensionPointCycle (finitePointWorld N).X 0
          (finitePointPt N i))) =
        ∑ i : Fin N, (finitePointCohomologyIso N)
          (zeroCycleClass N (codimensionPointCycle (finitePointWorld N).X 0
            (finitePointPt N i))) := by
      rw [map_sum, map_sum]
    rw [hsum, Finset.sum_congr rfl (fun i _ => zeroCycleClass_point N i)]
    funext j
    show ((∑ i : Fin N, Pi.single i (1 : ℚ)) j) = (1 : ℚ)
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_apply, if_pos rfl]
    · intro i _ hij
      rw [Pi.single_apply, if_neg (fun hcon => hij hcon.symm)]
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
  exact hstep1

/-- **THE AUGMENTATION SEED IS HODGE — FREE AT WEIGHT `0`.**  The
certificate's `seed_hodge` field at the honest datum: the weight-`0`
fiber is `⊤` (the `finitePointDiagonalSeed` twin). -/
theorem finitePointAugmentationCycle_seed_hodge (N : ℕ) [NeZero N] :
    (finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N) ∈
      rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0) := by
  rw [rationalHodgeSubspace_eq_top_of_degree_zero (finitePointHodgeData N)]
  exact Submodule.mem_top

/-! ## §4 The projector Vandermonde word (the distinct word-weights)

The corpus's deferral note names the assembly: "reduced component
diagonals carrying DISTINCT RATIONAL WORD-WEIGHTS".  The word data is
built by the corpus's own downward recursion discipline (the
`shiftLettersDownTo` twin — structural recursion on the level `k`, no
list-arithmetic lemma anywhere), and the diagonal action is proven by the
two-elementary-k-induction pattern of the shift module (the
kill-beyond-level induction and the diagonal-within-level induction). -/

/-- **THE CANONICAL DISTINCT WORD-WEIGHTS.**  The natural index read
`(i.val : ℚ)` — injective on `Fin N` (characteristic zero: the cast is
injective and so is `Fin.val`; the `nodeValues_injective` twin of the
world carrier). -/
def canonicalWordWeight (N : ℕ) (i : Fin N) : ℚ := (i.val : ℚ)

/-- The canonical weights are pairwise distinct — the eigenvalue input of
the Vandermonde engine (the `nodeValues_injective` twin at `ℚ`). -/
theorem canonicalWordWeight_injective (N : ℕ) (i j : Fin N)
    (h : canonicalWordWeight N i = canonicalWordWeight N j) : i = j := by
  have h' : (i.val : ℚ) = (j.val : ℚ) := h
  exact Fin.val_injective (Nat.cast_injective h')

/-- **THE PROJECTOR LETTER DATA, DOWNWARD RECURSION.**  The diagonal
letters `(k, k, q k)` for the columns `0 … k`, assembled downward from
the level `k` — the `shiftLettersDownTo` twin with the always-existing
diagonal letter in place of the successor-gated shift letter
(structural recursion on `k`; no `dif` branch). -/
def projectorLettersDownTo (N : ℕ) (q : Fin N → ℚ) :
    (k : ℕ) → k < N → List (Fin N × Fin N × ℚ)
  | 0, h0 => [(⟨0, h0⟩, ⟨0, h0⟩, q ⟨0, h0⟩)]
  | k + 1, hk =>
      (⟨k + 1, hk⟩, ⟨k + 1, hk⟩, q ⟨k + 1, hk⟩) ::
        projectorLettersDownTo N q k (Nat.lt_of_succ_lt hk)

/-- **THE FULL PROJECTOR WORD DATA**: one diagonal letter per component,
assembled downward from the last column (the `shiftWordData` twin). -/
def projectorWordData (N : ℕ) (q : Fin N → ℚ) : List (Fin N × Fin N × ℚ) :=
  match N with
  | 0 => []
  | M + 1 => projectorLettersDownTo (M + 1) q M (Nat.lt_succ_self M)

/-- **THE PROJECTOR VANDERMONDE WORD**: the family of all per-component
projector letters with their word-weights, folded as a genuine realized
correspondence word (the `finitePointShiftWord` twin; `lettersOf` is the
corpus's own letter-fold). -/
noncomputable def projectorWord (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    RealizedCorrespondenceWord (finitePointWorld N) (finitePointHodgeData N) 0 :=
  lettersOf N (projectorWordData N q)

/-- **ABOVE THE LEVEL**: the level-`k` projector word kills every
component class of an index beyond `k` (the
`shiftWord_op_ptClass_not` twin: the head letter's column is `k + 1 ≠ i`
when `k + 1 < i.val`, the tail by induction). -/
theorem projectorLettersDownTo_op_ptClass_not (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    ∀ (k : ℕ) (hk : k < N) (i : Fin N), k < i.val →
      (realizedWordPair (lettersOf N (projectorLettersDownTo N q k hk))).cohomologyOperator
        (finitePointComponentClass N i) = 0 := by
  intro k
  induction k with
  | zero =>
      intro hk i hgt
      have hword : lettersOf N (projectorLettersDownTo N q 0 hk)
          = [(q ⟨0, hk⟩, pointPairLetter N ⟨0, hk⟩ ⟨0, hk⟩)] := rfl
      have hcol : ¬((⟨0, hk⟩ : Fin N) = i) := by
        intro hc
        have hiv : i.val = 0 := by rw [← hc]
        omega
      have hkill : (pointPairLetter N ⟨0, hk⟩ ⟨0, hk⟩).cohomologyOperator
          (finitePointComponentClass N i) = 0 := by
        have hop : (pointPairLetter N ⟨0, hk⟩ ⟨0, hk⟩).cohomologyOperator =
            matrixUnitOp N ⟨0, hk⟩ ⟨0, hk⟩ := rfl
        rw [hop]
        exact matrixUnitOp_ptClass_eq_zero N ⟨0, hk⟩ ⟨0, hk⟩ i hcol
      rw [hword, wordOp_cons_apply, hkill, smul_zero, zero_add]
      rfl
  | succ k ih =>
      intro hk i hgt
      have hword : lettersOf N (projectorLettersDownTo N q (k + 1) hk)
          = ((q ⟨k + 1, hk⟩, pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩) ::
              lettersOf N (projectorLettersDownTo N q k (Nat.lt_of_succ_lt hk))) := rfl
      have hcol : ¬((⟨k + 1, hk⟩ : Fin N) = i) := by
        intro hc
        have hiv : i.val = k + 1 := by rw [← hc]
        omega
      have hkill : (pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).cohomologyOperator
          (finitePointComponentClass N i) = 0 := by
        have hop : (pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).cohomologyOperator =
            matrixUnitOp N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ := rfl
        rw [hop]
        exact matrixUnitOp_ptClass_eq_zero N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ i hcol
      rw [hword, wordOp_cons_apply, hkill, smul_zero, zero_add]
      exact ih (Nat.lt_of_succ_lt hk) i (by omega)

/-- **THE DIAGONAL ACTION WITHIN THE LEVEL.**  The level-`k` projector
word carries the `i`-th component class to `q i • class i` whenever
`i ≤ k`: the head letter acts on its own column (`E_{i,i} · e_i = e_i`)
and the tail by induction; below the head the head kills and the tail
carries (the `shiftWord_op_ptClass` twin). -/
theorem projectorLettersDownTo_op_ptClass (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    ∀ (k : ℕ) (hk : k < N) (i : Fin N) (hik : i.val ≤ k),
      (realizedWordPair (lettersOf N (projectorLettersDownTo N q k hk))).cohomologyOperator
        (finitePointComponentClass N i) = q i • finitePointComponentClass N i := by
  intro k
  induction k with
  | zero =>
      intro hk i hik
      have h0 : i.val = 0 := by omega
      have hword : lettersOf N (projectorLettersDownTo N q 0 hk)
          = [(q ⟨0, hk⟩, pointPairLetter N ⟨0, hk⟩ ⟨0, hk⟩)] := rfl
      have hci : (⟨0, hk⟩ : Fin N) = i := Fin.ext (by rw [h0])
      have hhead : (pointPairLetter N ⟨0, hk⟩ ⟨0, hk⟩).cohomologyOperator
          (finitePointComponentClass N i) = finitePointComponentClass N i := by
        have hop : (pointPairLetter N ⟨0, hk⟩ ⟨0, hk⟩).cohomologyOperator =
            matrixUnitOp N ⟨0, hk⟩ ⟨0, hk⟩ := rfl
        -- rc2 repair (:579): the lemma's `h : c = i` puts its RHS at the
        -- column literal, the goal at `i`; align the goal to the literal
        -- (the `componentProjectorLetter_op_self` twin's `rfl`-call at the
        -- literal spelling), never the reverse.
        rw [hop, ← hci]
        exact matrixUnitOp_ptClass_eq N ⟨0, hk⟩ ⟨0, hk⟩ ⟨0, hk⟩ rfl
      have hnil : (realizedWordPair
          ([] : RealizedCorrespondenceWord (finitePointWorld N)
            (finitePointHodgeData N) 0)).cohomologyOperator
          (finitePointComponentClass N i) = 0 := rfl
      rw [hword, wordOp_cons_apply, hhead, hnil, add_zero, hci]
      -- rc2 repair (:568): the folded/unfolded `finitePointAnalytification`
      -- module flavors behind the two `•`s are defeq only at default
      -- transparency (rw's auto-rfl runs reducible) — the
      -- `projectorLettersDownTo_op_ptClass_not` twin's explicit `rfl`.
      rfl
  | succ k ih =>
      intro hk i hik
      have hword : lettersOf N (projectorLettersDownTo N q (k + 1) hk)
          = ((q ⟨k + 1, hk⟩, pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩) ::
              lettersOf N (projectorLettersDownTo N q k (Nat.lt_of_succ_lt hk))) := rfl
      by_cases hik1 : i.val ≤ k
      · have hcol : ¬((⟨k + 1, hk⟩ : Fin N) = i) := by
          intro hc
          have hiv : i.val = k + 1 := by rw [← hc]
          omega
        have hkill : (pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).cohomologyOperator
            (finitePointComponentClass N i) = 0 := by
          have hop : (pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).cohomologyOperator =
              matrixUnitOp N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ := rfl
          rw [hop]
          exact matrixUnitOp_ptClass_eq_zero N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ i hcol
        rw [hword, wordOp_cons_apply, hkill, smul_zero, zero_add]
        exact ih (Nat.lt_of_succ_lt hk) i hik1
      · have hik' : i.val = k + 1 := by omega
        have hci : (⟨k + 1, hk⟩ : Fin N) = i := Fin.ext (by rw [hik'])
        have hhead : (pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).cohomologyOperator
            (finitePointComponentClass N i) = finitePointComponentClass N i := by
          have hop : (pointPairLetter N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).cohomologyOperator =
              matrixUnitOp N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ := rfl
          -- rc2 repair (:610): same literal-alignment as the zero case.
          rw [hop, ← hci]
          exact matrixUnitOp_ptClass_eq N ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ rfl
        have htail : (realizedWordPair
            (lettersOf N (projectorLettersDownTo N q k (Nat.lt_of_succ_lt hk)))).cohomologyOperator
            (finitePointComponentClass N i) = 0 :=
          projectorLettersDownTo_op_ptClass_not N q k (Nat.lt_of_succ_lt hk) i (by omega)
        rw [hword, wordOp_cons_apply, hhead, htail, add_zero, hci]
        -- rc2 repair (:603): the twin's explicit trailing `rfl`.
        rfl

/-- **THE PROJECTOR WORD OPERATOR IS DIAGONAL.**  The folded operator of
the full projector word carries every component class to its own
weighted multiple — the `hdiag` input of the Vandermonde engine, at the
honest component classes (the `shiftWord_op_single` twin's
`obtain ⟨M, rfl⟩` descent to the full word). -/
theorem projectorWord_op_componentClass (N : ℕ) [NeZero N] (q : Fin N → ℚ) (i : Fin N) :
    (realizedWordPair (projectorWord N q)).cohomologyOperator
      (finitePointComponentClass N i) = q i • finitePointComponentClass N i := by
  -- rc2 repair (:625): omega cannot read the bare `NeZero N` instance
  -- (the green twin `shiftWord_op_single` rides `hi : i.val + 1 < N`); hand
  -- omega the positivity fact explicitly (the GSTQuadricCarrierGrowth:373
  -- corpus idiom).
  have hNpos : 0 < N := Nat.pos_of_neZero N
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hword : projectorWord (M + 1) q
      = lettersOf (M + 1) (projectorLettersDownTo (M + 1) q M (Nat.lt_succ_self M)) := rfl
  rw [hword]
  exact projectorLettersDownTo_op_ptClass (M + 1) q M (Nat.lt_succ_self M) i
    (Nat.lt_succ_iff.mp i.isLt)

/-! ## §5 The component basis (the engine's coordinate access)

The engine consumes a genuine `Module.Basis` of the AMBIENT `H⁰`.  The
corpus's anonymous repr-structure discipline builds it from the honest
`H⁰` iso and the finite-support bridge (the `coreBasisRepr` /
`corePointClassBasis` twins, made by hand — no `Basis.map` liberty
spent). -/

/-- The application bridge of the finite-support structure map (the
`equivFun_symm_apply` twin of the capacity-assembly lane, private to this
module). -/
private theorem equivFun_symm_apply (N : ℕ) (g : Fin N → ℚ) (i : Fin N) :
    (Finsupp.equivFunOnFinite.symm g) i = g i := by
  first
  | rfl
  | simp [Finsupp.equivFunOnFinite]

/-- The coordinate linear map: the honest `H⁰` iso composed with the
finite-support bridge (the `coreBasisRepr` twin at the ambient module —
the fiber read is replaced by the iso itself). -/
noncomputable def finitePointComponentBasisRepr (N : ℕ) [NeZero N] :
    RationalSingularCohomology (finitePointAnalytification N) 0 →ₗ[ℚ]
      (Fin N →₀ ℚ) where
  toFun x := Finsupp.equivFunOnFinite.symm ((finitePointCohomologyIso N) x)
  map_add' := by
    intro x y
    ext i
    have hlin : (finitePointCohomologyIso N) (x + y) =
        (finitePointCohomologyIso N) x + (finitePointCohomologyIso N) y :=
      (finitePointCohomologyIso N).map_add x y
    rw [hlin, equivFun_symm_apply, Pi.add_apply, Finsupp.add_apply,
      equivFun_symm_apply, equivFun_symm_apply]
  map_smul' := by
    intro q x
    ext i
    have hlin : (finitePointCohomologyIso N) (q • x) =
        q • (finitePointCohomologyIso N) x :=
      (finitePointCohomologyIso N).map_smul q x
    rw [hlin, equivFun_symm_apply, Pi.smul_apply, Finsupp.smul_apply,
      equivFun_symm_apply, RingHom.id_apply]

/-- The coordinate map is injective — the iso read is (the
`coreBasisRepr_injective` twin). -/
theorem finitePointComponentBasisRepr_injective (N : ℕ) [NeZero N] :
    Function.Injective (finitePointComponentBasisRepr N) := by
  intro x y hxy
  have h : ∀ i : Fin N,
      (finitePointComponentBasisRepr N x) i
        = (finitePointComponentBasisRepr N y) i := by
    intro i
    rw [hxy]
  have hfe : (finitePointCohomologyIso N) x = (finitePointCohomologyIso N) y := funext h
  calc x = (finitePointCohomologyIso N).symm ((finitePointCohomologyIso N) x) :=
        ((finitePointCohomologyIso N).symm_apply_apply x).symm
    _ = (finitePointCohomologyIso N).symm ((finitePointCohomologyIso N) y) := by rw [hfe]
    _ = y := (finitePointCohomologyIso N).symm_apply_apply y

/-- The coordinate map is surjective — every finite coordinate packet
has a cohomology preimage through the iso (the
`coreBasisRepr_surjective` twin). -/
theorem finitePointComponentBasisRepr_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (finitePointComponentBasisRepr N) := by
  intro f
  refine ⟨(finitePointCohomologyIso N).symm (fun j => f j), ?_⟩
  have hval : (finitePointCohomologyIso N)
      ((finitePointCohomologyIso N).symm (fun j => f j)) = fun j => f j :=
    (finitePointCohomologyIso N).apply_symm_apply (fun j => f j)
  ext j
  show (Finsupp.equivFunOnFinite.symm
      ((finitePointCohomologyIso N)
        ((finitePointCohomologyIso N).symm (fun j => f j)))) j = f j
  rw [hval, equivFun_symm_apply]

/-- **THE COMPONENT BASIS OF THE AMBIENT `H⁰`.**  The point-class basis
of the honest degree-zero cohomology of the `N`-point world — the
anonymous repr-structure constructor (the wave-13/16 discipline: this
vintage's `Module.Basis` takes the single `M ≃ₗ[ℚ] (ι →₀ ℚ)` field, so
the bijective coordinate map IS the basis). -/
noncomputable def finitePointComponentBasis (N : ℕ) [NeZero N] :
    Module.Basis (Fin N) ℚ
      (RationalSingularCohomology (finitePointAnalytification N) 0) :=
  ⟨LinearEquiv.ofBijective (finitePointComponentBasisRepr N)
    ⟨finitePointComponentBasisRepr_injective N,
      finitePointComponentBasisRepr_surjective N⟩⟩

/-- **THE `i`-TH BASIS VECTOR IS THE `i`-TH COMPONENT CLASS.**  The
basis-vector receipt (the `corePointClassBasis_apply` twin: the class
reads as the `i`-th Kronecker Finsupp under the iso, the repr-symm
bridge identifies the basis vector). -/
theorem finitePointComponentBasis_apply (N : ℕ) [NeZero N] (i : Fin N) :
    finitePointComponentBasis N i = finitePointComponentClass N i := by
  have h1 : (finitePointComponentBasis N).repr (finitePointComponentClass N i)
      = Finsupp.single i (1 : ℚ) := by
    have hE : (finitePointCohomologyIso N) (finitePointComponentClass N i)
        = Pi.single i (1 : ℚ) := zeroCycleClass_point N i
    show Finsupp.equivFunOnFinite.symm
        ((finitePointCohomologyIso N) (finitePointComponentClass N i)) = _
    rw [hE]
    ext k
    rw [equivFun_symm_apply, Pi.single_apply, Finsupp.single_apply]
    by_cases hk : k = i
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hbs : (finitePointComponentBasis N).repr.symm (Finsupp.single i (1 : ℚ))
      = finitePointComponentBasis N i := by
    first
    | rfl
    | exact Module.Basis.repr_symm_apply (finitePointComponentBasis N) i
  have hps : (finitePointComponentBasis N).repr.symm (Finsupp.single i (1 : ℚ))
      = finitePointComponentClass N i := by
    rw [← h1]
    exact (finitePointComponentBasis N).repr.symm_apply_apply
      (finitePointComponentClass N i)
  exact hbs.symm.trans hps

/-- **THE REPR READ.**  The basis representation of any class reads, at
every coordinate, as the honest iso's value — the engine's coordinate
access (`(B.repr x) j = iso x j`), definitional through the bridge. -/
theorem finitePointComponentBasis_repr_apply (N : ℕ) [NeZero N]
    (x : RationalSingularCohomology (finitePointAnalytification N) 0) (j : Fin N) :
    ((finitePointComponentBasis N).repr x) j = (finitePointCohomologyIso N) x j := by
  show (Finsupp.equivFunOnFinite.symm ((finitePointCohomologyIso N) x)) j = _
  rw [equivFun_symm_apply]

/-- **THE AUGMENTATION SEED'S COORDINATES ARE ALL `1`.**  Every basis
coordinate of the augmentation seed's class is `1` — the all-nonzero
augmentation input of the Vandermonde engine, at the honest component
basis (the iso read of §3 through the repr receipt of §5). -/
theorem finitePoint_seed_coord (N : ℕ) [NeZero N] (j : Fin N) :
    ((finitePointComponentBasis N).repr
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))) j
      = (1 : ℚ) := by
  have hrepr : ((finitePointComponentBasis N).repr
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))) j
      = (finitePointCohomologyIso N)
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) j :=
    finitePointComponentBasis_repr_apply N _ j
  rw [hrepr]
  exact congrFun (finitePointAugmentationCycle_class_read N) j

/-- The coordinate form of the seed receipt: every coordinate is
NONZERO. -/
theorem finitePoint_seed_coord_ne (N : ℕ) [NeZero N] (j : Fin N) :
    ((finitePointComponentBasis N).repr
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))) j
      ≠ 0 := by
  rw [finitePoint_seed_coord N j]
  exact one_ne_zero

/-! ## §6 The discharge (the crown)

The engine fires at the honest datum of the disconnected carrier: the
word-form configuration of §1 exists (the projector letters of §2, the
word of §4, the seed of §3, the basis of §5), and the weight-`0` chart
is Krylov-cyclic through G4-3's Vandermonde engine.  The non-monogenic
fence shows the letters are NECESSARY at `π₀ ≥ 2`. -/

/-- **TWO DISTINCT COMPONENTS AT `N ≥ 2`.**  The receipt that the carrier
is genuinely disconnected: the `0`-th and `1`-st components are distinct
points (the val injectivity of the world carrier). -/
theorem finitePoint_two_components (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    (⟨0, Nat.pos_of_neZero N⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
  intro h
  -- rc2 repair (:795): `Fin.val_injective` consumes a ℕ-equality
  -- (the green :484 direction); the Fin-to-ℕ read is `congrArg Fin.val`
  -- (the GSTProjectiveLineSphereBridge:152 corpus idiom).
  have hval : (0 : ℕ) = 1 := congrArg Fin.val h
  omega

/-- **THE NON-MONOGENIC FENCE AT `π₀ ≥ 2`.**  NO scalar multiple of the
augmentation seed's class equals the class of any second component: the
seed reads as the constant-`q` function, the component class as its own
indicator, and the indicator reads `1` at its own index and `0` at the
first component's — forcing `1 = 0`.  At a disconnected carrier the
weight-`0` chart is NOT monogenic in the augmentation seed: the
empty-word route of `GSTWeightZeroUniversalDischarge` is dead there, and
the per-component projector letters are NECESSARY — the supply is not
decorative (the "no single seed spans `ℚ^{π₀}`" receipt of the W4-D
seam, at the honest point world). -/
theorem augmentation_seed_not_generator (N : ℕ) [NeZero N]
    (q : ℚ) (j : Fin N)
    (hj : (⟨0, Nat.pos_of_neZero N⟩ : Fin N) ≠ j) :
    (finitePointHodgeData N).cycleClass 0
        (codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N j))
      ≠ q • (finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N) := by
  intro hcon
  have hsmul : (finitePointCohomologyIso N)
      (q • (finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))
      = q • (finitePointCohomologyIso N)
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) :=
    cohomologyIso_smul N q _
  have hc : (finitePointCohomologyIso N)
      ((finitePointHodgeData N).cycleClass 0
        (codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N j)))
      = q • (finitePointCohomologyIso N)
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) :=
    (congrArg (finitePointCohomologyIso N) hcon).trans hsmul
  have hpt : (finitePointCohomologyIso N)
      ((finitePointHodgeData N).cycleClass 0
        (codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N j)))
      = Pi.single j (1 : ℚ) := zeroCycleClass_point N j
  have hread : (finitePointCohomologyIso N)
      ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N))
      = fun _ => (1 : ℚ) := finitePointAugmentationCycle_class_read N
  have hchain : (Pi.single j (1 : ℚ)) = q • (fun _ => (1 : ℚ)) :=
    (hpt.symm.trans hc).trans (congrArg (fun f => q • f) hread)
  -- rc3 repair (W31-R5): the rc2 type ascription itself elaborated a fresh
  -- `q • (fun _ => 1)` function-smul whose domain was left a metavariable,
  -- so the ascription check failed even though the body had exactly the
  -- intended shape; drop the ascription — the `congrFun` body is the exact
  -- term CI already elaborated (the error's own "has type" line), and `hz0`
  -- inherits hchain's already-elaborated application-of-smul flavor, the
  -- one the following simp/rw lines consume greenly (the `hz1` twin below).
  have hz0 := congrFun hchain ((⟨0, Nat.pos_of_neZero N⟩ : Fin N))
  have hz1 : (Pi.single j (1 : ℚ)) j
      = q • ((fun _ => (1 : ℚ)) j) := congrFun hchain j
  simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hz0 hz1
  rw [if_neg (fun h => hj h)] at hz0
  rw [if_pos rfl] at hz1
  exact zero_ne_one (hz1.trans hz0.symm).symm

/-- The fence at the canonical second component (the `π₀ ≥ 2` form). -/
theorem augmentation_seed_not_generator_of_two_le (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (q : ℚ) :
    (finitePointHodgeData N).cycleClass 0
        (codimensionPointCycle (finitePointWorld N).X 0 (finitePointPt N ⟨1, by omega⟩))
      ≠ q • (finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N) :=
  augmentation_seed_not_generator N q ⟨1, by omega⟩ (finitePoint_two_components N hN)

/-- **THE WORD-FORM VANDERMONDE CONFIGURATION EXISTS AT THE DISCONNECTED
CARRIER.**  The `HasVandermondeWeightZeroWordChart` interface of §1 holds
at the `N`-point world and its honest datum, at EVERY `N ≥ 1`: the
component basis (§5), the projector word with the canonical distinct
weights (§4), the free word-Hodge receipt (§0), the diagonal action
(§4), and the augmentation seed with all-nonzero coordinates (§3, §5). -/
theorem hasVandermondeWeightZeroWordChart_finitePoint (N : ℕ) [NeZero N] :
    HasVandermondeWeightZeroWordChart (finitePointWorld N) (finitePointHodgeData N) :=
  ⟨Fin N, inferInstance, finitePointComponentBasis N,
    projectorWord N (canonicalWordWeight N), canonicalWordWeight N,
    canonicalWordWeight_injective N,
    word_hodge_of_weight_zero (projectorWord N (canonicalWordWeight N)),
    fun i => by
      -- rc2 repair (:866): the anonymous-constructor elaboration leaves
      -- the goal at the unfolded `(finitePointHodgeData N).analytification`
      -- module flavor; re-fold it at the lemma spelling with an explicit
      -- `show` (the file's own P2 law: a `show` before the rw, never a rw
      -- across the seam) so the basis-vector pattern matches.
      show (realizedWordPair (projectorWord N (canonicalWordWeight N))).cohomologyOperator
          ((finitePointComponentBasis N) i)
        = canonicalWordWeight N i • (finitePointComponentBasis N) i
      rw [finitePointComponentBasis_apply N i]
      exact projectorWord_op_componentClass N (canonicalWordWeight N) i,
    finitePointAugmentationCycle N,
    finitePointAugmentationCycle_seed_hodge N,
    fun j => finitePoint_seed_coord_ne N j⟩

/-- **THE DISCONNECTED-CARRIER WEIGHT-`0` SUPPLY CROWN.**  At every
`N ≥ 1`, the weight-`0` chart of the honest datum at the `N`-point
disconnected carrier is KRYLOV-CYCLIC through the per-component
projector letters and G4-3's Vandermonde engine: the diagonal letters
`(i, i)` with the canonical distinct word-weights fold to a
diagonal-distinct word operator, the augmentation seed carries
all-nonzero coordinates on the component basis, and the engine's
Krylov orbit spans the whole `H⁰`.  This is the committed
multi-component weight-`0` case of `GSTWeightZeroUniversalDischarge`'s
deferral note, discharged at the canonical disconnected carrier — the
per-component projector letters AS Hodge-compatible operators at weight
`0` (the compatibility free by §0), coordinated with the Vandermonde
engine exactly as the note demands. -/
theorem exists_cyclic_certificate_of_disconnected_projector_vandermonde
    (N : ℕ) [NeZero N] :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finitePointWorld N)
        (finitePointHodgeData N) 0, C.IsKrylovCyclic := by
  obtain ⟨ι, hι, B, W, lam, hdist, hWhodge, hdiag, Z, hZ, hseed⟩ :=
    hasVandermondeWeightZeroWordChart_finitePoint N
  exact @exists_cyclic_certificate_of_vandermonde_word_weight_zero
    (finitePointWorld N) (finitePointHodgeData N) ι hι B W hWhodge lam hdist hdiag Z hZ hseed

/-- **THE π₀ ≥ 2 HEADLINE.**  At every genuinely disconnected carrier
(`2 ≤ N` components), the honest weight-`0` chart closes through the
per-component projector Vandermonde word — the corpus's named
multi-component case, with the non-monogenic fence of §6 proving the
letters are necessary there (the empty-word route is dead at `π₀ ≥ 2`). -/
theorem disconnected_weightZero_cyclic_of_two_le (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finitePointWorld N)
        (finitePointHodgeData N) 0, C.IsKrylovCyclic :=
  exists_cyclic_certificate_of_disconnected_projector_vandermonde N

/-! ## Receipts -/

#check hodgeCompatible_of_weight_zero
#check word_hodge_of_weight_zero
#check vandermondeWordCertificate
#check vandermondeWordCertificate_hodgeOrbit_eq_krylov
#check exists_cyclic_certificate_of_vandermonde_word_weight_zero
#check HasVandermondeWeightZeroWordChart
#check weight_zero_vandermonde_word_family_slice
#check finitePointComponentClass
#check componentProjectorLetter
#check componentProjectorLetter_hodgeCompatible
#check componentProjectorLetter_op_self
#check componentProjectorLetter_op_ne
#check finitePointAugmentationCycle
#check finitePointAugmentationCycle_class_read
#check finitePointAugmentationCycle_seed_hodge
#check canonicalWordWeight
#check canonicalWordWeight_injective
#check projectorLettersDownTo
#check projectorWordData
#check projectorWord
#check projectorLettersDownTo_op_ptClass_not
#check projectorLettersDownTo_op_ptClass
#check projectorWord_op_componentClass
#check finitePointComponentBasisRepr
#check finitePointComponentBasisRepr_injective
#check finitePointComponentBasisRepr_surjective
#check finitePointComponentBasis
#check finitePointComponentBasis_apply
#check finitePointComponentBasis_repr_apply
#check finitePoint_seed_coord
#check finitePoint_seed_coord_ne
#check finitePoint_two_components
#check augmentation_seed_not_generator
#check augmentation_seed_not_generator_of_two_le
#check hasVandermondeWeightZeroWordChart_finitePoint
#check exists_cyclic_certificate_of_disconnected_projector_vandermonde
#check disconnected_weightZero_cyclic_of_two_le

#print axioms hodgeCompatible_of_weight_zero
#print axioms word_hodge_of_weight_zero
#print axioms vandermondeWordCertificate_hodgeOrbit_eq_krylov
#print axioms exists_cyclic_certificate_of_vandermonde_word_weight_zero
#print axioms weight_zero_vandermonde_word_family_slice
#print axioms componentProjectorLetter_hodgeCompatible
#print axioms componentProjectorLetter_op_self
#print axioms componentProjectorLetter_op_ne
#print axioms finitePointAugmentationCycle_class_read
#print axioms finitePointAugmentationCycle_seed_hodge
#print axioms canonicalWordWeight_injective
#print axioms projectorLettersDownTo_op_ptClass_not
#print axioms projectorLettersDownTo_op_ptClass
#print axioms projectorWord_op_componentClass
#print axioms finitePointComponentBasisRepr_injective
#print axioms finitePointComponentBasisRepr_surjective
#print axioms finitePointComponentBasis_apply
#print axioms finitePointComponentBasis_repr_apply
#print axioms finitePoint_seed_coord
#print axioms finitePoint_seed_coord_ne
#print axioms finitePoint_two_components
#print axioms augmentation_seed_not_generator
#print axioms augmentation_seed_not_generator_of_two_le
#print axioms hasVandermondeWeightZeroWordChart_finitePoint
#print axioms exists_cyclic_certificate_of_disconnected_projector_vandermonde
#print axioms disconnected_weightZero_cyclic_of_two_le

end GSTDisconnectedSupply

end -- noncomputable section

/-!
## CI REPAIR POINTS (designated, apply only on a red)

* **P1 — the anonymous Basis constructor + repr defeqs.**
  `finitePointComponentBasis` is the `⟨LinearEquiv.ofBijective …⟩`
  literal; the `show`-unfoldings inside `finitePointComponentBasis_apply`
  and `finitePointComponentBasis_repr_apply` rely on
  `LinearEquiv.ofBijective`'s `toFun` and the `Module.Basis` repr field
  being defeq at default transparency (the `corePointClassBasis` /
  `lineOneBasis` precedents).  Fallback: add
  `have hrepr : (finitePointComponentBasis N).repr =
    ↑(finitePointComponentBasisRepr N) := rfl` ground-haves and rewrite
  through them (the GSTFiniteLineChartBasis:497-500 idiom).
* **P2 — the clan-crossing `exact` bridges.**  `zeroCycleClass_point N i`
  is consumed at the datum-class spelling (`hE`, `hpt`), and §3's final
  `exact hstep1` crosses the `cycleClass 0 ≡ zeroCycleClass` +
  augmentation-cycle delta in one step (the `diagonalCycle_class_read`
  REP-05 twin).  Fallback: restate each have at the goal's own spelling
  with an explicit `show` before the exact (never a `rw` across the
  seam).
* **P3 — the nil-word `rfl` chains.**  `hnil` and the two trailing
  `rfl`s close the empty-word operator application
  (`realizedWordPair [] → zero pair → zero operator → zero application`)
  at default transparency — the W2-D receipt of the shift module.  If a
  `rfl` stalls: `exact LinearMap.zero_apply _`, or the
  `show (0 : RationalSingularCohomology (finitePointAnalytification N) 0) = 0`
  spelling first.
* **P4 — the weight-injectivity names.**
  `canonicalWordWeight_injective` consumes `Fin.val_injective` +
  `Nat.cast_injective` (both kernel-green at
  `GSTFinitePointWorldCarrier.lean:115-116`, the `nodeValues_injective`
  twin).  Fallback: `Nat.cast_inj.mp` / `Fin.ext (by exact_mod_cast …)`.
* **P5 — `Finset.sum_eq_single`'s three-goal shape.**  The §3 read and
  nothing else consumes it (main value / kill / absent — the
  `diagonalIndicator_apply` bullet order).  Fallback: the
  `simp [Finset.sum_ite_eq]` close of the diagonal twin
  (GSTDiagonalSeedUnit.lean:297).
* **P6 — the private `equivFun_symm_apply` bridge.**  Its
  `first | rfl | simp [Finsupp.equivFunOnFinite]` mirrors the green
  capacity-assembly private.  Fallback: name the Mathlib apply/symm
  lemmas of `Finsupp.equivFunOnFinite` explicitly (check the pin's
  `Finsupp_Multiset.lean` usages).
* **P7 — the `Module.End` pow orientation.**  The orbit bridge consumes
  `pow_succ'` + `Module.End.mul_apply … .symm` (the committed module's
  exact pair — `Module.End`'s `mul f g = g.comp f` convention).  No
  change expected; if the pin flips the convention, swap `pow_succ'`
  for `pow_succ` (never both).

Expected axiom audit: `[propext, Classical.choice, Quot.sound]` only —
the `#print axioms` receipts above are the CI verdict's mirror.
-/
