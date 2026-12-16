import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricClassScaffold
import GSTQuadricRulingInvolution
import GSTQuadricRulingAction
import GSTQuadricRulingPointSwap
import GSTPositiveDimensionalLiveCoreKit
import GSTQuadricHodgeData
import GSTQuadricRulingWord
import GSTClassicalHodgeProjectivePointTransport
import GSTClassicalHodgeFiniteClosedCorrespondence
import GSTClassicalHodgeFiniteClosedCorrespondenceOperator
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# FRONT-W — ROUTE C: THE σ-COMPATIBLE MIDDLE-CLASS REDESIGN (MERGED, CI-REGISTERED)

THE TARGET: the three ruling-word plug-in gates of
`quadric_world_hodge_closure_of_gates`
(`GSTQuadricFinalAssembly.lean:198-248`, the strike-137 capstone):

* `(W : RealizedCorrespondenceWord (quadricWorld m) (quadricHodgeData m …) m)`;
* `(W_hodge)`: the word's cohomology operator carries every middle Hodge
  fiber element into the rational Hodge subspace;
* `(hconj)`: the word's operator conjugates through `quadricMiddleAtlas`
  to `rulingSwapLetter` (the operator SWAPS the two ruling classes).

THE ROUTE C DESIGN (MAP-W's verdict, strike 131/132 record
`research/records/2026-12-03-strike131-132-the-corpus-map-and-wave2.md:22-28`):
the corpus has NO generic `GeometricCycleClassSpine` (only the zero spine +
two never-instantiated transports), and the current middle cycle class
`quadricMiddleCycleClass` (`GSTQuadricHodgeData.lean:545-572`) rides TWO
Classical.choice functionals with no σ-compatibility — so the letter's
`realizes_on_points` square (the pointwise class equation
`class (σ_* Z_x) = T (class Z_x)`) is a coincidence demand on chosen data:
THE BLOCKER.  Route C redesigns the middle cycle class through ONE
functional and the σ-pushforward:

  classC Z := φ Z • α + φ (σ_* Z) • β      (φ := the FIRST pair functional,
                                            σ_* := the involution's native
                                            pushforward at the middle weight)

so that the second coordinate is the σ-conjugate of the first.  Then, at
every point atom, the class square

  classC (σ_* Z_x) = T (classC Z_x)

reduces to `φ (σ_* Z_x) • α + φ (σ_* σ_* Z_x) • β =
T (φ Z_x • α + φ (σ_* Z_x) • β)`, and the two GREEN involution links
close it as an IDENTITY: the residue-weight-one law
(`quadricRulingInvolution_pointResidueWeight`,
`GSTQuadricRulingAction.lean:184-208`) makes `σ_* (point cycle at y)` the
point cycle at `σ y`, and the point-level square law
(`quadricRulingInvolution_apply_apply`, `GSTQuadricRulingAction.lean:95-99`)
gives `σ_* σ_* Z_x = Z_x`; the RHS is the swap operator's formula
(`quadricSwapOperator_swap`, `GSTQuadricRulingAction.lean:333-341`):
`T (a • α + b • β) = b • α + a • β`.  Both sides land on
`φ (σ_* Z_x) • α + φ Z_x • β` — THE BLOCKER BECOMES AN IDENTITY.

THE ONE NAMED GATE OF THE REDESIGN: the SEED-SWAP — the σ-compatibility of
the two ruling seeds at the cycle level
(`QuadricRulingSeedSwap`: `σ_* Z_A = Z_B ∧ σ_* Z_B = Z_A`), consumed by the
REDESIGNED seed equations (`classC Z_A = α`, `classC Z_B = β` — the closure's
`hclassA` input, `GSTQuadricHodgeData.lean:1008-1011`).  Everything on the
WORD side (the letter, `W_hodge`, `hconj`) is UNCONDITIONAL at the C-data —
the word-side proofs never touch the gate.

THE SEED-SWAP REDUCTION (green): the gate reduces to the POINT-SWAP gate
`QuadricRulingPointSwap` (`σ (ruling point A) = ruling point B` and back) —
each seed is the unit point cycle at its ruling generic point
(`GSTQuadricSeeds.lean:455-462`), the residue weight is one, so the
pushforward of a seed is the point cycle at the image ruling point.  The
POINT-SWAP gate's own route is mapped in §0 (the ideal-exchange battle —
the finite-line twin `finiteLineCycle_genericPoint`,
`GSTFiniteLineCycleCorrespondenceAction.lean:240-245`, transposed at the
quadric side ideals) and is THE DRAFT-GAP of this front (see
`research/records/FRONT-W-route-report.md`).

THE SPINE-FREE LETTER (the corpus precedent — MAP-W's verdict): the letter
is built directly as a `RealizedFiniteClosedCorrespondence` — the
`graphCorrespondence` of the involution `quadricRulingInvolution m`
(`GSTQuadricRulingInvolution.lean:427-430` — a `ComplexSchemeEndomorphism
(quadricWorld m)`) with the middle swap operator
`quadricSwapOperator m A α β hαβ` (`GSTQuadricRulingAction.lean:291-296` —
`T α = β`, `T β = α`) as the cohomology operator — the pattern of
`diagonalRealized` (`GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-67`).
NO `GeometricCycleClassSpine` is touched; the word is the one-letter
packaging `quadricOneLetterWord` (`GSTQuadricRulingWord.lean:59-77`).

THE CONJUGATION IDENTITY (§6): the atlas
`quadricMiddleAtlas` (`GSTQuadricHodgeData.lean:446-457`) is the inverse of
the middle line `u ↦ ⟨u.1 • α + u.2 • β, _⟩` (`:326-344`), so it reads a
fiber element `γ` as its unique ruling coordinates `u`, and the swap
formula exchanges exactly those coordinates: the conjugation is
`rulingSwapLetter` — pure linear algebra, closed through
`LinearEquiv.symm_apply_apply` (the corpus's own green closers of
`quadricMiddleAtlas_seedA`, `:476-482`).

MERGE PLAN (the successor push, see the route report for the full map):
the redesign replaces `quadricMiddleCycleClass` inside `quadricHodgeData`'s
`cycleClass` field by the C-design and threads the seed-swap binder; the
closure `quadric_world_hodge_closure` re-runs VERBATIM (its proof consumes
only `quadricMiddleCycleClassC_seedA`, which the gate supplies), and the
final assembly + the Clay file re-freeze the W-gates at the C-data with the
seed-swap gate instantiated at the ruling seeds (the point-swap reduction
+ the ideal-exchange battle).

Honesty ledger: every theorem in this file is proved at its stated scope
(conditional only on green inputs and, where stated, the named seed-swap
gate).  No `sorry`, no new axioms, no `native_decide`.  THE STRIKE-141 MERGE
REGISTERS THIS FILE IN CI (the lakefile lane `GSTQuadricRulingWordRouteCLib`,
the workflow `gst-quadric-ruling-word-route-c.yml`): the GitHub CI lane owns
the kernel check (repo law: no local Lean).  The former draft-gap
(`QuadricRulingPointSwap`) is DISCHARGED by strike 140
(`GSTQuadricRulingPointSwap.lean:214-215`, CI-green, imported above), so the
§7 gates bundle at the ruling seeds (`quadricRulingSwapWordC_gates_lattice`)
is UNCONDITIONAL at its lattice input.
-/

set_option maxHeartbeats 10000000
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
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTHigherDimensionalStressTest
open GSTQuadricPrimitiveRulingGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricClassScaffold
open GSTQuadricRulingInvolution GSTQuadricRulingAction
open GSTQuadricHodgeData GSTQuadricRulingWord

namespace GSTQuadricRulingWordRouteC

/-! ## §0 The seed-swap gate (the one named gate of the redesign) -/

/-- **THE σ-PUSHFORWARD AT THE MIDDLE WEIGHT** — the involution's native
cycle pushforward on the codimension-`m` cycle space (the spelling shim for
the redesign; every corpus lemma about it is consumed through the
show-bridge, because `rw` does not unfold plain defs). -/
private noncomputable def quadricRulingPush (m : ℕ) :
    codimensionCycles (quadricWorld m).X m →ₗ[ℚ]
      codimensionCycles (quadricWorld m).X m :=
  smoothProjectiveNativePushforward (quadricWorld m)
    (quadricRulingInvolution m).hom m

/-- **THE SEED-SWAP GATE** — the σ-compatibility of the two ruling seeds at
the cycle level: the involution's native pushforward exchanges the two
seeds.  This is the honest geometric content "the involution exchanges the
two rulings" at the middle weight, isolated as the redesign's single named
gate.  At the ruling seeds it reduces to the point-swap gate below. -/
def QuadricRulingSeedSwap (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m) : Prop :=
  quadricRulingPush m Z_A = Z_B ∧ quadricRulingPush m Z_B = Z_A

/-- **THE POINT-SWAP GATE** (the honest geometric core, the successor
battle): the involution exchanges the two ruling generic points.  Route
(the finite-line twin `finiteLineCycle_genericPoint`,
`GSTFiniteLineCycleCorrespondenceAction.lean:240-245`, transposed at the
quadric side ideals):

* the point-action receipt: `((quadricRulingInvolution m).hom x).asHomogeneousIdeal
  = x.asHomogeneousIdeal.comap (quadSwapGraded m)` — the `rfl` coe-chain of
  `finiteLineCycle_apply_ideal` (`:164-168`) at `Proj.map (quadSwapGraded m)`;
* the ideal exchange: the comap of the A-side ideal under the graded swap is
  the B-side ideal — the index exchange `j > m ↦ 2m+1-j ≤ m` sends the
  B-side generator family onto the A-side one (the span receipts
  `lineGenericIdeal_le_comap_rotate` / `_rotateInv`, `:98-148`, plus the
  graded roundtrip `quadSwapGraded_sq`,
  `GSTQuadricRulingInvolution.lean:322-326`);
* the point determination: `projectiveSpectrum_ext`
  (`GSTFiniteLinePointAlgebra.lean:789-797` — needs the quadric twin).

DISCHARGED BY STRIKE 140 (CI-green, `GSTQuadricRulingPointSwap.lean`):
`GSTQuadricRulingPointSwap.quadricRulingPointSwap m` proves this gate
UNCONDITIONALLY at every `m` (the ideal-exchange battle executed there,
L1-L3), so the seed-swap gate at the ruling seeds — and thereby the §7
gates bundle at the ruling seeds — is unconditional at its lattice input.
-/
def QuadricRulingPointSwap (m : ℕ) : Prop :=
  (quadricRulingInvolution m).hom (quadricRulingPointA m) = quadricRulingPointB m ∧
    (quadricRulingInvolution m).hom (quadricRulingPointB m) = quadricRulingPointA m

/-- **THE POINT-CYCLE TRANSPORT** — the σ-pushforward of a unit point cycle
is the unit point cycle at the image point: the involution preserves the
coheight (LINK 1, `quadricRulingInvolution_coheight`,
`GSTQuadricRulingAction.lean:142-153`) so the image point stays in the
codimension-`m` stratum, and its residue weight is one (LINK 2,
`quadricRulingInvolution_pointResidueWeight`, `:184-208`) so the
multiplicity is trivial. -/
theorem quadricRulingPush_pointCycle (m : ℕ)
    (x : CodimensionPoint (quadricWorld m).X m) :
    quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m x) =
      codimensionPointCycle (quadricWorld m).X m
        ⟨(quadricRulingInvolution m).hom x.1,
          (quadricRulingInvolution_coheight m x.1).trans x.2⟩ := by
  show smoothProjectiveNativePushforward (quadricWorld m)
      (quadricRulingInvolution m).hom m
      (codimensionPointCycle (quadricWorld m).X m x) = _
  rw [smoothProjectiveNativePushforward_point (quadricWorld m)
      (quadricRulingInvolution m).hom m x]
  rw [nativePointPushforward_eq (quadricRulingInvolution m).hom m x
      ((quadricRulingInvolution_coheight m x.1).trans x.2)]
  rw [quadricRulingInvolution_pointResidueWeight m x.1, one_smul]

/-- **THE POINT-CYCLE SQUARE LAW** — the σ-pushforward of the σ-pushforward
of a unit point cycle is the cycle itself: one transport to the image point,
a second transport back (the point-level involution law
`quadricRulingInvolution_apply_apply`, `GSTQuadricRulingAction.lean:95-99`),
closed through the anonymous pair by `Subtype.ext` (QH-7: never `rw` inside
the dependent pair).  This is the "identity" half of the blocker's
identity argument. -/
theorem quadricRulingPush_pointCycle_sq (m : ℕ)
    (x : CodimensionPoint (quadricWorld m).X m) :
    quadricRulingPush m
      (quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m x)) =
      codimensionPointCycle (quadricWorld m).X m x := by
  rw [quadricRulingPush_pointCycle m x,
    quadricRulingPush_pointCycle m ⟨(quadricRulingInvolution m).hom x.1,
      (quadricRulingInvolution_coheight m x.1).trans x.2⟩]
  exact congrArg (codimensionPointCycle (quadricWorld m).X m)
    (Subtype.ext (quadricRulingInvolution_apply_apply m x.1))

/-- **THE SEED-SWAP REDUCTION** — the point-swap gate discharges the
seed-swap gate at the ruling seeds: each seed is the unit point cycle at its
ruling generic point (`quadricRulingSeedA/_B`,
`GSTQuadricSeeds.lean:455-462`), and the point-cycle transport carries it to
the point cycle at the exchanged ruling point.  At the merge, the point-swap
gate is fed by strike 140's unconditional discharge
`GSTQuadricRulingPointSwap.quadricRulingPointSwap m` (the §7 lattice twin
below threads it). -/
theorem quadricRulingSeedSwap_of_pointSwap (m : ℕ) [NeZero m]
    (hlat : GSTQuadricSeeds.QuadricRulingLattice m)
    (hpt : QuadricRulingPointSwap m) :
    QuadricRulingSeedSwap m (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) := by
  have hA : quadricRulingPush m (quadricRulingSeedA m hlat) =
      quadricRulingSeedB m hlat := by
    show quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m
        ⟨quadricRulingPointA m, hlat.1⟩) = quadricRulingSeedB m hlat
    rw [quadricRulingPush_pointCycle m ⟨quadricRulingPointA m, hlat.1⟩]
    exact congrArg (codimensionPointCycle (quadricWorld m).X m)
      (Subtype.ext hpt.1)
  have hB : quadricRulingPush m (quadricRulingSeedB m hlat) =
      quadricRulingSeedA m hlat := by
    show quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m
        ⟨quadricRulingPointB m, hlat.2⟩) = quadricRulingSeedA m hlat
    rw [quadricRulingPush_pointCycle m ⟨quadricRulingPointB m, hlat.2⟩]
    exact congrArg (codimensionPointCycle (quadricWorld m).X m)
      (Subtype.ext hpt.2)
  exact ⟨hA, hB⟩

/-! ## §1 The Route C middle cycle class (ONE functional, σ-conjugate
coordinates) -/

/-- **THE ONE FUNCTIONAL** — the first coordinate functional of the seed
pair (the pair-functional engine `exists_pair_functionals`,
`GSTQuadricHodgeData.lean:176-196`: reads `1` on `Z_A`, `0` on `Z_B`).  The
SECOND coordinate of the redesigned class is NOT a second choice: it is the
σ-conjugate of this one. -/
noncomputable def quadricRulingOneFunctional (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) :
    codimensionCycles (quadricWorld m).X m →ₗ[ℚ] ℚ :=
  (exists_pair_functionals hZAB).choose.1

theorem quadricRulingOneFunctional_seedA (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) :
    quadricRulingOneFunctional m Z_A Z_B hZAB Z_A = 1 :=
  (Classical.choose_spec (exists_pair_functionals hZAB)).1

theorem quadricRulingOneFunctional_seedB (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) :
    quadricRulingOneFunctional m Z_A Z_B hZAB Z_B = 0 :=
  (Classical.choose_spec (exists_pair_functionals hZAB)).2.1

/-- **THE ROUTE C MIDDLE CYCLE CLASS** — the redesign: the middle reading
through ONE functional and the σ-pushforward,
`Z ↦ φ Z • α + φ (σ_* Z) • β` (the mirror of
`quadricMiddleCycleClass`, `GSTQuadricHodgeData.lean:545-572`, with the
second choice functional replaced by the σ-conjugate of the first — the
carrier-instance law: the linearity laws stated at the carrier's own
operations, verbatim in the corpus's shape). -/
noncomputable def quadricMiddleCycleClassC (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    codimensionCycles (quadricWorld m).X m →ₗ[ℚ]
      RationalSingularCohomology A (2 * m) :=
  { toFun := fun Wt =>
      quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
        + quadricRulingOneFunctional m Z_A Z_B hZAB
            (quadricRulingPush m Wt) • β
    map_add' := by
      intro Wt Wt'
      show quadricRulingOneFunctional m Z_A Z_B hZAB (Wt + Wt') • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m (Wt + Wt')) • β
          = quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m Wt) • β
            + (quadricRulingOneFunctional m Z_A Z_B hZAB Wt' • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m Wt') • β)
      rw [map_add, map_add, map_add, add_smul, add_smul]
      abel
    map_smul' := by
      intro q Wt
      show quadricRulingOneFunctional m Z_A Z_B hZAB (q • Wt) • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m (q • Wt)) • β
          = q • (quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m Wt) • β)
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_add, smul_smul, smul_smul] }

/-- **THE C-CLASS VALUE FORMULA** — the reading formula, isolated for the
identity argument of §3. -/
theorem quadricMiddleCycleClassC_apply (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (Wt : codimensionCycles (quadricWorld m).X m) :
    quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap Wt =
      quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
        + quadricRulingOneFunctional m Z_A Z_B hZAB
            (quadricRulingPush m Wt) • β := rfl

/-- **THE FIRST RULING SEED EQUATION** — `Z_A ↦ α` (the closure's
`hclassA` input, `GSTQuadricHodgeData.lean:1008-1011`): the functional reads
`1` on `Z_A`, and its σ-conjugate reads `φ (σ_* Z_A) = φ Z_B = 0` — the
gate.  The mirror of `quadricMiddleCycleClass_seedA`,
`GSTQuadricHodgeData.lean:576-586`. -/
theorem quadricMiddleCycleClassC_seedA (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap Z_A = α := by
  show quadricRulingOneFunctional m Z_A Z_B hZAB Z_A • α
      + quadricRulingOneFunctional m Z_A Z_B hZAB
          (quadricRulingPush m Z_A) • β = α
  rw [quadricRulingOneFunctional_seedA m Z_A Z_B hZAB, hswap.1,
    quadricRulingOneFunctional_seedB m Z_A Z_B hZAB,
    one_smul, zero_smul, add_zero]

/-- **THE SECOND RULING SEED EQUATION** — `Z_B ↦ β` (the mirror). -/
theorem quadricMiddleCycleClassC_seedB (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap Z_B = β := by
  show quadricRulingOneFunctional m Z_A Z_B hZAB Z_B • α
      + quadricRulingOneFunctional m Z_A Z_B hZAB
          (quadricRulingPush m Z_B) • β = β
  rw [quadricRulingOneFunctional_seedB m Z_A Z_B hZAB, hswap.2,
    quadricRulingOneFunctional_seedA m Z_A Z_B hZAB,
    zero_smul, one_smul, zero_add]

/-! ## §2 The Route C Hodge data (the redesign of the assembled data's
middle cycle-class map) -/

/-- **THE ROUTE C HODGE DATA** — the assembled quadric Hodge data with the
middle cycle-class map redesigned through ONE functional and the
σ-pushforward: the verbatim twin of `quadricHodgeData`
(`GSTQuadricHodgeData.lean:751-772`) with `quadricMiddleCycleClassC` in the
middle slot (and the seed-swap binder threaded to it).  The BIGRADING is
UNCHANGED: every fiber receipt (the middle fiber = the span of the two
ruling classes; the live/dead/zero fibers) transfers verbatim. -/
noncomputable def quadricHodgeDataC (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    HodgeBigradedBettiData (quadricWorld m) where
  analytification := A
  hodgeBigrading := fun p => quadricBigrading m A κ α β p
  cycleClass := fun p =>
    if hpnm : p = m then
      Eq.rec (motive := fun q _ =>
          codimensionCycles (quadricWorld m).X q →ₗ[ℚ]
            RationalSingularCohomology A (2 * q))
        (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap)
        hpnm.symm
    else if hple : p ≤ 2 * m then
      quadricWeightCycleClass m A κ Z hZne p hple hpnm
    else
      0

/-- **THE MIDDLE CYCLE-CLASS RECEIPT** — the C-data's middle cycle-class map
is the C-class (the QH-1/QH-2 twin of
`quadricHodgeData_cycleClass_middle`, `GSTQuadricHodgeData.lean:786-811`:
the EXPLICIT `Eq.rec` transport, `split` ONLY — no show-spell of the dite,
the case-1 `rfl` through proof irrelevance). -/
theorem quadricHodgeDataC_cycleClass_middle (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
      = quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap := by
  have h1 : (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
      = ((fun (p : ℕ) =>
      if hpnm : p = m then
        Eq.rec (motive := fun q _ =>
            codimensionCycles (quadricWorld m).X q →ₗ[ℚ]
              RationalSingularCohomology A (2 * q))
          (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap)
          hpnm.symm
      else if hple : p ≤ 2 * m then
        quadricWeightCycleClass m A κ Z hZne p hple hpnm
      else
        0) m) := rfl
  rw [h1]
  dsimp only
  split
  · rfl
  · next h => exact absurd rfl h

/-- **THE MIDDLE FIBER RECEIPT** — the C-data's middle rational Hodge fiber
is exactly the rational span of the two ruling classes: VERBATIM the twin
of `quadricHodgeData_middleFiber` (`GSTQuadricHodgeData.lean:876-893`) —
the redesign changes only the cycle-class map, and the fiber receipt reads
only the (unchanged) bigrading. -/
theorem quadricHodgeDataC_middleFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      = Submodule.span ℚ
          (Set.range (![α, β] : Fin 2 →
            RationalSingularCohomology A (2 * m))) := by
  show rationalHodgeSubspace (quadricBigrading m A κ α β m) = _
  rw [quadricBigrading_middle m A κ α β]
  exact GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_span_eq
    (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
    (Nat.pos_of_neZero m)

/-! ## §3 The spine-free σ-letter (the realized correspondence) -/

/-- **THE LETTER'S POINTWISE CLASS SQUARE — THE IDENTITY ARGUMENT.**  At the
C-data, the involution's graph correspondence realizes the middle swap
operator on every genuine codimension-`m` point atom.  Both sides reduce to
`φ (σ_* Z_x) • α + φ Z_x • β`:

* LHS: the graph's point image is the native point pushforward
  (`graphCorrespondence_nativePointImage_eq`,
  `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:191-198`), which
  is the σ-pushforward of the point cycle
  (`smoothProjectiveNativePushforward_point`, `:221-231`); the C-class reads
  it as `φ (σ_* Z_x) • α + φ (σ_* σ_* Z_x) • β`, and the point-cycle square
  law (§0) kills the double pushforward;
* RHS: the swap operator's formula `T (a • α + b • β) = b • α + a • β`
  (`quadricSwapOperator_swap`, `GSTQuadricRulingAction.lean:333-341`)
  exchanges exactly the two readings.

The word's realizes square is thereby an IDENTITY — no coincidence demand on
chosen data remains.  (The pattern twin:
`diagonal_realizes_identity_on_points`,
`GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:45-50`.) -/
theorem quadricRulingSwapLetter_realizes (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (FiniteClosedCorrespondence.graphCorrespondence
        (quadricRulingInvolution m)).RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricSwapOperator m A α β hαβ) := by
  intro x
  rw [FiniteClosedCorrespondence.graphCorrespondence_nativePointImage_eq]
  rw [quadricHodgeDataC_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap]
  -- the point-level image is the σ-pushforward of the point cycle
  have himg : nativePointPushforward (quadricRulingInvolution m).hom m x =
      quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m x) :=
    (smoothProjectiveNativePushforward_point (quadricWorld m)
      (quadricRulingInvolution m).hom m x).symm
  rw [himg]
  -- the reading formula on both sides (the one-hypothesis law, spelled as a
  -- DEFEQ show — the keyed-matching trap bypassed: the LinearMap's own
  -- toFun IS the reading formula, so `quadricMiddleCycleClassC_apply`'s
  -- `rfl` closes the unfold definitionally)
  show quadricRulingOneFunctional m Z_A Z_B hZAB
      (quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m x)) • α
    + quadricRulingOneFunctional m Z_A Z_B hZAB
      (quadricRulingPush m (quadricRulingPush m
        (codimensionPointCycle (quadricWorld m).X m x))) • β
    = quadricSwapOperator m A α β hαβ
      (quadricRulingOneFunctional m Z_A Z_B hZAB
        (codimensionPointCycle (quadricWorld m).X m x) • α
      + quadricRulingOneFunctional m Z_A Z_B hZAB
        (quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m x)) • β)
  -- the σ² receipt: the double pushforward dies (the identity half)
  rw [quadricRulingPush_pointCycle_sq m x]
  -- the swap formula: the exchange (the conjugation half) — the identity
  exact (quadricSwapOperator_swap m A α β hαβ
    (quadricRulingOneFunctional m Z_A Z_B hZAB
      (codimensionPointCycle (quadricWorld m).X m x))
    (quadricRulingOneFunctional m Z_A Z_B hZAB
      (quadricRulingPush m (codimensionPointCycle (quadricWorld m).X m x)))).symm

/-- **THE SPINE-FREE σ-LETTER** — the ruling-swap realized correspondence:
the graph correspondence of the ruling involution (the geometric carrier)
with the middle swap operator as the cohomological operator (the
`diagonalRealized` pattern, NO spine: the structure is inhabited directly).
The letter at the C-data — `T α = β`, `T β = α` on the middle classes
(`quadricSwapOperator_α/_β`, `GSTQuadricRulingAction.lean:314-329`). -/
noncomputable def quadricRulingSwapLetterC (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    RealizedFiniteClosedCorrespondence (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m where
  geometry := FiniteClosedCorrespondence.graphCorrespondence
    (quadricRulingInvolution m)
  cohomologyOperator := quadricSwapOperator m A α β hαβ
  realizes_on_points := quadricRulingSwapLetter_realizes m A κ α β hαβ
    Z Z_A Z_B hZne hZAB hswap

/-! ## §4 The word (the one-letter packaging) -/

/-- **THE ROUTE C WORD** — the one-letter word `[(1, σ-letter)]` at the
C-data (the packaging `quadricOneLetterWord`,
`GSTQuadricRulingWord.lean:59-63`). -/
noncomputable def quadricRulingSwapWordC (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadricOneLetterWord (quadricRulingSwapLetterC m A κ α β hαβ
    Z Z_A Z_B hZne hZAB hswap)

/-- **THE WORD'S OPERATOR IS THE SWAP OPERATOR** — the packaging receipt
(`quadricOneLetterWord_cohomologyOperator`, `GSTQuadricRulingWord.lean:67-77`,
+ the structure projection, closed at the defeq). -/
theorem quadricRulingSwapWordC_operator (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (realizedWordPair
        (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).cohomologyOperator =
      quadricSwapOperator m A α β hαβ :=
  (quadricOneLetterWord_cohomologyOperator
      (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).trans rfl

/-! ## §5 The W_hodge gate (the middle-fiber stability) -/

/-- **THE W_hodge GATE** — the word's cohomology operator carries every
middle Hodge fiber element into the rational Hodge subspace: the operator
is the swap operator, the middle fiber is exactly the span of the two
ruling classes (§2's receipt — the bigrading is unchanged by the redesign),
and the swap operator stabilizes that span
(`quadricSwapOperator_mem_span`, `GSTQuadricRulingAction.lean:345-358`).
The one-hypothesis law: the fiber membership derivation is stated once
(`hγ`), the fiber receipt rewrites the GOAL only. -/
theorem quadricRulingSwapWordC_hodge (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      (realizedWordPair
        (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).cohomologyOperator γ.1 ∈
        rationalHodgeSubspace
          ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) := by
  intro γ
  rw [quadricRulingSwapWordC_operator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
  have hspan : rationalHodgeSubspace
      ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) =
    Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
    quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap
  have hγ : γ.1 ∈ Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) := by
    rw [← hspan]
    exact γ.2
  rw [hspan]
  exact quadricSwapOperator_mem_span m A α β hαβ γ.1 hγ

/-! ## §6 The hconj gate (the conjugation identity) -/

/-- **THE SWAP-LETTER COORDINATE LAW** (the §6 auxiliary): the middle line's
value at the swapped ruling cycle is the exchanged pair-combination —
`rulingSwapLetter u = (u.2, u.1)` by `rfl`
(`rulingSwapLetter_apply`, `GSTHigherDimensionalStressTest.lean:330-331`,
the `LinearMap.prod` application chain).  Stated at the generic world data
(the `quadricMiddleLine` machinery of `GSTQuadricHodgeData.lean:326-344`,
§1's Generic section). -/
theorem rulingSwapLetter_coord {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : ℕ}
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology H.analytification (2 * p))))
    (u : RulingCycle) :
    (quadricMiddleLine (V := V) (H := H) α β hspan (rulingSwapLetter u)).1
      = u.2 • α + u.1 • β := rfl

/-- **THE hconj GATE — THE CONJUGATION IDENTITY.**  The word's operator
conjugates through the middle atlas to the ruling swap letter: the atlas is
the inverse of the middle line `u ↦ ⟨u.1 • α + u.2 • β, _⟩`
(`quadricMiddleLine`, `GSTQuadricHodgeData.lean:326-344`), so it reads a
fiber element as its unique ruling coordinates, and the swap formula
exchanges exactly those coordinates — the conjugation closes through
`LinearEquiv.symm_apply_apply` (the corpus's own green closer of
`quadricMiddleAtlas_seedA`, `GSTQuadricHodgeData.lean:476-482`; the
`rulingSwapLetter` coordinate law `rulingSwapLetter u = (u.2, u.1)`,
`GSTHigherDimensionalStressTest.lean:330-331`).
The simpa-spelling law: `exact`/`rfl` at the defeq, never `simpa`. -/
theorem quadricRulingSwapWordC_hconj (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
        (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
        ⟨(realizedWordPair
            (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).cohomologyOperator γ.1,
          quadricRulingSwapWordC_hodge m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap γ⟩
        = rulingSwapLetter
          (quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
            (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ) := by
  intro γ
  -- the ruling coordinates of γ (the middle line's surjectivity)
  obtain ⟨u, hu⟩ := quadricMiddleLine_surjective
    (V := quadricWorld m)
    (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) α β
    (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ
  -- the atlas reads γ as u
  have hatlas : quadricMiddleAtlas
      (V := quadricWorld m)
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
      (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ = u := by
    rw [← hu]
    exact LinearEquiv.symm_apply_apply _ u
  -- the value equation and the swap formula
  have hval : γ.1 = u.1 • α + u.2 • β := (congrArg Subtype.val hu).symm
  have hop : (realizedWordPair
      (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).cohomologyOperator γ.1
      = u.2 • α + u.1 • β := by
    rw [quadricRulingSwapWordC_operator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap,
      hval]
    exact quadricSwapOperator_swap m A α β hαβ u.1 u.2
  -- the goal's pair atomically equals the middle line at the swapped
  -- ruling cycle (the component rewrite's motive dies on the dependent
  -- second slot — the pair is rewritten WHOLE: the resolved-pair law)
  have hpair : (⟨(realizedWordPair
        (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).cohomologyOperator γ.1,
      quadricRulingSwapWordC_hodge m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap γ⟩ :
      ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m) =
      quadricMiddleLine (V := quadricWorld m)
        (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) α β
        (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
        (rulingSwapLetter u) := by
    apply Subtype.ext
    show (realizedWordPair
        (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).cohomologyOperator γ.1
        = (rulingSwapLetter u).1 • α + (rulingSwapLetter u).2 • β
    exact hop.trans
      (rulingSwapLetter_coord (V := quadricWorld m)
        (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) α β
        (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) u).symm
  -- the conjugation identity (the pair rewritten whole, then the atlas read)
  rw [hpair, hatlas]
  exact LinearEquiv.symm_apply_apply _ (rulingSwapLetter u)

/-! ## §7 The gate-form discharge (the W-triple at the C-data) -/

/-- **THE W-TRIPLE DISCHARGE** — the three ruling-word plug-in gates of the
successor merge, at the fully spelled Route C data (QH-7: no `set`): the
word exists, its operator is Hodge-stable at the middle weight, and its
middle-atlas conjugation is the ruling swap letter.  Consumed by the
re-frozen gates of `quadric_world_hodge_closure_of_gates`
(`GSTQuadricFinalAssembly.lean:198-248`) at the C-data: substitute
`quadricHodgeDataC … hswap` for `quadricHodgeData …` in the W/W_hodge/hconj
binders (the closure re-runs verbatim — its proof consumes only the seed
equation `quadricMiddleCycleClassC_seedA`, which §1 supplies). -/
theorem quadricRulingSwapWordC_gates (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ∃ W : RealizedCorrespondenceWord (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      (∀ γ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
        (realizedWordPair W).cohomologyOperator γ.1 ∈
          rationalHodgeSubspace
            ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
      ∧ (∀ γ : ClassicalHodgeFiber (quadricWorld m)
            (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
          ∃ h : (realizedWordPair W).cohomologyOperator γ.1 ∈
              rationalHodgeSubspace
                ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m),
            quadricMiddleAtlas (V := quadricWorld m)
              (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
              α β hαβ
              (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
              ⟨(realizedWordPair W).cohomologyOperator γ.1, h⟩
              = rulingSwapLetter
                (quadricMiddleAtlas (V := quadricWorld m)
                  (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
                  α β hαβ
                  (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ)) := by
  refine ⟨quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap,
    quadricRulingSwapWordC_hodge m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap, ?_⟩
  intro γ
  exact ⟨quadricRulingSwapWordC_hodge m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap γ,
    quadricRulingSwapWordC_hconj m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap γ⟩

/-- **THE GATES BUNDLE AT THE RULING SEEDS** — the §7 discharge registration
(the strike-141 merge's step 2): at the ruling seeds, the seed-swap gate is
discharged by STRIKE 140's unconditional point swap
(`GSTQuadricRulingPointSwap.quadricRulingPointSwap m`,
`GSTQuadricRulingPointSwap.lean:214-215`, CI-green) through the §0 reduction
`quadricRulingSeedSwap_of_pointSwap`, so the W-triple exists at the
ruling-seed data with NO input beyond the lattice
`hlat : GSTQuadricSeeds.QuadricRulingLattice m` (plus the ambient gates of
the data: the analytification `A`, the hyperplane-class family `κ`, the two
ruling classes `α β` with their independence, the seed family `Z` with its
nonvanishing).  This is the form the final assembly re-freezes
(`GSTQuadricFinalAssembly.lean`, the merge's step 4: the data-term's
`hswap`-slot fed with this very reduction). -/
theorem quadricRulingSwapWordC_gates_lattice (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hlat : GSTQuadricSeeds.QuadricRulingLattice m) :
    ∃ W : RealizedCorrespondenceWord (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z
          (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
          (quadricRulingSeeds_independent m hlat)
          (quadricRulingSeedSwap_of_pointSwap m hlat
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m,
      (∀ γ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeDataC m A κ α β Z
            (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
            (quadricRulingSeeds_independent m hlat)
            (quadricRulingSeedSwap_of_pointSwap m hlat
              (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m,
        (realizedWordPair W).cohomologyOperator γ.1 ∈
          rationalHodgeSubspace
            ((quadricHodgeDataC m A κ α β Z
              (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
              (quadricRulingSeeds_independent m hlat)
              (quadricRulingSeedSwap_of_pointSwap m hlat
                (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading m))
      ∧ (∀ γ : ClassicalHodgeFiber (quadricWorld m)
            (quadricHodgeDataC m A κ α β Z
              (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
              (quadricRulingSeeds_independent m hlat)
              (quadricRulingSeedSwap_of_pointSwap m hlat
                (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m,
          ∃ h : (realizedWordPair W).cohomologyOperator γ.1 ∈
              rationalHodgeSubspace
                ((quadricHodgeDataC m A κ α β Z
                  (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
                  (quadricRulingSeeds_independent m hlat)
                  (quadricRulingSeedSwap_of_pointSwap m hlat
                    (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading m),
            quadricMiddleAtlas (V := quadricWorld m)
              (H := quadricHodgeDataC m A κ α β Z
                (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
                (quadricRulingSeeds_independent m hlat)
                (quadricRulingSeedSwap_of_pointSwap m hlat
                  (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
              α β hαβ
              (quadricHodgeDataC_middleFiber m A κ α β Z
                (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
                (quadricRulingSeeds_independent m hlat)
                (quadricRulingSeedSwap_of_pointSwap m hlat
                  (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
              ⟨(realizedWordPair W).cohomologyOperator γ.1, h⟩
              = rulingSwapLetter
                (quadricMiddleAtlas (V := quadricWorld m)
                  (H := quadricHodgeDataC m A κ α β Z
                    (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
                    (quadricRulingSeeds_independent m hlat)
                    (quadricRulingSeedSwap_of_pointSwap m hlat
                      (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
                  α β hαβ
                  (quadricHodgeDataC_middleFiber m A κ α β Z
                    (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
                    (quadricRulingSeeds_independent m hlat)
                    (quadricRulingSeedSwap_of_pointSwap m hlat
                      (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) γ)) :=
  quadricRulingSwapWordC_gates m A κ α β hαβ Z
    (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat) hZne
    (quadricRulingSeeds_independent m hlat)
    (quadricRulingSeedSwap_of_pointSwap m hlat
      (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))

/-! ## Receipts (the CI-time audit list — the strike-141 merge stamps them) --/

-- The CI lane (the lakefile lane `GSTQuadricRulingWordRouteCLib`, the
-- workflow `gst-quadric-ruling-word-route-c.yml`) owns the kernel check:

#check QuadricRulingSeedSwap
#check QuadricRulingPointSwap
#check quadricRulingPush_pointCycle
#check quadricRulingPush_pointCycle_sq
#check quadricRulingSeedSwap_of_pointSwap
#check quadricRulingOneFunctional
#check quadricMiddleCycleClassC
#check quadricMiddleCycleClassC_seedA
#check quadricMiddleCycleClassC_seedB
#check quadricHodgeDataC
#check quadricHodgeDataC_cycleClass_middle
#check quadricHodgeDataC_middleFiber
#check quadricRulingSwapLetter_realizes
#check quadricRulingSwapLetterC
#check quadricRulingSwapWordC
#check quadricRulingSwapWordC_operator
#check quadricRulingSwapWordC_hodge
#check quadricRulingSwapWordC_hconj
#check quadricRulingSwapWordC_gates
#check quadricRulingSwapWordC_gates_lattice

#print axioms quadricRulingPush_pointCycle
#print axioms quadricRulingPush_pointCycle_sq
#print axioms quadricRulingSeedSwap_of_pointSwap
#print axioms quadricMiddleCycleClassC_seedA
#print axioms quadricMiddleCycleClassC_seedB
#print axioms quadricHodgeDataC_cycleClass_middle
#print axioms quadricHodgeDataC_middleFiber
#print axioms quadricRulingSwapLetter_realizes
#print axioms quadricRulingSwapWordC_operator
#print axioms quadricRulingSwapWordC_hodge
#print axioms quadricRulingSwapWordC_hconj
#print axioms quadricRulingSwapWordC_gates
#print axioms quadricRulingSwapWordC_gates_lattice

end GSTQuadricRulingWordRouteC

end -- noncomputable section

/-! ## MERGE STATUS (strike 141 — the W front's final landing)

FRONT-W, ROUTE C (the σ-compatible middle-class redesign).  The realized
word exists at the redesigned data as the SPINE-FREE one-letter word — the
involution's graph correspondence with the middle swap operator — and:

* the W_hodge gate closes through the middle-fiber stability of the swap
  operator (the fiber receipt survives the redesign verbatim: the
  bigrading is untouched);
* the hconj gate closes as the CONJUGATION IDENTITY — the atlas's ruling
  coordinates are exchanged by the swap formula, closed through
  `LinearEquiv.symm_apply_apply`;
* the pointwise realization square (the letter's `realizes_on_points`) —
  the historical blocker — is an IDENTITY: the C-class's second coordinate
  is the σ-conjugate of the first, so both sides of the square reduce to
  `φ (σ_* Z_x) • α + φ Z_x • β` through the green involution links
  (coheight preservation, residue weight one, the point-level σ² law).

THE FORMER DRAFT-GAP `QuadricRulingPointSwap` (the point-level seed
exchange — the ideal-exchange battle, the finite-line twin mapped in §0) is
CLOSED BY STRIKE 140 (`GSTQuadricRulingPointSwap.lean`, CI-green,
unconditional at every `m`); its reduction
`quadricRulingSeedSwap_of_pointSwap` (§0) is thereby unconditional at the
lattice, and the §7 gates bundle at the ruling seeds
(`quadricRulingSwapWordC_gates_lattice`) carries NO gate beyond the
lattice.  No `sorry`, no new axioms, no `native_decide`.  The GitHub CI
lane (the `GSTQuadricRulingWordRouteCLib` lane,
`gst-quadric-ruling-word-route-c.yml`) owns the kernel check. -/
