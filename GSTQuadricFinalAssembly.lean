import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricClassScaffold
import GSTQuadricRulingInvolution
import GSTQuadricRulingAction
import GSTQuadricRulingLattice
import GSTQuadricTruncationTower
import GSTQuadricAnalytification
import GSTQuadricRulingWord
import GSTNonzeroCohomologyOfHomology
import GSTSingularCohomologyMaps
import GSTComponentCohomologyZero
import GSTQuadricHodgeData

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-ASSEMBLY — THE FINAL CONVERGENCE ON `quadric_world_hodge_closure`

THE TARGET: the discharge of the frozen plug-in gates of
`quadric_world_hodge_closure` (`GSTQuadricHodgeData.lean:972`) at the genuine
quadric world — reduced to the honest NAMED GATES, with EVERYTHING between the
gates and the closure proved:

* **G0 — the classification gate** (`QuadricPointsGate m`, the honest
  cone-quotient space `QuadricSpace m` of `GSTQuadricAnalytification`): the
  assembled analytification `A = quadricAnalytificationOfGate m G0` carries
  the honest classical topology;
* **G2 — the path-joinedness gate** (the hmono₀ input): with the κ-family's
  nonvanishing, the scaffold's `mono₀_of_gates` closes hmono₀ at ANY
  path-joined honest space;
* **G3 — the live-weight homology gate** (the hκne input at the live weights
  `0 < p ≤ 2m`, `p ≠ m`): the ML-2 engine
  `exists_nonzero_cohomology_of_nontrivial_homology` turns each live-weight
  homology nontriviality into a genuine nonzero cohomology class — the whole
  κ-side is PURE REDUCTION;
* **(α β hαβ) — the middle pair gates**: direct plug-ins (the ML-3 rank-2
  reduction engine is the mapped successor);
* **G5 — the ruling lattice gate** (`QuadricRulingLattice m`): the seeds'
  ruling cycles discharge (Z_A, Z_B, hZAB) — GREEN source
  (`GSTQuadricSeeds.lean:483`) modulo the lattice fact;
* **(Z hZne) — the truncation-family gates**: direct plug-ins (the truncation
  tower's discharge route);
* **(W W_hodge hconj) — the ruling-word gates**: direct plug-ins (the
  involution's graph realization route).

THE FIRING: from the gates, the FULL plug-in data is assembled and
`quadric_world_hodge_closure` discharges BOTH CONJECTURE FORMS at the
assembled Hodge data at EVERY `m ≥ 1`.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeExactClayStatement
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricClassScaffold
open GSTQuadricRulingLattice GSTQuadricTruncationTower
open GSTQuadricAnalytification GSTQuadricRulingWord
open GSTQuadricHodgeData
open GSTSingularCohomologyMaps
open MvPolynomial

namespace GSTQuadricFinalAssembly

/-! ## §1 The named gates -/

/-- **G2 — THE PATH-JOINEDNESS GATE** — the hmono₀ input at the honest
cone-quotient model (the scaffold's `mono₀_of_gates` consumes exactly this
shape through the definitional carrier). -/
def QuadricSpacePathJoined (m : ℕ) : Prop :=
  ∀ x y : QuadricSpace m, Path x y

/-- **G3 — THE LIVE-WEIGHT HOMOLOGY GATE** — the hκne input at the live
weights `0 < p ≤ 2m`, `p ≠ m`: the rational singular homology of the honest
quadric space is nontrivial at every live even degree (the ML-2 engine's
input).  This is the front's deepest honest homology content, isolated as an
explicit named gate. -/
def QuadricLiveHomology (m : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → p ≤ 2 * m → p ≠ m →
    Nontrivial ((singularChainsOf (quadricSpace m)).homology (2 * p))

/-! ## §2 The κ-family (the reduction-only construction) -/

/-- **THE H⁰ CONSTANT CLASS** — the degree-zero class of the constant-one
component function (the component machine's inverse image — the M = 1 case
of the finite-line weight-zero law's machine). -/
noncomputable def quadricKappaZero (m : ℕ) (G0 : QuadricPointsGate m) :
    RationalSingularCohomology (quadricAnalytificationOfGate m G0) 0 :=
  (componentCohomologyZeroEquiv (quadricAnalytificationOfGate m G0)).symm
    (fun _ => (1 : ℚ))

/-- **THE CONSTANT CLASS DOES NOT VANISH** — the constant-one function is
nonzero (the component quotient is inhabited: the honest space is nonempty),
and the component machine is an equivalence. -/
theorem quadricKappaZero_ne_zero (m : ℕ) (G0 : QuadricPointsGate m) :
    quadricKappaZero m G0 ≠ 0 := by
  intro hzero
  obtain ⟨x⟩ := quadricAnalytificationOfGate_nonempty m G0
  have hpoint : ZerothHomotopy ↥(quadricAnalytificationOfGate m G0).space :=
    ZerothHomotopy.mk x
  have hfun : (fun _ : ZerothHomotopy ↥(quadricAnalytificationOfGate m G0).space
        => (1 : ℚ)) = 0 := by
    have h1 : (componentCohomologyZeroEquiv (quadricAnalytificationOfGate m G0))
        (quadricKappaZero m G0) =
      (fun _ : ZerothHomotopy ↥(quadricAnalytificationOfGate m G0).space
        => (1 : ℚ)) := by
      show (componentCohomologyZeroEquiv (quadricAnalytificationOfGate m G0))
        ((componentCohomologyZeroEquiv (quadricAnalytificationOfGate m G0)).symm
          (fun _ => (1 : ℚ))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [hzero, map_zero] at h1
    exact h1.symm
  have hread : (1 : ℚ) = (0 : ℚ) := congrFun hfun hpoint
  exact zero_ne_one hread.symm

/-- **THE κ-FAMILY (GATE-REDUCED)** — the hyperplane-class family of the
quadric world: the constant class at weight zero, the ML-2 choice class at
every live weight (`0 < p ≤ 2m`, `p ≠ m`), and zero at the dead weights
(unconstrained by the closure's gates). -/
noncomputable def quadricKappa (m : ℕ) [NeZero m] (G0 : QuadricPointsGate m)
    (G3 : QuadricLiveHomology m)
    (p : ℕ) : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * p) :=
  match p with
  | 0 => quadricKappaZero m G0
  | k + 1 =>
    if hlive : k + 1 ≤ 2 * m ∧ k + 1 ≠ m then
      Classical.choose (exists_nonzero_cohomology_of_nontrivial_homology
        (quadricSpace m) (2 * (k + 1)) (by omega)
        (G3 (k + 1) (by omega) hlive.1 hlive.2))
    else 0

/-- **THE κ-FAMILY DOES NOT VANISH AT THE LIVE WEIGHTS** — the closure's hκne
gate: the weight-zero branch is the constant class (`quadricKappaZero_ne_zero`),
and every live positive weight is the ML-2 choice class, whose nonvanishing is
the choice's specification.  The κ-side of the closure is PURE REDUCTION: the
named homology gate G3 is the only input beyond the classification gate. -/
theorem quadricKappa_ne_zero (m : ℕ) [NeZero m] (G0 : QuadricPointsGate m)
    (G3 : QuadricLiveHomology m) {p : ℕ}
    (hple : p ≤ 2 * m) (hpne : p ≠ m) :
    quadricKappa m G0 G3 p ≠ 0 := by
  rcases p with _ | k
  · exact quadricKappaZero_ne_zero m G0
  · have hl1 : k + 1 ≤ 2 * m := by omega
    have hl2 : k + 1 ≠ m := by omega
    have hlive : k + 1 ≤ 2 * m ∧ k + 1 ≠ m := ⟨hl1, hl2⟩
    have hch : ∃ ω : singularCohomologyOf (quadricSpace m) (2 * (k + 1)), ω ≠ 0 :=
      exists_nonzero_cohomology_of_nontrivial_homology
        (quadricSpace m) (2 * (k + 1)) (by omega)
        (G3 (k + 1) (by omega) hlive.1 hlive.2)
    show (if hlive : k + 1 ≤ 2 * m ∧ k + 1 ≠ m then
        Classical.choose (exists_nonzero_cohomology_of_nontrivial_homology
          (quadricSpace m) (2 * (k + 1)) (by omega)
          (G3 (k + 1) (by omega) hlive.1 hlive.2))
        else 0) ≠ 0
    rw [dif_pos hlive]
    exact Classical.choose_spec hch

/-! ## §3 THE FIRING (both conjecture forms, every m ≥ 1) -/

/-- **THE GATE-REDUCED CLOSURE — THE FIRING.**  From the named gates — the
classification gate G0 (the honest cone-quotient space), the path-joinedness
gate G2 (hmono₀'s input), the live-weight homology gate G3 (hκne's input at
every live weight), the middle pair `α β` with their independence, the ruling
lattice gate G5 (the seed cycles' discharge), the truncation family `Z` with
its nonvanishing, and the ruling-swap realized word `W` with its Hodge
stability and its middle-atlas conjugation — BOTH CONJECTURE FORMS land at
the assembled Hodge data of the genuine quadric world at EVERY `m ≥ 1`,
through the executed closure of strike 128.  Everything between the named
gates and the conjecture forms is PROVED: the κ-family is reduction-only,
and the H⁰ monogenicity is the scaffold's gate form. -/
theorem quadric_world_hodge_closure_of_gates (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (G2 : QuadricSpacePathJoined m)
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
        (quadricRulingSeeds_independent m G5)) m)
    (W_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
          (quadricRulingSeeds_independent m G5)) m,
      (realizedWordPair W).cohomologyOperator γ.1 ∈
        rationalHodgeSubspace
          ((quadricHodgeData m (quadricAnalytificationOfGate m G0)
            (quadricKappa m G0 G3) α β Z
            (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
            (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
            (quadricRulingSeeds_independent m G5)).hodgeBigrading m))
    (hconj : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
          (quadricRulingSeeds_independent m G5)) m,
      quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
          (quadricRulingSeeds_independent m G5)) α β hαβ
        (quadricHodgeData_middleFiber m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
          (quadricRulingSeeds_independent m G5))
        ⟨(realizedWordPair W).cohomologyOperator γ.1, W_hodge γ⟩
        = rulingSwapLetter
          (quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m (quadricAnalytificationOfGate m G0)
              (quadricKappa m G0 G3) α β Z
              (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
              (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
              (quadricRulingSeeds_independent m G5)) α β hαβ
            (quadricHodgeData_middleFiber m (quadricAnalytificationOfGate m G0)
              (quadricKappa m G0 G3) α β Z
              (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
              (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
              (quadricRulingSeeds_independent m G5)) γ)) :
    EveryHodgeClassIsRationalAlgebraic
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
        (quadricRulingSeeds_independent m G5)) ∧
    EveryHodgeClassIsFiniteRationalCombination
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        (fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne)
        (quadricRulingSeeds_independent m G5)) := by
  -- the assembled analytification and the κ-family's nonvanishing
  have hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      quadricKappa m G0 G3 p ≠ 0 :=
    fun p hple hpne => quadricKappa_ne_zero m G0 G3 hple hpne
  -- the H⁰ monogenicity: the scaffold's gate form (the path-joinedness
  -- rides the definitional carrier of the honest cone-quotient space)
  have hmono₀ : ∀ x : RationalSingularCohomology
      (quadricAnalytificationOfGate m G0) 0,
      ∃ r : ℚ, x = r • quadricKappa m G0 G3 0 :=
    mono₀_of_gates m (quadricAnalytificationOfGate m G0)
      (quadricKappa m G0 G3) hκne G2
  -- the firing: strike 128's executed closure, at the full plug-in scope
  exact quadric_world_hodge_closure m
    (quadricAnalytificationOfGate m G0)
    (quadricKappa m G0 G3) hκne hmono₀ α β hαβ Z hZne
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
    (quadricRulingSeeds_independent m G5)
    W W_hodge hconj

/-! ## Receipts -/

#check QuadricSpacePathJoined
#check QuadricLiveHomology
#check quadricKappaZero
#check quadricKappaZero_ne_zero
#check quadricKappa
#check quadricKappa_ne_zero
#check quadric_world_hodge_closure_of_gates
#check exists_nonzero_cohomology_of_nontrivial_homology
#check componentCohomologyZeroEquiv
#check quadric_world_hodge_closure

#print axioms quadricKappaZero_ne_zero
#print axioms quadricKappa_ne_zero
#print axioms quadric_world_hodge_closure_of_gates

end GSTQuadricFinalAssembly

end -- noncomputable section
