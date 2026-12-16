import Mathlib
import GSTHigherDimensionalStressTest

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE REALIZATION WELD (STRIKE 124)

Strike 123's named next front, EXECUTED: "realizing the lattice swap
letters as `RealizedCorrespondenceWord`s on genuine quadric/cubic worlds
(the wave-64-style letter realization), which turns the Part-III cyclic
patterns into Part-I pattern-gate discharges at those worlds."

This file is the WELD LAW LAYER of that front.  It turns strike 123's
lattice-level cyclic patterns into world-level pattern-gate discharges
through ONE transport law:

## Part I — THE LETTER-CONJUGATION TRANSPORT LAW (world level)

`isKrylovCyclic_of_letter_conjugation`: at ANY world, ANY Hodge data,
ANY weight `p`, a Krylov certificate whose Hodge-fiber operator
CONJUGATES through a coordinate atlas `e : fiber ≃ M` to a letter
`L : M →ₗ[ℚ] M` with seed `a` — the single `L`-orbit of `a` spanning
`M` — IS cyclic: `C.IsKrylovCyclic`.  The orbit conjugates step by step
(`e (C.hodgeOrbit n) = L^[n] a` by induction along the certificate's own
commuting square), and the span transports back through the inverse
atlas.  One engine, every weight, every world.

## Part II — THE RANK-ONE EMPTY-WORD CERTIFICATE (the hyperplane weights)

`emptyWordCertificate` + `emptyWordCertificate_cyclic`: at ANY
rank-one fiber (a coordinate atlas `e : fiber ≃ₗ[ℚ] ℚ`), the EMPTY
correspondence word with ANY genuine algebraic seed reading `1` in the
atlas is a cyclic certificate — the orbit is `seed, 0, 0, …` and spans
the fiber.  This discharges EVERY hyperplane weight of a
higher-dimensional world (the `H^{2p} = ℚ·h^p` weights) with NO
geometry beyond the atlas and the seed.

## Part III — THE QUADRIC MIDDLE-WEIGHT WELD (every even dimension `2m`)

`quadric_middle_swap_certificate`: at ANY world with the middle weight
`m` fiber identified with the ruling lattice `RulingCycle`, a realized
correspondence word whose operator conjugates to the RULING-SWAP
LETTER `A ↦ B, B ↦ A` with an algebraic ruling seed reading `[A]` —
strike 123's `span_rulingSwapOrbit_eq_top` (the swap orbit spans the
WHOLE ruling lattice, at every even dimension) lands through the
transport law: the certificate EXISTS and IS cyclic at the world's
middle weight.

## Part IV — THE CUBIC MIDDLE-WEIGHT WELD TWIN (dimension 4)

The ℚ-copy of the plane-swap letter `h² ↦ [P], [P] ↦ h²`
(`planeSwapLetterQ`, seed `planeSeedQ = h²`), its orbit spanning the
whole ℚ-middle lattice (`span_planeSwapOrbitQ_eq_top` — the same
unimodular computation as strike 123's ℤ-lattice), and
`cubic_middle_swap_certificate`: the same weld at the `H⁴` middle
weight of a cubic-fourfold world.

## Part V — THE FULL-WORLD CLOSURE ASSEMBLIES (the plug-in interfaces)

`quadric_world_pattern_closure`: at ANY world, ANY Hodge data, ANY
`m`: rank-one atlases with algebraic seeds at every live weight
`p ≤ 2m`, `p ≠ m`; the middle swap-letter weld at weight `m`; honestly
dead fibers above `2m` — BOTH conjecture forms close at the world
through the dimension ladder × the universal conditional bridge.

`cubic_world_pattern_closure`: the same assembly at the cubic
fourfold's own shape — dimension `4`, middle weight `2`.

## Honesty ledger

* The theorems are GATED conditional closures in the campaign's frozen
  plug-in style (Routes 3 and 4 are gated exactly the same way): the
  coordinate atlases, the realized letter conjugations, the algebraic
  seeds, and the dead fibers are hypotheses; the theorems claim exactly
  the gate scope.
* The CONTENT is the weld: strike 123's lattice-level span theorems are
  now consumed as world-level certificate discharges — every remaining
  obligation of the genuine quadric/cubic world construction (the
  F1+F2+F3 carrier cascade at dimension ≥ 2, the named next front) is
  EXACTLY the plug-in interface of Part V, nothing more.
* No `sorry`, no new axioms, no `native_decide`; the GitHub CI lane
  `gst-realization-weld.yml` owns the kernel check.
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTQuadricPrimitiveRulingGeometry
open GSTHigherDimensionalStressTest

namespace GSTRealizationWeld

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}

/-! ## §1 THE LETTER-CONJUGATION TRANSPORT LAW (world level) -/

/-- **THE LETTER-CONJUGATION TRANSPORT LAW.**  At ANY smooth projective
complex world, ANY Hodge data on it, ANY weight `p`: a Krylov
certificate whose Hodge-fiber operator conjugates through a coordinate
atlas `e` to a letter `L` with seed `a` — the single `L`-orbit of `a`
spanning the model space `M` — IS cyclic.  The Hodge orbit conjugates
step by step along the certificate's own commuting square, and the
spanning combination transports back through the inverse atlas. -/
theorem isKrylovCyclic_of_letter_conjugation
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (e : ClassicalHodgeFiber V H p ≃ₗ[ℚ] M)
    (L : M →ₗ[ℚ] M) (a : M)
    (hconj : ∀ α : ClassicalHodgeFiber V H p,
      e (C.hodgeOperator α) = L (e α))
    (hseed : e C.seed = a)
    (hspan : Submodule.span ℚ
      (Set.range fun n : ℕ => (L)^[n] a) = ⊤) :
    C.IsKrylovCyclic := by
  -- The orbit conjugation: the certificate's Hodge orbit is the
  -- letter orbit, read through the atlas.
  have horb : ∀ n : ℕ, e (C.hodgeOrbit n) = (L)^[n] a := by
    intro n
    induction n with
    | zero => exact hseed
    | succ n ih =>
        change e (C.hodgeOperator (C.hodgeOrbit n)) = (L)^[n + 1] a
        rw [hconj, ih, Function.iterate_succ_apply']
  -- The spanning combination transports back through the atlas.
  show Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
  apply top_unique
  intro x _
  have hxs : e x ∈ Submodule.span ℚ
      (Set.range fun n : ℕ => (L)^[n] a) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  have hce : ∑ d ∈ c.support, c d • (L)^[d] a = e x := hc
  refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, ?_⟩
  have hgoal : ∑ d ∈ c.support, c d • C.hodgeOrbit d = x := by
    calc ∑ d ∈ c.support, c d • C.hodgeOrbit d
        = ∑ d ∈ c.support, c d • e.symm ((L)^[d] a) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← e.symm_apply_apply (C.hodgeOrbit d), ← horb d]
      _ = e.symm (∑ d ∈ c.support, c d • (L)^[d] a) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun d _ => by
            rw [LinearEquiv.map_smul]
      _ = e.symm (e x) := by rw [hce]
      _ = x := e.symm_apply_apply x
  exact hgoal

/-! ## §2 THE RANK-ONE EMPTY-WORD CERTIFICATE (the hyperplane weights) -/

/-- **THE EMPTY-WORD CERTIFICATE.**  The empty correspondence word
(the zero operator) with ANY genuine algebraic seed is a Krylov
certificate: the zero operator trivially preserves the rational Hodge
subspace, and the seed's class is Hodge by hypothesis. -/
noncomputable def emptyWordCertificate
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) (Z₀ : codimensionCycles V.X p)
    (hZ₀ : H.cycleClass p Z₀ ∈
      rationalHodgeSubspace (H.hodgeBigrading p)) :
    RealizedCorrespondenceKrylovCertificate V H p where
  word := []
  word_hodge := by
    intro alpha
    have hzero :
        (realizedWordPair
          ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator
          = 0 := rfl
    rw [hzero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  seedCycle := Z₀
  seed_hodge := hZ₀

/-- **THE RANK-ONE CYCLICITY.**  At ANY rank-one fiber with a
coordinate atlas `e : fiber ≃ₗ[ℚ] ℚ`, the empty-word certificate with
a seed reading `1` in the atlas is CYCLIC: the orbit is `seed, 0, 0,
…` and spans the fiber.  This discharges every hyperplane weight of a
higher-dimensional world through the atlas and the seed alone. -/
theorem emptyWordCertificate_cyclic
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) (Z₀ : codimensionCycles V.X p)
    (hZ₀ : H.cycleClass p Z₀ ∈
      rationalHodgeSubspace (H.hodgeBigrading p))
    (e : ClassicalHodgeFiber V H p ≃ₗ[ℚ] ℚ)
    (hseed : e (emptyWordCertificate V H p Z₀ hZ₀).seed = (1 : ℚ)) :
    (emptyWordCertificate V H p Z₀ hZ₀).IsKrylovCyclic := by
  have hconj : ∀ α : ClassicalHodgeFiber V H p,
      e ((emptyWordCertificate V H p Z₀ hZ₀).hodgeOperator α)
        = (0 : ℚ →ₗ[ℚ] ℚ) (e α) := by
    intro α
    have h1 : (emptyWordCertificate V H p Z₀ hZ₀).hodgeOperator α
        = 0 := rfl
    rw [h1, LinearEquiv.map_zero, LinearMap.zero_apply]
  have hspan : Submodule.span ℚ
      (Set.range fun n : ℕ =>
        ((0 : ℚ →ₗ[ℚ] ℚ))^[n] (1 : ℚ)) = ⊤ := by
    apply top_unique
    intro x _
    have hone : ((0 : ℚ →ₗ[ℚ] ℚ))^[0] (1 : ℚ) ∈
        Submodule.span ℚ
          (Set.range fun n : ℕ => ((0 : ℚ →ₗ[ℚ] ℚ))^[n] (1 : ℚ)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hx1 : x = x • ((0 : ℚ →ₗ[ℚ] ℚ))^[0] (1 : ℚ) := by
      rw [Function.iterate_zero_apply, smul_eq_mul, mul_one]
    rw [hx1]
    exact Submodule.smul_mem _ x hone
  exact isKrylovCyclic_of_letter_conjugation
    (emptyWordCertificate V H p Z₀ hZ₀) e (0 : ℚ →ₗ[ℚ] ℚ)
    (1 : ℚ) hconj hseed hspan

/-! ## §3 THE QUADRIC MIDDLE-WEIGHT WELD (every even dimension `2m`) -/

/-- **THE QUADRIC MIDDLE-WEIGHT WELD.**  At ANY world, ANY Hodge data,
ANY `m`: a middle-weight coordinate atlas `e : fiber ≃ RulingCycle`, a
realized correspondence word whose operator conjugates to the
RULING-SWAP LETTER with an algebraic ruling seed reading `[A]` —
strike 123's lattice span (`span_rulingSwapOrbit_eq_top`: the swap
orbit spans the WHOLE ruling lattice at every even dimension) lands
through the transport law: the cyclic certificate EXISTS at the
world's middle weight. -/
theorem quadric_middle_swap_certificate
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (m : ℕ)
    (e : ClassicalHodgeFiber V H m ≃ₗ[ℚ] RulingCycle)
    (W : RealizedCorrespondenceWord V H m)
    (W_hodge : ∀ α : ClassicalHodgeFiber V H m,
      (realizedWordPair W).cohomologyOperator α.1 ∈
        rationalHodgeSubspace (H.hodgeBigrading m))
    (Z₀ : codimensionCycles V.X m)
    (hZ₀ : H.cycleClass m Z₀ ∈
      rationalHodgeSubspace (H.hodgeBigrading m))
    (hconj : ∀ α : ClassicalHodgeFiber V H m,
      e ⟨(realizedWordPair W).cohomologyOperator α.1, W_hodge α⟩
        = rulingSwapLetter (e α))
    (hseed : e ⟨H.cycleClass m Z₀, hZ₀⟩ = rulingA) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H m,
      C.IsKrylovCyclic :=
  ⟨⟨W, W_hodge, Z₀, hZ₀⟩,
    isKrylovCyclic_of_letter_conjugation ⟨W, W_hodge, Z₀, hZ₀⟩ e
      rulingSwapLetter rulingA hconj hseed
      span_rulingSwapOrbit_eq_top⟩

/-! ## §4 THE CUBIC ℚ PLANE-SWAP LETTER TWIN (dimension 4) -/

/-- The ℚ-copy of the plane-swap correspondence letter on the cubic
fourfold middle lattice: `h² ↦ [P]`, `[P] ↦ h²`. -/
def planeSwapLetterQ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  (LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)

theorem planeSwapLetterQ_apply (u : ℚ × ℚ) :
    planeSwapLetterQ u = (u.2, u.1) := rfl

/-- The genuine algebraic hyperplane-squared seed `h²` (the certified
cubic file's own seed, in ℚ coordinates). -/
def planeSeedQ : ℚ × ℚ := ((1 : ℚ), (0 : ℚ))

/-- The single-fold middle orbit under the ℚ plane-swap letter. -/
def planeSwapOrbitQ (n : ℕ) : ℚ × ℚ :=
  (planeSwapLetterQ)^[n] planeSeedQ

theorem planeSwapOrbitQ_zero : planeSwapOrbitQ 0 = planeSeedQ := rfl

theorem planeSwapOrbitQ_one :
    planeSwapOrbitQ 1 = planeSwapLetterQ planeSeedQ := rfl

theorem planeSwapLetterQ_sq (u : ℚ × ℚ) :
    planeSwapLetterQ (planeSwapLetterQ u) = u := by
  rw [planeSwapLetterQ_apply, planeSwapLetterQ_apply] <;>
    exact Prod.ext rfl rfl

/-- **THE PERIOD-2 RECEIPT.**  The ℚ middle orbit returns to the seed
at slot 2: the orbit alternates the two native cycles `h², [P], h²,
[P], …`. -/
theorem planeSwapOrbitQ_two : planeSwapOrbitQ 2 = planeSeedQ := by
  have h : planeSwapOrbitQ 2 =
      planeSwapLetterQ (planeSwapLetterQ planeSeedQ) := rfl
  rw [h]
  exact planeSwapLetterQ_sq planeSeedQ

/-- **THE KRYLOV CYCLIC PATTERN AT THE CUBIC FOURFOLD MIDDLE WEIGHT,
ℚ COORDINATES.**  The single ℚ plane-swap-letter orbit of the genuine
hyperplane-squared seed spans the WHOLE ℚ middle lattice — the same
unimodular computation as strike 123's ℤ-lattice
(`span_planeSwapOrbit_eq_top`), in the ℚ coordinates the world-level
atlas supplies. -/
theorem span_planeSwapOrbitQ_eq_top :
    Submodule.span ℚ (Set.range planeSwapOrbitQ) = ⊤ := by
  apply top_unique
  intro x _
  have hmem0 : planeSwapOrbitQ 0 ∈
      Submodule.span ℚ (Set.range planeSwapOrbitQ) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hmem1 : planeSwapOrbitQ 1 ∈
      Submodule.span ℚ (Set.range planeSwapOrbitQ) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hcomb : x = x.1 • planeSwapOrbitQ 0
      + x.2 • planeSwapOrbitQ 1 := by
    have h0 : planeSwapOrbitQ 0 = ((1 : ℚ), (0 : ℚ)) := rfl
    have h1 : planeSwapOrbitQ 1 = ((0 : ℚ), (1 : ℚ)) := by
      rw [planeSwapOrbitQ_one, planeSwapLetterQ_apply]
      rfl
    rw [h0, h1]
    simp only [Prod.smul_mk, Prod.add_def]
    ext <;> simp
  rw [hcomb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1)

/-- **THE CUBIC MIDDLE-WEIGHT WELD TWIN.**  At ANY world, ANY Hodge
data: a middle-weight (weight 2) atlas `e : fiber ≃ ℚ × ℚ`, a realized
correspondence word whose operator conjugates to the ℚ PLANE-SWAP
LETTER with an algebraic seed reading `h²` — the ℚ lattice span above
lands through the transport law: the cyclic certificate EXISTS at the
world's `H⁴` middle weight. -/
theorem cubic_middle_swap_certificate
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (e : ClassicalHodgeFiber V H 2 ≃ₗ[ℚ] (ℚ × ℚ))
    (W : RealizedCorrespondenceWord V H 2)
    (W_hodge : ∀ α : ClassicalHodgeFiber V H 2,
      (realizedWordPair W).cohomologyOperator α.1 ∈
        rationalHodgeSubspace (H.hodgeBigrading 2))
    (Z₀ : codimensionCycles V.X 2)
    (hZ₀ : H.cycleClass 2 Z₀ ∈
      rationalHodgeSubspace (H.hodgeBigrading 2))
    (hconj : ∀ α : ClassicalHodgeFiber V H 2,
      e ⟨(realizedWordPair W).cohomologyOperator α.1, W_hodge α⟩
        = planeSwapLetterQ (e α))
    (hseed : e ⟨H.cycleClass 2 Z₀, hZ₀⟩ = planeSeedQ) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H 2,
      C.IsKrylovCyclic :=
  ⟨⟨W, W_hodge, Z₀, hZ₀⟩,
    isKrylovCyclic_of_letter_conjugation ⟨W, W_hodge, Z₀, hZ₀⟩ e
      planeSwapLetterQ planeSeedQ hconj hseed
      span_planeSwapOrbitQ_eq_top⟩

/-! ## §5 THE FULL-WORLD CLOSURE ASSEMBLIES (the plug-in interfaces) -/

/-- **THE QUADRIC-WORLD CLOSURE — THE PLUG-IN INTERFACE, EVERY EVEN
DIMENSION `2m`.**  At ANY world, ANY Hodge data, ANY `m`: rank-one
atlases with algebraic seeds reading `1` at every live weight
`p ≤ 2m` other than the middle; the middle swap-letter weld at weight
`m`; honestly dead fibers above `2m` — BOTH conjecture forms close at
the world.  The genuine quadric world construction (the F1+F2+F3
carrier cascade) discharges EXACTLY these gates, and the conjecture
lands through the dimension ladder × the universal conditional
bridge. -/
theorem quadric_world_pattern_closure
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (m : ℕ)
    (hrank1 : ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      ∃ (e : ClassicalHodgeFiber V H p ≃ₗ[ℚ] ℚ)
        (Z : codimensionCycles V.X p)
        (hZ : H.cycleClass p Z ∈
          rationalHodgeSubspace (H.hodgeBigrading p)),
        e ⟨H.cycleClass p Z, hZ⟩ = (1 : ℚ))
    (hmiddle : ∃ (e : ClassicalHodgeFiber V H m ≃ₗ[ℚ] RulingCycle)
        (W : RealizedCorrespondenceWord V H m)
        (W_hodge : ∀ α : ClassicalHodgeFiber V H m,
          (realizedWordPair W).cohomologyOperator α.1 ∈
            rationalHodgeSubspace (H.hodgeBigrading m))
        (Z : codimensionCycles V.X m)
        (hZ : H.cycleClass m Z ∈
          rationalHodgeSubspace (H.hodgeBigrading m)),
        (∀ α : ClassicalHodgeFiber V H m,
          e ⟨(realizedWordPair W).cohomologyOperator α.1, W_hodge α⟩
            = rulingSwapLetter (e α)) ∧
          e ⟨H.cycleClass m Z, hZ⟩ = rulingA)
    (hdead : ∀ p : ℕ, 2 * m < p →
      Subsingleton (ClassicalHodgeFiber V H p)) :
    EveryHodgeClassIsRationalAlgebraic H ∧
      EveryHodgeClassIsFiniteRationalCombination H := by
  have hcerts : ∀ p : ℕ, p ≤ 2 * m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
        C.IsKrylovCyclic := by
    intro p hp
    by_cases hpm : p = m
    · rw [hpm]
      rcases hmiddle with ⟨e, W, W_hodge, Z, hZ, hconj, hseed⟩
      exact quadric_middle_swap_certificate V H m e W W_hodge Z hZ
        hconj hseed
    · rcases hrank1 p hp hpm with ⟨e, Z, hZ, he⟩
      exact ⟨emptyWordCertificate V H p Z hZ,
        emptyWordCertificate_cyclic V H p Z hZ e he⟩
  exact dimension_d_pattern_closure V H (2 * m) hcerts hdead

/-- **THE CUBIC-WORLD CLOSURE — THE PLUG-IN INTERFACE, DIMENSION 4.**
At ANY world, ANY Hodge data: rank-one atlases with algebraic seeds
reading `1` at the four hyperplane weights `p ∈ {0, 1, 3, 4}`; the
ℚ plane-swap-letter weld at the `H⁴` middle weight `2`; honestly dead
fibers above `4` — BOTH conjecture forms close at the world.  The
genuine cubic fourfold world construction discharges EXACTLY these
gates. -/
theorem cubic_world_pattern_closure
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (hrank1 : ∀ p : ℕ, p ≤ 4 → p ≠ 2 →
      ∃ (e : ClassicalHodgeFiber V H p ≃ₗ[ℚ] ℚ)
        (Z : codimensionCycles V.X p)
        (hZ : H.cycleClass p Z ∈
          rationalHodgeSubspace (H.hodgeBigrading p)),
        e ⟨H.cycleClass p Z, hZ⟩ = (1 : ℚ))
    (hmiddle : ∃ (e : ClassicalHodgeFiber V H 2 ≃ₗ[ℚ] (ℚ × ℚ))
        (W : RealizedCorrespondenceWord V H 2)
        (W_hodge : ∀ α : ClassicalHodgeFiber V H 2,
          (realizedWordPair W).cohomologyOperator α.1 ∈
            rationalHodgeSubspace (H.hodgeBigrading 2))
        (Z : codimensionCycles V.X 2)
        (hZ : H.cycleClass 2 Z ∈
          rationalHodgeSubspace (H.hodgeBigrading 2)),
        (∀ α : ClassicalHodgeFiber V H 2,
          e ⟨(realizedWordPair W).cohomologyOperator α.1, W_hodge α⟩
            = planeSwapLetterQ (e α)) ∧
          e ⟨H.cycleClass 2 Z, hZ⟩ = planeSeedQ)
    (hdead : ∀ p : ℕ, 4 < p →
      Subsingleton (ClassicalHodgeFiber V H p)) :
    EveryHodgeClassIsRationalAlgebraic H ∧
      EveryHodgeClassIsFiniteRationalCombination H := by
  have hcerts : ∀ p : ℕ, p ≤ 4 →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
        C.IsKrylovCyclic := by
    intro p hp
    rcases p with _ | _ | _ | _ | _ | p
    · obtain ⟨e, Z, hZ, he⟩ := hrank1 0 hp (by omega)
      exact ⟨emptyWordCertificate V H 0 Z hZ,
        emptyWordCertificate_cyclic V H 0 Z hZ e he⟩
    · obtain ⟨e, Z, hZ, he⟩ := hrank1 1 hp (by omega)
      exact ⟨emptyWordCertificate V H 1 Z hZ,
        emptyWordCertificate_cyclic V H 1 Z hZ e he⟩
    · rcases hmiddle with ⟨e, W, W_hodge, Z, hZ, hconj, hseed⟩
      exact cubic_middle_swap_certificate V H e W W_hodge Z hZ hconj
        hseed
    · obtain ⟨e, Z, hZ, he⟩ := hrank1 3 hp (by omega)
      exact ⟨emptyWordCertificate V H 3 Z hZ,
        emptyWordCertificate_cyclic V H 3 Z hZ e he⟩
    · obtain ⟨e, Z, hZ, he⟩ := hrank1 4 hp (by omega)
      exact ⟨emptyWordCertificate V H 4 Z hZ,
        emptyWordCertificate_cyclic V H 4 Z hZ e he⟩
    · exact absurd hp (by omega)
  exact dimension_d_pattern_closure V H 4 hcerts hdead

/-! ## §6 Receipts -/

#check GSTRealizationWeld.isKrylovCyclic_of_letter_conjugation
#check GSTRealizationWeld.emptyWordCertificate
#check GSTRealizationWeld.emptyWordCertificate_cyclic
#check GSTRealizationWeld.quadric_middle_swap_certificate
#check GSTRealizationWeld.planeSwapLetterQ
#check GSTRealizationWeld.planeSwapOrbitQ
#check GSTRealizationWeld.planeSwapOrbitQ_two
#check GSTRealizationWeld.span_planeSwapOrbitQ_eq_top
#check GSTRealizationWeld.cubic_middle_swap_certificate
#check GSTRealizationWeld.quadric_world_pattern_closure
#check GSTRealizationWeld.cubic_world_pattern_closure

#print axioms GSTRealizationWeld.isKrylovCyclic_of_letter_conjugation
#print axioms GSTRealizationWeld.emptyWordCertificate_cyclic
#print axioms GSTRealizationWeld.quadric_middle_swap_certificate
#print axioms GSTRealizationWeld.span_planeSwapOrbitQ_eq_top
#print axioms GSTRealizationWeld.cubic_middle_swap_certificate
#print axioms GSTRealizationWeld.quadric_world_pattern_closure
#print axioms GSTRealizationWeld.cubic_world_pattern_closure

end GSTRealizationWeld

end -- noncomputable section

/-
PORT NOTES (the commander's CI-repair map):

* (RW-1) The transport law is a three-component weld: the orbit
  conjugation (induction along `hodgeOrbit`'s own commuting square,
  `change` on the succ branch — the KrylovFinale `nativeOrbit` green
  pattern), the `Finsupp.mem_span_range_iff_exists_finsupp`
  decomposition (the GENERAL-index Finsupp version —
  `Submodule.mem_span_range_iff_exists_fun` at this pin is
  `[Fintype ι]`-bound, useless at `ι = ℕ`; the Finsupp sum shape is
  bridged into the Finset spelling by two defeq `have`s), and the
  inverse-atlas transport (`LinearEquiv.map_sum` /
  `LinearEquiv.map_smul` (green at
  GSTFiniteLineCycleCorrespondenceOperators.lean:274) /
  `symm_apply_apply`; if `LinearEquiv.map_sum` seams, the generic
  `map_sum` of the `LinearMapClass` family is the fallback).
* (RW-1b) The opens are NOT transitive through the stress test's
  import chain: `codimensionCycles` lives in
  `GSTGeometricRealizationStage2D`, `realizedWordPair` and
  `RealizedCorrespondenceWord` in
  `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra`, and
  `RulingCycle` in `GSTQuadricPrimitiveRulingGeometry` — all three
  opened here directly. `Submodule.mem_top` at this pin takes `x`
  IMPLICIT (the corpus's `(e x)` application was the run-1 seam).
  The run-1 pair-membership mismatches were cascade phantoms of the
  poisoned autoImplicit binders — the pair form is the corpus's own
  green shape (KrylovFinale's `seed`).
* (RW-2) The empty word's zero-operator bridge: `realizedWordPair [] =
  CycleClassOperatorPair.zero` is consumed by `rfl` (the match's first
  branch, projection-reduced).  If the iota reduction seams at CI, the
  fallback is `by simp only [realizedWordPair]` before the rewrite.
  The empty certificate's `hodgeOperator α = 0` fiber-zero bridge is
  likewise `rfl` (subtype zero, proof-irrelevant component).
* (RW-3) The middle welds pass strike 123's span theorems
  (`span_rulingSwapOrbit_eq_top`, and the ℚ twin proven here) as the
  transport law's `hspan` — `rulingSwapOrbit n` is DEFEQ to
  `fun n => rulingSwapLetter^[n] rulingA` (the definition IS the
  iterate), so the application is a defeq argument pass.
* (RW-4) The closure assemblies mirror the stress test's
  `fourfold_pattern_closure` dispatch shape (`rcases p` per weight,
  `absurd hp (by omega)` on the dead cases) and the
  `dimension_d_pattern_closure` consumption is verbatim Part I of
  strike 123.
* (RW-5) The two-status law: this file is a claim of the corpus
  exactly when the realization-weld lane's ladders run green at the
  pushed SHA.
-/
