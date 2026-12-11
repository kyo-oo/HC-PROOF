import Mathlib
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTClassicalHodgeFiberedCosmology
import GSTHodgeSingleHypothesisOrbitCore
import GSTHypothesisBBHSAssembler
import GSTComponentCohomologyZero
import GSTG0GateDischargeGAGA
import GSTProjectivePointsGate
import GSTProjectiveHodgeBigrading
import GSTAmbientWeightZeroAugmentation
import GSTCanonicalGenuineFamily

/-!
# WAVE 15 — LANE 15-a: THE POINT-WORLD ORBIT LAW

**The campaign's first honest positive-degree singular-cohomology computation.**

The empty-chart law (wave 4) closed every world with no complex points.  The
next world in the hierarchy is the POINT WORLD — `projectiveWorld 0`, the
packaged `ℙ⁰_ℂ = Spec ℂ` — whose honest analytification is a one-point space.
This lane computes, unconditionally, the honest classical vanishing

  H^k(pt; ℚ) = 0    for every k ≥ 1

for the corpus's pinned rational singular cohomology of any analytification
whose space is subsingleton and nonempty — the alternating-face parity
computation, over pinned seams only (`SSet.ιChainComplex_d`,
`ChainComplex.linearYonedaObj_d`, `SSet.chainComplex_hom_ext`, the
`isColimitChainComplexXCofan` coproduct descent, and the empty-chart quotient
transport `ShortComplex.moduleCatHomologyIso`).

**The mathematics (every step a green seam):**

* §0 the unique-simplex machine: at a subsingleton nonempty space every
  singular simplex set is a singleton;
* §1 the alternating face-sum scalar `altFaceSum k = ∑ i : Fin (k+1), (-1)^i`
  and its parity: `altFaceSum (2*j) = 1`, `altFaceSum (2*j+1) = 0`;
* §2 the boundary of the chosen generator: `∂ (gen_{n+1}) = altFaceSum (n+1) •
  gen_n` — every face of the unique simplex is the unique simplex, and the
  signed face sum collapses to the scalar sum (`Finset.sum_smul`);
* §3 the dual differential at arbitrary degree (the pinned
  `ChainComplex.linearYonedaObj_d`, the corpus's `dual_eval` pattern lifted
  off degree zero), the general-index form, and the two parity-split value
  formulas;
* §4 the cochain generator extensionality (the `chainComplex_hom_ext` +
  `ModuleCat.hom_injective` + `LinearMap.ext_ring` cascade of the pinned
  `precomp_zero_of_generator` pattern) and the prescribed-value cochain lift
  (the `isColimitChainComplexXCofan` coproduct descent, with the `fac`
  receipt);
* §5 **THE ENGINE**: `Subsingleton (RationalSingularCohomology A n)` for
  every `n ≥ 1` at a subsingleton nonempty analytification — the parity
  dance: at odd degrees a cochain killed by the outgoing differential reads
  `altFaceSum (n+1) = 1` times its generator-value, hence is zero by the
  generator extensionality; at even degrees the incoming differential hits
  every difference of kernel classes (the prescribed-value lift at the
  `prev` degree) — and the empty-chart quotient transport converts either
  into the subsingletonity of the homology object;
* §6 the point world: `projectiveConeSpace 0` is a singleton (any two
  nonzero vectors of `ℂ¹` lie on a common `ℂ*`-line), so `projectiveWorld 0`'s
  complex points are a singleton (the wave-8 points gate) — and nonempty;
* §7 **THE ROWS**: every rational Hodge fiber of EVERY Hodge datum on the
  point world is dead at every positive weight; the positive weights of the
  orbit law close unconditionally for every datum; weight 0 closes by the
  wave-11 augmentation row; hence **the FULL native GST single-fold orbit law
  at the point world**, in three forms: every datum satisfying the wave-11
  genuine-augmentation premises at the point world; the wave-11 constructed
  `ambientZeroChartDatum 0` (FULLY UNCONDITIONAL — the first fully-closed
  nonempty world of the corpus); and the canonical genuine family of any
  classical input record satisfying the wave-11 premises at the point world.

**No placeholder gap, no new axiom, no assumed capacity condition, and no
gate under a new name.**  The positive-weight rows assume NOTHING about the
datum's cycle-class map, bigrading fields or spine: the vanishing is pure
honest homological algebra of the one-point space.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open Simplicial
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTHypothesisBBHSAssembler
open GSTComponentCohomologyZero
open GSTG0GateDischargeGAGA
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading
open GSTAmbientWeightZeroAugmentation
open GSTCanonicalGenuineFamily

namespace GSTPointWorldOrbitLaw

variable {V : SmoothProjectiveComplexScheme}

/-! ## §0 The unique-simplex machine of a subsingleton nonempty space -/

/-- The singular simplex sets of a subsingleton space are subsingletons: two
simplices read through the pinned `TopCat.toSSetObjEquiv` as continuous maps
into the space, and maps into a subsingleton space agree pointwise. -/
theorem subsingleton_simplices (A : AnalytificationData V)
    (hsub : Subsingleton ↥A.space) (n : ℕ) :
    Subsingleton ((TopCat.toSSet.obj A.space) _⦋n⦌) := by
  constructor
  intro σ τ
  have he : (TopCat.toSSetObjEquiv A.space (Opposite.op (SimplexCategory.mk n))) σ
      = (TopCat.toSSetObjEquiv A.space (Opposite.op (SimplexCategory.mk n))) τ := by
    refine ContinuousMap.ext_iff.mpr fun t => ?_
    exact Subsingleton.elim _ _
  exact (TopCat.toSSetObjEquiv A.space (Opposite.op (SimplexCategory.mk n))).injective he

/-- The chosen singular simplex: the constant map at the chosen point (the
corpus's `tetraSimplex` anonymous-constructor pattern, at an abstract
degree). -/
noncomputable def chosenSimplex (A : AnalytificationData V)
    (hne : Nonempty ↥A.space) (n : ℕ) :
    (TopCat.toSSet.obj A.space) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv A.space (Opposite.op (SimplexCategory.mk n))).symm
    ⟨fun _ => (Classical.choice hne : ↥A.space), continuous_const⟩

/-! ## §1 The alternating face-sum scalar and its parity -/

/-- The alternating face-sum: the total sign scalar of the boundary of the
degree-`(k+1)` generator, `altFaceSum k = ∑ i : Fin (k+1), (-1 : ℤ) ^ i`. -/
def altFaceSum (k : ℕ) : ℤ := ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ)

theorem altFaceSum_succ (k : ℕ) :
    altFaceSum (k + 1) = altFaceSum k + (-1 : ℤ) ^ ((k + 1 : ℕ)) := by
  unfold altFaceSum
  rw [Fin.sum_univ_castSucc, Fin.val_last]
  refine congrArg (fun t : ℤ => t + (-1 : ℤ) ^ ((k + 1 : ℕ))) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_castSucc]

theorem neg_one_pow_two_mul (k : ℕ) : (-1 : ℤ) ^ ((2 * k : ℕ)) = 1 := by
  have h2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [pow_mul, h2, one_pow]

theorem altFaceSum_even (k : ℕ) : altFaceSum (2 * k) = 1 := by
  induction k with
  | zero =>
      unfold altFaceSum
      rw [Fin.sum_univ_one]
      rfl
  | succ k ih =>
      have h1 : (-1 : ℤ) ^ ((2 * k + 1 : ℕ)) = -1 := by
        rw [pow_succ, neg_one_pow_two_mul k]
        norm_num
      have h2 : (-1 : ℤ) ^ ((2 * k + 2 : ℕ)) = 1 := by
        rw [pow_succ, pow_succ, neg_one_pow_two_mul k]
        ring
      have hstep : altFaceSum (2 * (k + 1)) = altFaceSum (2 * k + 2) := by
        rw [show 2 * (k + 1) = 2 * k + 2 from by omega]
      rw [hstep, altFaceSum_succ (2 * k + 1), altFaceSum_succ (2 * k), ih, h1, h2]
      ring

theorem altFaceSum_odd (k : ℕ) : altFaceSum (2 * k + 1) = 0 := by
  have h1 : (-1 : ℤ) ^ ((2 * k + 1 : ℕ)) = -1 := by
    rw [pow_succ, neg_one_pow_two_mul k]
    norm_num
  rw [altFaceSum_succ (2 * k), altFaceSum_even k, h1]
  ring

/-! ## §2 The boundary of the chosen generator -/

/-- The chosen generator injection of the degree-`n` rational chain group. -/
noncomputable def uniqueChainGen (A : AnalytificationData V)
    (hne : Nonempty ↥A.space) (n : ℕ) :
    ModuleCat.of ℚ ℚ ⟶ (rationalSingularChains A).X n :=
  (TopCat.toSSet.obj A.space).ιChainComplex (chosenSimplex A hne n)

/-- **THE BOUNDARY COLLAPSE.**  The boundary of the chosen degree-`(n+1)`
generator is the alternating face-sum multiple of the chosen degree-`n`
generator: every face of the unique simplex is the unique simplex, and the
signed face sum collapses to the scalar sum (`Finset.sum_smul`). -/
theorem uniqueChainGen_d (A : AnalytificationData V)
    (hsub : Subsingleton ↥A.space) (hne : Nonempty ↥A.space) (n : ℕ) :
    uniqueChainGen A hne (n + 1) ≫ (rationalSingularChains A).d (n + 1) n
      = (altFaceSum (n + 1)) • uniqueChainGen A hne n := by
  haveI hss : Subsingleton ((TopCat.toSSet.obj A.space) _⦋n⦌) :=
    subsingleton_simplices A hsub n
  have hgen := (TopCat.toSSet.obj A.space).ιChainComplex_d (ModuleCat.of ℚ ℚ)
    (chosenSimplex A hne (n + 1))
  unfold uniqueChainGen
  show ((TopCat.toSSet.obj A.space).ιChainComplex (chosenSimplex A hne (n + 1))) ≫
      (((TopCat.toSSet.obj A.space).chainComplex (ModuleCat.of ℚ ℚ)).d (n + 1) n)
    = (altFaceSum (n + 1)) • uniqueChainGen A hne n
  rw [hgen]
  -- WAVE-20 (run-19 error at :202): the have's left sum needs its hom-type
  -- pinned by an ascription — ιChainComplex's coefficient object is
  -- otherwise a metavariable and the Preadditive ℤ-smul instance synthesis
  -- on the hom-type stalls; the ascription also drives the right-hand side.
  have hlhs : (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (TopCat.toSSet.obj A.space).ιChainComplex
        ((TopCat.toSSet.obj A.space).δ i (chosenSimplex A hne (n + 1)))
      : ModuleCat.of ℚ ℚ ⟶
        ((TopCat.toSSet.obj A.space).chainComplex (ModuleCat.of ℚ ℚ)).X n)
      = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (TopCat.toSSet.obj A.space).ιChainComplex (chosenSimplex A hne n) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subsingleton.elim
      ((TopCat.toSSet.obj A.space).δ i (chosenSimplex A hne (n + 1)))
      (chosenSimplex A hne n)]
  rw [hlhs, ← Finset.sum_smul, altFaceSum]

/-- The element-level form of the boundary collapse. -/
theorem uniqueChainGen_d_element (A : AnalytificationData V)
    (hsub : Subsingleton ↥A.space) (hne : Nonempty ↥A.space) (n : ℕ) :
    (rationalSingularChains A).d (n + 1) n
        ((uniqueChainGen A hne (n + 1)).hom (1 : ℚ))
      = (altFaceSum (n + 1)) • (uniqueChainGen A hne n).hom (1 : ℚ) := by
  have h := congrArg
    (fun (u : ModuleCat.of ℚ ℚ ⟶ (rationalSingularChains A).X n) => u.hom (1 : ℚ))
    (uniqueChainGen_d A hsub hne n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply] at h
  exact h

/-! ## §3 The dual differential at arbitrary degree -/

/-- The pinned `ChainComplex.linearYonedaObj_d` at an arbitrary adjacent
degree pair (the corpus's `cochains_d_zero_one` pattern, lifted off degree
zero). -/
theorem cochains_d_succ (A : AnalytificationData V) (m : ℕ) :
    (rationalSingularCochains A).d m (m + 1) =
      ModuleCat.ofHom (Linear.leftComp ℚ (ModuleCat.of ℚ ℚ)
        ((rationalSingularChains A).d (m + 1) m)) := by
  unfold rationalSingularCochains
  exact ChainComplex.linearYonedaObj_d (rationalSingularChains A) ℚ
    (ModuleCat.of ℚ ℚ) m (m + 1)

/-- The adjunction-style evaluation at an arbitrary adjacent degree (the
corpus's `dual_eval` pattern, lifted off degree zero). -/
theorem dual_eval_gen (A : AnalytificationData V) (m : ℕ)
    (φ : (rationalSingularCochains A).X m)
    (z : (rationalSingularChains A).X (m + 1)) :
    ((rationalSingularCochains A).d m (m + 1) φ).hom z =
      φ.hom ((rationalSingularChains A).d (m + 1) m z) := by
  rw [cochains_d_succ A m]
  simp only [ModuleCat.ofHom_apply, Linear.leftComp_apply]
  rfl

/-- The general-index form of the pinned dual-differential equation, for the
incoming leg of a short complex whose lower index is a `prev`-term. -/
theorem cochains_d_ij (A : AnalytificationData V) (i j : ℕ)
    (hij : (ComplexShape.up ℕ).Rel i j) :
    (rationalSingularCochains A).d i j =
      ModuleCat.ofHom (Linear.leftComp ℚ (ModuleCat.of ℚ ℚ)
        ((rationalSingularChains A).d j i)) := by
  unfold rationalSingularCochains
  exact ChainComplex.linearYonedaObj_d (rationalSingularChains A) ℚ
    (ModuleCat.of ℚ ℚ) i j

/-- The general-index adjunction-style evaluation. -/
theorem dual_eval_ij (A : AnalytificationData V) (i j : ℕ)
    (hij : (ComplexShape.up ℕ).Rel i j)
    (φ : (rationalSingularCochains A).X i)
    (z : (rationalSingularChains A).X j) :
    ((rationalSingularCochains A).d i j φ).hom z =
      φ.hom ((rationalSingularChains A).d j i z) := by
  rw [cochains_d_ij A i j hij]
  simp only [ModuleCat.ofHom_apply, Linear.leftComp_apply]
  rfl

/-- **THE VALUE FORMULA, ZERO PARITY.**  If `altFaceSum (m + 1) = 0`, the
outgoing dual differential of any degree-`m` cochain reads zero at the
chosen degree-`(m+1)` generator. -/
theorem dual_gen_value_zero (A : AnalytificationData V)
    (hsub : Subsingleton ↥A.space) (hne : Nonempty ↥A.space) (m : ℕ)
    (a : (rationalSingularCochains A).X m)
    (hpar : altFaceSum (m + 1) = 0) :
    ((rationalSingularCochains A).d m (m + 1) a).hom
        ((uniqueChainGen A hne (m + 1)).hom (1 : ℚ)) = 0 := by
  rw [dual_eval_gen, uniqueChainGen_d_element A hsub hne m, hpar, zero_zsmul,
    map_zero]

/-- **THE VALUE FORMULA, ONE PARITY.**  If `altFaceSum (m + 1) = 1`, the
outgoing dual differential of a degree-`m` cochain reads, at the chosen
degree-`(m+1)` generator, exactly the cochain's value at the chosen
degree-`m` generator. -/
theorem dual_gen_value_one (A : AnalytificationData V)
    (hsub : Subsingleton ↥A.space) (hne : Nonempty ↥A.space) (m : ℕ)
    (a : (rationalSingularCochains A).X m)
    (hpar : altFaceSum (m + 1) = 1) :
    ((rationalSingularCochains A).d m (m + 1) a).hom
        ((uniqueChainGen A hne (m + 1)).hom (1 : ℚ))
      = a.hom ((uniqueChainGen A hne m).hom (1 : ℚ)) := by
  rw [dual_eval_gen, uniqueChainGen_d_element A hsub hne m, hpar, one_zsmul]

/-! ## §4 The cochain generator extensionality and the prescribed-value lift -/

/-- The zero cochain's underlying functional is zero (the hom-module zero is
the zero morphism; `ModuleCat.hom_zero`). -/
theorem cochain_zero_value (A : AnalytificationData V) (m : ℕ)
    (w : (rationalSingularChains A).X m) :
    (0 : (rationalSingularCochains A).X m).hom w = 0 := by
  show (0 : (rationalSingularChains A).X m ⟶ ModuleCat.of ℚ ℚ).hom w = 0
  rw [ModuleCat.hom_zero]
  exact LinearMap.zero_apply w

/-- **THE COCHAIN GENERATOR EXTENSIONALITY.**  Two cochains of the same degree
agree as soon as they agree at the chosen generator (the pinned
`chainComplex_hom_ext` + `ModuleCat.hom_injective` + `LinearMap.ext_ring`
cascade, the corpus's `precomp_zero_of_generator` pattern). -/
theorem cochain_eq_of_gen_value (A : AnalytificationData V)
    (hsub : Subsingleton ↥A.space) (hne : Nonempty ↥A.space) (m : ℕ)
    (φ ψ : (rationalSingularCochains A).X m)
    (h : φ.hom ((uniqueChainGen A hne m).hom (1 : ℚ))
      = ψ.hom ((uniqueChainGen A hne m).hom (1 : ℚ))) :
    φ = ψ := by
  haveI hss : Subsingleton ((TopCat.toSSet.obj A.space) _⦋m⦌) :=
    subsingleton_simplices A hsub m
  refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj A.space)
    (R := ModuleCat.of ℚ ℚ) (fun σ => ?_)
  apply ModuleCat.hom_injective
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [Subsingleton.elim σ (chosenSimplex A hne m)]
  exact h

/-- **THE PRESCRIBED-VALUE COCHAIN LIFT.**  The coproduct descent of the
constant scalar leg family: a cochain of degree `m` reading the prescribed
scalar at every generator (the `isColimitChainComplexXCofan` universal
property — the coproduct `desc` with the `fac` receipt). -/
noncomputable def scalarCochain (A : AnalytificationData V) (m : ℕ) (c : ℚ) :
    (rationalSingularChains A).X m ⟶ ModuleCat.of ℚ ℚ :=
  ((TopCat.toSSet.obj A.space).isColimitChainComplexXCofan (ModuleCat.of ℚ ℚ) m).desc
    (CategoryTheory.Limits.Cofan.mk (ModuleCat.of ℚ ℚ)
      (fun _ : (TopCat.toSSet.obj A.space) _⦋m⦌ => c • 𝟙 (ModuleCat.of ℚ ℚ)))

theorem scalarCochain_value (A : AnalytificationData V) (m : ℕ) (c : ℚ)
    (σ : (TopCat.toSSet.obj A.space) _⦋m⦌) :
    ((TopCat.toSSet.obj A.space).ιChainComplex σ ≫ scalarCochain A m c).hom
        (1 : ℚ) = c := by
  have hfac : (TopCat.toSSet.obj A.space).ιChainComplex σ ≫ scalarCochain A m c
      = c • 𝟙 (ModuleCat.of ℚ ℚ) :=
    (TopCat.toSSet.obj A.space).isColimitChainComplexXCofan (ModuleCat.of ℚ ℚ) m |>.fac
      (CategoryTheory.Limits.Cofan.mk (ModuleCat.of ℚ ℚ)
        (fun _ : (TopCat.toSSet.obj A.space) _⦋m⦌ => c • 𝟙 (ModuleCat.of ℚ ℚ))) ⟨σ⟩
  rw [hfac, ModuleCat.hom_smul, ModuleCat.hom_id]
  simp [LinearMap.smul_apply]

/-! ## §5 THE ENGINE: the positive-degree vanishing at a subsingleton space -/

/-- The outgoing leg of the degree-`n` short complex of the dual cochain
complex is the outgoing differential (the pinned short-complex navigation;
the `next` index of the up-ℕ shape is `n+1`). -/
theorem sc_out (A : AnalytificationData V) (n : ℕ) :
    ((rationalSingularCochains A).sc n).g
      = (rationalSingularCochains A).d n ((ComplexShape.up ℕ).next n) := by
  unfold HomologicalComplex.sc HomologicalComplex.shortComplexFunctor
    HomologicalComplex.shortComplexFunctor'
  rw [CochainComplex.next ℕ n]

/-- The incoming leg of the degree-`n` short complex of the dual cochain
complex is the differential from the `prev` index (the pinned navigation;
the `prev` index is kept UNREDUCED — its reduction happens only as the safe
term-level rewrite inside the boundary hypothesis of the engine, where the
type dependence would block it). -/
theorem sc_in (A : AnalytificationData V) (n : ℕ) :
    ((rationalSingularCochains A).sc n).f
      = (rationalSingularCochains A).d ((ComplexShape.up ℕ).prev n) n := by
  unfold HomologicalComplex.sc HomologicalComplex.shortComplexFunctor
    HomologicalComplex.shortComplexFunctor'
  rfl

/-- **THE HONEST POSITIVE-DEGREE VANISHING.**  For every analytification
whose space is subsingleton and nonempty, the honest rational singular
cohomology vanishes in every positive degree: the campaign's first
positive-degree cohomology computation, with no hypothesis on any datum
field.

The proof is the parity dance, in the empty-chart law's quotient transport
(`ShortComplex.moduleCatHomologyIso`):

* odd `n = 2*j+1`: a cochain killed by the outgoing differential reads
  `altFaceSum (n+1) = 1` times its generator-value, hence zero at the
  generator, hence is zero by the cochain generator extensionality — every
  kernel element vanishes, and the empty-chart quotient template applies;
* even `n = 2*j`: the incoming differential hits every difference of kernel
  classes — the prescribed-value lift at the `prev` degree supplies it (the
  boundary instantiated at the `prev` degree, the index equation
  `prev (2*j) + 1 = 2*j` established through the congrArg route over the
  non-reducible `prev` and rewritten INSIDE the boundary hypothesis — the
  safe term-level direction), and the quotient is subsingleton. -/
theorem rationalSingularCohomology_subsingleton_of_subsingleton_space
    (A : AnalytificationData V)
    (hsub : Subsingleton ↥A.space) (hne : Nonempty ↥A.space)
    (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (RationalSingularCohomology A n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  haveI hquot : Subsingleton
      (↥(LinearMap.ker ((rationalSingularCochains A).sc (k + 1)).g.hom) ⧸
        LinearMap.range
          ((rationalSingularCochains A).sc (k + 1)).moduleCatToCycles) := by
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with hmod | hmod
    · -- EVEN DEGREE: k + 1 = 2 * j
      obtain ⟨j, hj⟩ : ∃ j, k + 1 = 2 * j :=
        ⟨(k + 1) / 2, by
          have hdv := Nat.div_add_mod (k + 1) 2
          rw [hmod, add_zero] at hdv
          exact hdv.symm⟩
      rw [hj]
      -- the congrArg route to the prev index equation (prev is NOT reducible)
      have hprev : (ComplexShape.up ℕ).prev (2 * j) = 2 * j - 1 := by
        have hle := CochainComplex.prev_nat_succ (2 * j - 1)
        rw [show (2 * j - 1 + 1 : ℕ) = 2 * j from by omega] at hle
        exact hle
      have hRel : (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev (2 * j))
          (2 * j) :=
        ComplexShape.up_mk ((ComplexShape.up ℕ).prev (2 * j)) (2 * j)
          (by rw [hprev]; omega)
      -- the boundary of the chosen degree-(2*j) generator, instantiated at
      -- the prev degree and index-reduced INSIDE the hypothesis
      have hbd := uniqueChainGen_d_element A hsub hne
        ((ComplexShape.up ℕ).prev (2 * j))
      rw [show (ComplexShape.up ℕ).prev (2 * j) + 1 = 2 * j from by
        rw [hprev]; omega] at hbd
      constructor
      intro x y
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective
        (LinearMap.range ((rationalSingularCochains A).sc (2 * j)).moduleCatToCycles) x
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective
        (LinearMap.range ((rationalSingularCochains A).sc (2 * j)).moduleCatToCycles) y
      -- the prescribed-value lift supplies the difference
      have hwv : (((rationalSingularCochains A).sc (2 * j)).f
          (scalarCochain A ((ComplexShape.up ℕ).prev (2 * j))
            (a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
              - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))))).hom
          ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
          = a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
            - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ)) := by
        rw [sc_in A (2 * j)]
        -- WAVE-20 (run-19 error at :437): after the sc_in rewrite the goal's
        -- `d`-application still carries the sc-projection implicit object
        -- args; `sc` is a plain def, so rw's sub-default matching cannot
        -- unfold them and `dual_eval_ij` (typed at the plain `X` projections)
        -- never fired.  Restate the goal at the plain-`d` spelling — the
        -- sc_in equation holds by defeq — aligning the instance args.
        show ((rationalSingularCochains A).d ((ComplexShape.up ℕ).prev (2 * j)) (2 * j)
            (scalarCochain A ((ComplexShape.up ℕ).prev (2 * j))
              (a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
                - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))))).hom
            ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
          = a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
            - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
        rw [dual_eval_ij A ((ComplexShape.up ℕ).prev (2 * j)) (2 * j) hRel
          (scalarCochain A ((ComplexShape.up ℕ).prev (2 * j))
            (a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
              - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))))
          ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))]
        rw [hbd, altFaceSum_even j, one_zsmul]
        have hsc := scalarCochain_value A ((ComplexShape.up ℕ).prev (2 * j))
          (a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
            - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ)))
          (chosenSimplex A hne ((ComplexShape.up ℕ).prev (2 * j)))
        rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hsc
        exact hsc
      -- the difference of the two kernel classes lies in the boundary range
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine LinearMap.mem_range.mpr
        ⟨scalarCochain A ((ComplexShape.up ℕ).prev (2 * j))
          (a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
            - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))), ?_⟩
      apply Subtype.ext
      rw [show ((a - b) : ↥(LinearMap.ker
            ((rationalSingularCochains A).sc (2 * j)).g.hom)).1
          = a.1 - b.1 from rfl]
      show ((rationalSingularCochains A).sc (2 * j)).f.hom
          (scalarCochain A ((ComplexShape.up ℕ).prev (2 * j))
            (a.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))
              - b.1.hom ((uniqueChainGen A hne (2 * j)).hom (1 : ℚ))))
          = a.1 - b.1
      refine cochain_eq_of_gen_value A hsub hne (2 * j) _ (a.1 - b.1) ?_
      -- WAVE-20 (run-19 error at :465): the goal's `(a.1 - b.1).hom` is
      -- elaborated at the bundled cochain module's subtraction instance,
      -- which `ModuleCat.hom_sub` (typed at the hom-type instance) cannot
      -- see at rw's matching transparency.  The refined goal is rfl-defeq
      -- to `hwv` (hom_sub and sub_apply are rfl), and `exact` unifies at
      -- default transparency — the corpus's run-18 doctrine.
      exact hwv
    · -- ODD DEGREE: k + 1 = 2 * j + 1
      obtain ⟨j, hj⟩ : ∃ j, k + 1 = 2 * j + 1 :=
        ⟨(k + 1) / 2, by
          have hdv := Nat.div_add_mod (k + 1) 2
          rw [hmod] at hdv
          omega⟩
      rw [hj]
      have hpar1 : altFaceSum (2 * j + 2) = 1 := by
        rw [show 2 * j + 2 = 2 * (j + 1) from by omega, altFaceSum_even (j + 1)]
      -- every kernel element is zero
      have hker : ∀ x : ↥(LinearMap.ker
          ((rationalSingularCochains A).sc (2 * j + 1)).g.hom), x.1 = 0 := by
        intro x
        have hgx : ((rationalSingularCochains A).d (2 * j + 1)
            ((ComplexShape.up ℕ).next (2 * j + 1))).hom x.1 = 0 :=
          LinearMap.mem_ker.mp x.2
        rw [show ((ComplexShape.up ℕ).next (2 * j + 1) = 2 * j + 2) from
          (CochainComplex.next ℕ (2 * j + 1)).trans (by omega)] at hgx
        have hval : x.1.hom ((uniqueChainGen A hne (2 * j + 1)).hom (1 : ℚ))
            = 0 := by
          have h1 := dual_gen_value_one A hsub hne (2 * j + 1) x.1 hpar1
          have hz0 : (0 : (rationalSingularCochains A).X (2 * j + 2)).hom
              ((uniqueChainGen A hne (2 * j + 2)).hom (1 : ℚ)) = 0 :=
            cochain_zero_value A (2 * j + 2)
              ((uniqueChainGen A hne (2 * j + 2)).hom (1 : ℚ))
          calc x.1.hom ((uniqueChainGen A hne (2 * j + 1)).hom (1 : ℚ))
              = ((rationalSingularCochains A).d (2 * j + 1) (2 * j + 2) x.1).hom
                  ((uniqueChainGen A hne (2 * j + 2)).hom (1 : ℚ)) := h1.symm
            _ = 0 := by
                rw [show (rationalSingularCochains A).d (2 * j + 1) (2 * j + 2) x.1
                    = 0 from hgx]
                exact hz0
        exact cochain_eq_of_gen_value A hsub hne (2 * j + 1) x.1 0
          (by rw [hval, cochain_zero_value])
      -- the kernel is trivial, so the quotient is trivially subsingleton
      constructor
      intro x y
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective
        (LinearMap.range ((rationalSingularCochains A).sc (2 * j + 1)).moduleCatToCycles) x
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective
        (LinearMap.range ((rationalSingularCochains A).sc (2 * j + 1)).moduleCatToCycles) y
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hab : a - b = 0 := by
        apply Subtype.ext
        -- WAVE-20 (run-19 error at :511): the goal is `↑(a - b) = ↑0`;
        -- the subtype subtraction does not distribute syntactically, so
        -- `hker a` had no `↑a` to hit.  Distribute the coe by the
        -- rfl-lemma (the EVEN branch's own pattern at :456) BEFORE the
        -- kernel rewrites.
        rw [show ((a - b) : ↥(LinearMap.ker
            ((rationalSingularCochains A).sc (2 * j + 1)).g.hom)).1
            = a.1 - b.1 from rfl]
        rw [hker a, hker b, sub_self]
      rw [hab]
      exact Submodule.zero_mem _
  -- the empty-chart homology transport (verbatim template)
  let e := ((rationalSingularCochains A).sc (k + 1)).moduleCatHomologyIso.toLinearEquiv
  refine ⟨fun a b => ?_⟩
  have key : e a = e b := hquot.elim (e a) (e b)
  exact (e.symm_apply_apply a).symm.trans ((congrArg e.symm key).trans
    (e.symm_apply_apply b))

/-! ## §6 The point world: the one-point cone quotient -/

/-- The homogeneous-line quotient of the punctured one-dimensional cone is
a singleton: any two nonzero vectors of `ℂ¹` lie on a common `ℂ*`-line. -/
theorem projectiveConeSpace_zero_subsingleton :
    Subsingleton (projectiveConeSpace 0) := by
  constructor
  intro x y
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  have ha0 : a.val 0 ≠ 0 := fun h => a.property (funext fun i => by
    rw [show i = (0 : Fin 1) from Fin.ext (by have := i.isLt; omega)]
    simpa using h)
  have hb0 : b.val 0 ≠ 0 := fun h => b.property (funext fun i => by
    rw [show i = (0 : Fin 1) from Fin.ext (by have := i.isLt; omega)]
    simpa using h)
  refine ⟨b.val 0 * (a.val 0)⁻¹, mul_ne_zero hb0 (inv_ne_zero ha0), ?_⟩
  funext i
  rw [show i = (0 : Fin 1) from Fin.ext (by have := i.isLt; omega)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc,
    inv_mul_cancel₀ ha0, mul_one]

/-- The point world's complex points form a singleton (the wave-8 points
gate at `n = 0`), and are nonempty. -/
theorem complexPoint_pointWorld_zero_subsingleton :
    Subsingleton (ComplexPoint (projectiveWorld 0)) := by
  haveI hcs : Subsingleton (projectiveConeSpace 0) :=
    projectiveConeSpace_zero_subsingleton
  constructor
  intro x y
  have he : (projectivePointsEquiv 0) x = (projectivePointsEquiv 0) y :=
    Subsingleton.elim _ _
  exact (projectivePointsEquiv 0).injective he

theorem complexPoint_pointWorld_zero_nonempty :
    Nonempty (ComplexPoint (projectiveWorld 0)) := by
  obtain ⟨q⟩ := projectiveConeSpace_nonempty 0
  exact ⟨(projectivePointsEquiv 0).symm q⟩

/-! ## §7 THE ROWS: the point-world orbit law -/

/-- Every analytification of the point world is a subsingleton nonempty
space (through the datum's own `pointsEquiv`). -/
theorem datum_space_subsingleton
    (H : HodgeBigradedBettiData (projectiveWorld 0)) :
    Subsingleton ↥H.analytification.space := by
  haveI hcp : Subsingleton (ComplexPoint (projectiveWorld 0)) :=
    complexPoint_pointWorld_zero_subsingleton
  constructor
  intro x y
  have hx : H.analytification.pointsEquiv
      (H.analytification.pointsEquiv.symm x) = x :=
    H.analytification.pointsEquiv.apply_symm_apply x
  have hy : H.analytification.pointsEquiv
      (H.analytification.pointsEquiv.symm y) = y :=
    H.analytification.pointsEquiv.apply_symm_apply y
  rw [← hx, ← hy]
  exact congrArg _ (Subsingleton.elim _ _)

theorem datum_space_nonempty
    (H : HodgeBigradedBettiData (projectiveWorld 0)) :
    Nonempty ↥H.analytification.space := by
  obtain ⟨x⟩ := complexPoint_pointWorld_zero_nonempty
  exact ⟨H.analytification.pointsEquiv x⟩

/-- **THE DEAD POSITIVE-WEIGHT FIBERS.**  Every rational Hodge fiber of
EVERY Hodge datum on the point world is a subsingleton at every positive
weight — the honest vanishing of the one-point space, with no hypothesis on
any datum field. -/
theorem classicalHodgeFiber_pointWorld_zero_subsingleton
    (H : HodgeBigradedBettiData (projectiveWorld 0)) (p : ℕ) (hp : 1 ≤ p) :
    Subsingleton (ClassicalHodgeFiber (projectiveWorld 0) H p) := by
  haveI hco : Subsingleton
      (RationalSingularCohomology H.analytification (2 * p)) :=
    rationalSingularCohomology_subsingleton_of_subsingleton_space
      H.analytification (datum_space_subsingleton H) (datum_space_nonempty H)
      (2 * p) (by omega)
  exact ⟨fun x y => Subtype.ext (@Subsingleton.elim _ hco x.1 y.1)⟩

/-- **THE POSITIVE-WEIGHT ORBIT ROWS.**  At every positive weight, every
Hodge datum on the point world carries a Krylov-cyclic certificate — the
dead-branch engine of the BBHS assembler. -/
theorem point_world_positive_weight_cyclic
    (H : HodgeBigradedBettiData (projectiveWorld 0)) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld 0) H p,
      C.IsKrylovCyclic :=
  exists_cyclic_certificate_of_subsingleton_fiber
    (classicalHodgeFiber_pointWorld_zero_subsingleton H p hp)

/-- **THE FULL NATIVE GST SINGLE-FOLD ORBIT LAW AT THE POINT WORLD.**  Weight
0 closes by the wave-11 genuine-augmentation row; every positive weight
closes unconditionally by the honest vanishing of the one-point space.  The
first nonempty world of the corpus whose orbit law closes at every weight. -/
theorem native_GST_single_fold_orbit_law_of_point_world
    (H : HodgeBigradedBettiData (projectiveWorld 0))
    (hA : H.analytification = projectiveWorldAnalytification 0)
    (genuine : H.cycleClass 0 = ambientCycleClassZeroAlong hA) :
    NativeGSTSingleFoldOrbitLaw (projectiveWorld 0) H := by
  intro p
  match p with
  | 0 => exact ambient_weight_zero_chart_cyclic 0 H hA genuine
  | (p + 1) =>
      exact point_world_positive_weight_cyclic H (p + 1)
        (Nat.succ_le_succ (Nat.zero_le p))

/-- **THE UNCONDITIONAL INSTANCE.**  The wave-11 constructed zero-chart
datum at the point world satisfies the full orbit law with NO hypothesis —
the first fully-closed nonempty world of the corpus. -/
theorem ambientZeroChartDatum_point_world_orbitLaw :
    NativeGSTSingleFoldOrbitLaw (projectiveWorld 0) (ambientZeroChartDatum 0) := by
  intro p
  match p with
  | 0 => exact ambientZeroChartDatum_cyclic 0
  | (p + 1) =>
      exact point_world_positive_weight_cyclic (ambientZeroChartDatum 0) (p + 1)
        (Nat.succ_le_succ (Nat.zero_le p))

/-- **THE CANONICAL FAMILY ROW.**  Any classical input record whose
analytification and weight-0 class map at the point world are the constructed
genuine ones carries the full orbit law at the point world — the canonical
genuine family's first fully-closed nonempty chart world. -/
theorem canonical_point_world_orbitLaw (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld 0) = projectiveWorldAnalytification 0)
    (hcl : inp.cycleClass (projectiveWorld 0) 0 = ambientCycleClassZeroAlong hA) :
    NativeGSTSingleFoldOrbitLaw (projectiveWorld 0)
      (canonicalGenuineFamilyOf inp (projectiveWorld 0)) := by
  intro p
  match p with
  | 0 => exact canonical_ambient_weight_zero_cyclic 0 inp hA hcl
  | (p + 1) =>
      exact point_world_positive_weight_cyclic
        (canonicalGenuineFamilyOf inp (projectiveWorld 0)) (p + 1)
        (Nat.succ_le_succ (Nat.zero_le p))

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check subsingleton_simplices
#check chosenSimplex
#check altFaceSum
#check altFaceSum_succ
#check altFaceSum_even
#check altFaceSum_odd
#check uniqueChainGen
#check uniqueChainGen_d
#check uniqueChainGen_d_element
#check cochains_d_succ
#check dual_eval_gen
#check cochains_d_ij
#check dual_eval_ij
#check dual_gen_value_zero
#check dual_gen_value_one
#check cochain_zero_value
#check cochain_eq_of_gen_value
#check scalarCochain
#check scalarCochain_value
#check sc_out
#check sc_in
#check rationalSingularCohomology_subsingleton_of_subsingleton_space
#check projectiveConeSpace_zero_subsingleton
#check complexPoint_pointWorld_zero_subsingleton
#check complexPoint_pointWorld_zero_nonempty
#check datum_space_subsingleton
#check datum_space_nonempty
#check classicalHodgeFiber_pointWorld_zero_subsingleton
#check point_world_positive_weight_cyclic
#check native_GST_single_fold_orbit_law_of_point_world
#check ambientZeroChartDatum_point_world_orbitLaw
#check canonical_point_world_orbitLaw

#print axioms subsingleton_simplices
#print axioms chosenSimplex
#print axioms altFaceSum_succ
#print axioms altFaceSum_even
#print axioms altFaceSum_odd
#print axioms uniqueChainGen_d
#print axioms uniqueChainGen_d_element
#print axioms cochains_d_succ
#print axioms dual_eval_gen
#print axioms cochains_d_ij
#print axioms dual_eval_ij
#print axioms dual_gen_value_zero
#print axioms dual_gen_value_one
#print axioms cochain_zero_value
#print axioms cochain_eq_of_gen_value
#print axioms scalarCochain
#print axioms scalarCochain_value
#print axioms sc_out
#print axioms sc_in
#print axioms rationalSingularCohomology_subsingleton_of_subsingleton_space
#print axioms projectiveConeSpace_zero_subsingleton
#print axioms complexPoint_pointWorld_zero_subsingleton
#print axioms complexPoint_pointWorld_zero_nonempty
#print axioms datum_space_subsingleton
#print axioms datum_space_nonempty
#print axioms classicalHodgeFiber_pointWorld_zero_subsingleton
#print axioms point_world_positive_weight_cyclic
#print axioms native_GST_single_fold_orbit_law_of_point_world
#print axioms ambientZeroChartDatum_point_world_orbitLaw
#print axioms canonical_point_world_orbitLaw

end GSTPointWorldOrbitLaw

end -- noncomputable section

/-
MODULE STATUS (Wave 15, lane 15-a — the point-world orbit law).
Every statement is proved unconditionally from pinned Mathlib seams and
CI-green corpus pieces: the wave-4 empty-chart quotient transport, the
wave-8 points gate, the wave-11 augmentation rows.  ZERO placeholder tokens,
ZERO kernel-bridging tactics, ZERO new axioms; expected axiom set for every
#print axioms receipt above: [propext, Classical.choice, Quot.sound].

REGISTRATION NOTE for the push protocol: register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTPointWorldOrbitLaw"` to the roots list
at lakefile.toml) and regenerate the module inventory.

AUDIT-SEAM MAP (the CI repair points, in dependency order):
1. `ContinuousMap.ext_iff` — fallback `ContinuousMap.coe_injective` +
   `funext`; the pinned equiv's codomain is `C(stdSimplex ℝ (Fin (n+1)), X)`.
2. `Fin.val_castSucc` / `Fin.val_last` / `Fin.sum_univ_castSucc` — the
   `altFaceSum_succ` splitting.
3. `zero_zsmul` / `one_zsmul` — the element-level ℤ-scalar eliminations;
   fallback `zero_smul` / `one_smul` if the elaborated instance resolves
   through the scalar-cast family.
4. `ModuleCat.hom_zero` at the element-zero of the cochain hom-module — the
   `show`-reduction at the hom-type is the pinned route.
5. `SSet.chainComplex_hom_ext` at a general degree — the empty-chart §1
   pattern; the `ModuleCat.hom_injective` + `LinearMap.ext_ring` epilogue is
   the `precomp_zero_of_generator` cascade.
6. `IsColimit.fac` — the `isColimitChainComplexXCofan` descent receipt;
   fallback the `Sigma.ι_desc` spelling.
7. `HomologicalComplex.sc`-unfold trio + `CochainComplex.next` /
   `CochainComplex.prev_nat_succ` — the empty-chart/homologyZero navigation;
   `sc_in` closes by `rfl` after the unfold trio; the prev-reduction is
   applied ONLY through the congrArg route (`prev (2*j) + 1 = 2*j`) and the
   term-level rewrite INSIDE the boundary hypothesis.
8. `Quotient.inductionOn₂` — the §6 singleton quotient route; fallback the
   two nested `Quotient.inductionOn`s.
9. The `moduleCatToCycles` element unwrap in §5 EVEN — the `show`-reduction
   through the codRestrict abbrev (`ShortComplex.moduleCatToCycles`).
10. `Submodule.mkQ_surjective` + `Submodule.mkQ_apply` +
    `Submodule.Quotient.eq` — the empty-chart quotient-step pattern.
11. The `ComplexPoint (projectiveWorld 0)` / `ProjectiveSpacePoint 0` defeq
    (the `projectiveWorld_carrier` rfl receipts, wave 9); if the elaborator
    stalls, insert `show ProjectiveSpacePoint 0` coercions.
-/
