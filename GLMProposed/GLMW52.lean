/-
GLMW5-2.lean — GLM-PROPOSED, unchecked (worker W5-2, Wave 5: the genuine cycle class).

GLM-PROPOSED unchecked. §A is Mathlib-only. §B is typed against the repository's actual
definitions (`GSTCanonicalGenuineFamily.lean`, `GSTClassicalHodgeGeometricCycleClassSpine.lean`,
`GSTClassicalHodgeStage2GSemanticRigidity.lean`, `GSTG0CArbitraryWorld.lean`,
`GSTPositiveDimensionalLiveCoreKit.lean`, `GSTFinitePointHodgeData.lean`, `GSTHodgeProofScope.lean`)
plus Mathlib. Checking requires the pinned Lean/Mathlib toolchain, which this worker was not
permitted to run. Every declaration below is GLM-PROPOSED: none is a statement of the owner. The
file contains no proof placeholder, no kernel-bridging tactic, no native decision procedure, no new
postulate, no changed target, no image-defined target and no renamed completeness premise. The
target `GSTHypothesis (canonicalGenuineFamilyOf inp)` is not redefined or restated.

REPAIR (session 037, W08; CI errors of run for job `verify-glm-proposed-repo`, GLMW52.log):
(1) `AbstractSpineLaws` is a `Prop`-valued structure, so it cannot carry the data field
    `principalCutPair : ∀ p, GradedPair cl p (p+1)` (CI: "field must be a proof").  Laws 3–4 are now
    the existential statement `∃ T : GradedPair .., T.cycleOperator = succ p` and law 5 the
    existential statement about such a native pair; this is the same proposition as before (the
    pair of law 3 was only ever used through laws 4 and 5).  Every theorem statement is unchanged.
(2) `Submodule.mem_bot` takes its element explicitly; the range argument now goes through
    `LinearMap.mem_range`.
(3) `exists_extension_of_kernel_stable` is generalised to two codomains (`Hp`, `Hq`), which its two
    graded uses require; `Submodule.liftQ_apply` replaced by `rfl`.
(4) `LinearMap.range_projection` does not exist; the Mathlib name is `Submodule.range_projection`.
    The last bullet of `exists_hodgePreserving_principalCutPair` now introduces the Hodge
    hypothesis (`intro alpha _`).
(5) The forbidden heartbeat-limit option line is removed; in §B the datum is passed EXPLICITLY to
    `noOrbitLawForZeroCycleClass` (the `_` left `?H` unassigned and forced the unifier to unfold
    `RationalSingularCohomology`, the deterministic `whnf` timeout at 4 000 000 heartbeats).

THE ABSTRACT FACT. The five laws of `GeometricCycleClassSpine`
(`GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92`), read as abstract laws on a family of
ℚ-linear maps `cl p : C p →ₗ[ℚ] H p`, are satisfied by the zero map (`zeroCycleClassMap`), whose
range is `⊥` at every weight (`range_zeroCycleClassMap`). Hence the laws force no nonzero class at
any weight. The exact content of the laws is `abstractSpineLaws_iff`: every class of `cl p` lies in
the weight-`p` Hodge fibre; the kernel of `cl p` is stable under every abstract pushforward (law 2);
the kernel of `cl p` is stable under the abstract successor (laws 3 + 4). Law 5 is a constraint on
the existentially quantified cohomological operator only and is free once law 1 holds at the next
weight (`exists_hodgePreserving_principalCutPair`).

§B exhibits a record `degenerateInputs : ClassicalG0Inputs` whose cycle-class field is zero and
whose spine field is `zeroCycleClassSpine`, and shows that the target fails at that record.
-/
import Mathlib
import GSTCanonicalGenuineFamily
import GSTClassicalHodgeGeometricCycleClassSpine
import GSTG0CArbitraryWorld
import GSTPositiveDimensionalLiveCoreKit
import GSTFinitePointHodgeData
import GSTHodgeProofScope
import GSTDegenerateFamilyRefutation

/-! ## §A Abstract spine laws on a linear map (Mathlib only) -/

namespace GLMW5_2

variable {End : Type*} {C H : ℕ → Type*}
  [∀ p, AddCommGroup (C p)] [∀ p, Module ℚ (C p)]
  [∀ p, AddCommGroup (H p)] [∀ p, Module ℚ (H p)]

/-- Abstract graded cycle/cohomology operator pair — the shape of
`GradedCycleClassOperatorPair` (`GSTClassicalHodgeCrossWeightNativePropagation.lean:46-58`). -/
structure GradedPair (cl : ∀ p, C p →ₗ[ℚ] H p) (p q : ℕ) where
  cycleOperator : C p →ₗ[ℚ] C q
  cohomologyOperator : H p →ₗ[ℚ] H q
  cycleClass_natural : ∀ Z : C p, cl q (cycleOperator Z) = cohomologyOperator (cl p Z)

/-- The five spine laws, read as abstract laws on the linear maps `cl p`.  `Hodge p` is the
abstract weight-`p` Hodge fibre, `push e p` the abstract pushforward along an endomorphism `e`,
`succ p` the abstract principal-cut successor.  Field by field this is
`GeometricCycleClassSpine` with the geometric carriers replaced by vector spaces; law 2 is the
unpacked form of `GeometricPushforwardNaturality` (its cohomological operator is a field of a
structure, hence existentially quantified).  `GradedPair` is data, so in this `Prop`-valued
structure the pair of laws 3–4 and the pair of law 5 are quantified existentially; the
proposition is the one expressed by the five laws of `GeometricCycleClassSpine`. -/
structure AbstractSpineLaws (cl : ∀ p, C p →ₗ[ℚ] H p) (Hodge : ∀ p, Submodule ℚ (H p))
    (push : End → ∀ p, C p →ₗ[ℚ] C p) (succ : ∀ p, C p →ₗ[ℚ] C (p + 1)) : Prop where
  /-- Law 1: algebraic ⇒ Hodge. -/
  algebraic_is_hodge : ∀ (p : ℕ) (Z : C p), cl p Z ∈ Hodge p
  /-- Law 2: pushforward naturality (the operator is existential). -/
  pushforward_naturality :
    ∀ (p : ℕ) (e : End), ∃ P : H p →ₗ[ℚ] H p, ∀ Z : C p, cl p (push e p Z) = P (cl p Z)
  /-- Laws 3 + 4: a graded pair exists whose native side is the successor. -/
  principalCutPair : ∀ p : ℕ, ∃ T : GradedPair cl p (p + 1), T.cycleOperator = succ p
  /-- Law 5: such a native pair exists whose cohomological side preserves the Hodge fibres. -/
  principalCut_hodge :
    ∀ p : ℕ, ∃ T : GradedPair cl p (p + 1), T.cycleOperator = succ p ∧
      ∀ (alpha : H p), alpha ∈ Hodge p → T.cohomologyOperator alpha ∈ Hodge (p + 1)

/-- The zero cycle-class map. -/
def zeroCycleClassMap : ∀ p, C p →ₗ[ℚ] H p := fun _ => 0

theorem zeroCycleClassMap_apply (p : ℕ) (Z : C p) :
    zeroCycleClassMap (C := C) (H := H) p Z = 0 := rfl

theorem range_zeroCycleClassMap (p : ℕ) :
    LinearMap.range (zeroCycleClassMap (C := C) (H := H) p) = ⊥ :=
  LinearMap.range_zero

/-- **THE ZERO MAP SATISFIES ALL FIVE LAWS** — the abstract twin of
`zeroCycleClassSpine` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`), with no
geometric carrier.  Every law holds for every `Hodge`, every `push`, every `succ`. -/
theorem zeroCycleClassMap_satisfies_spine_laws (Hodge : ∀ p, Submodule ℚ (H p))
    (push : End → ∀ p, C p →ₗ[ℚ] C p) (succ : ∀ p, C p →ₗ[ℚ] C (p + 1)) :
    AbstractSpineLaws (zeroCycleClassMap (C := C) (H := H)) Hodge push succ where
  algebraic_is_hodge := fun p Z => Submodule.zero_mem _
  pushforward_naturality := fun p e => ⟨0, fun Z => rfl⟩
  principalCutPair := fun p => ⟨⟨succ p, 0, fun Z => rfl⟩, rfl⟩
  principalCut_hodge :=
    fun p => ⟨⟨succ p, 0, fun Z => rfl⟩, rfl, fun alpha _ => Submodule.zero_mem _⟩

/-- The abstract degenerate-input refutation: at a weight with a nonzero Hodge fibre, the
range of the zero map does not contain the fibre, although all five laws hold. -/
theorem not_hodge_le_range_zeroCycleClassMap {Hodge : ∀ p, Submodule ℚ (H p)} {p : ℕ}
    (h : Hodge p ≠ ⊥) :
    ¬ Hodge p ≤ LinearMap.range (zeroCycleClassMap (C := C) (H := H) p) := by
  intro hle
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨Z, hZ⟩ := LinearMap.mem_range.mp (hle hb)
  exact hb0 (hZ.symm.trans (zeroCycleClassMap_apply p Z))

/-- Kernel-stable extension: a linear map `ψ` vanishing on `ker f` factors through `f` on the
range of `f`, and that factor extends to the whole ambient space (vector spaces over `ℚ`).
The codomain `Hq` of `ψ` may differ from the codomain `Hp` of `f` (the graded uses need this). -/
theorem exists_extension_of_kernel_stable {Cp Hp Hq : Type*} [AddCommGroup Cp] [Module ℚ Cp]
    [AddCommGroup Hp] [Module ℚ Hp] [AddCommGroup Hq] [Module ℚ Hq] (f : Cp →ₗ[ℚ] Hp)
    (ψ : Cp →ₗ[ℚ] Hq)
    (hψ : ∀ Z, f Z = 0 → ψ Z = 0) :
    ∃ P : Hp →ₗ[ℚ] Hq, ∀ Z, ψ Z = P (f Z) := by
  have hk : LinearMap.ker f ≤ LinearMap.ker ψ := fun Z hZ => hψ Z hZ
  let φ : LinearMap.range f →ₗ[ℚ] Hq :=
    LinearMap.comp ((LinearMap.ker f).liftQ ψ hk) (LinearMap.quotKerEquivRange f).symm.toLinearMap
  have hφ : ∀ Z : Cp, φ ⟨f Z, LinearMap.mem_range_self f Z⟩ = ψ Z := by
    intro Z
    show (LinearMap.ker f).liftQ ψ hk
        ((LinearMap.quotKerEquivRange f).symm.toLinearMap ⟨f Z, LinearMap.mem_range_self f Z⟩) = ψ Z
    rw [LinearEquiv.coe_toLinearMap, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨P, hP⟩ := LinearMap.exists_extend φ
  refine ⟨P, fun Z => ?_⟩
  calc ψ Z = φ ⟨f Z, LinearMap.mem_range_self f Z⟩ := (hφ Z).symm
    _ = P ((LinearMap.range f).subtype ⟨f Z, LinearMap.mem_range_self f Z⟩) :=
      (LinearMap.congr_fun hP ⟨f Z, LinearMap.mem_range_self f Z⟩).symm
    _ = P (f Z) := rfl

/-- **LAW 2 IS EXACTLY KERNEL STABILITY.**  A naturality square for an abstract pushforward
exists iff the kernel of `cl p` is stable under that pushforward.  The repository's twin for
the geometric pushforward is `geometricPushforwardNaturality_nonempty_iff_kernelStable`
(`GSTClassicalHodgeGeometricSpineKernelReduction.lean:152-155`). -/
theorem pushforward_naturality_iff_kernelStable (cl : ∀ p, C p →ₗ[ℚ] H p) (p : ℕ)
    (A : C p →ₗ[ℚ] C p) :
    (∃ P : H p →ₗ[ℚ] H p, ∀ Z : C p, cl p (A Z) = P (cl p Z)) ↔
      ∀ Z : C p, cl p Z = 0 → cl p (A Z) = 0 := by
  constructor
  · rintro ⟨P, hP⟩ Z hZ
    rw [hP Z, hZ, map_zero]
  · intro hK
    obtain ⟨P, hP⟩ := exists_extension_of_kernel_stable (cl p) (LinearMap.comp (cl p) A)
      (fun Z hZ => by rw [LinearMap.comp_apply]; exact hK Z hZ)
    exact ⟨P, fun Z => hP Z⟩

/-- **LAWS 3 + 4 ARE EXACTLY GRADED KERNEL STABILITY.**  A graded pair with native side `S`
exists iff the kernel of `cl p` is stable under `S`.  Repository twin:
`principalCutPair_nonempty_iff_kernelStable`
(`GSTClassicalHodgeGeometricSpineKernelReduction.lean:216-220`). -/
theorem principalCutPair_iff_kernelStable (cl : ∀ p, C p →ₗ[ℚ] H p) (p : ℕ)
    (S : C p →ₗ[ℚ] C (p + 1)) :
    (∃ T : GradedPair cl p (p + 1), T.cycleOperator = S) ↔
      ∀ Z : C p, cl p Z = 0 → cl (p + 1) (S Z) = 0 := by
  constructor
  · rintro ⟨T, hT⟩ Z hZ
    rw [← hT, T.cycleClass_natural Z, hZ, map_zero]
  · intro hK
    obtain ⟨P, hP⟩ := exists_extension_of_kernel_stable (cl p)
      (LinearMap.comp (cl (p + 1)) S) (fun Z hZ => by rw [LinearMap.comp_apply]; exact hK Z hZ)
    exact ⟨⟨S, P, fun Z => hP Z⟩, rfl⟩

/-- **LAW 5 IS FREE UNDER LAW 1 AT THE NEXT WEIGHT.**  Composing any naturality operator with a
linear projection onto `range (cl p)` produces a graded pair whose cohomological operator sends
ALL of `H p` — not only the Hodge fibre — into `range (cl (p + 1))`, hence into `Hodge (p + 1)`
as soon as law 1 holds at weight `p + 1`.  So law 5 constrains only the choice of the existentially
quantified operator, never `cl` itself. -/
theorem exists_hodgePreserving_principalCutPair (cl : ∀ p, C p →ₗ[ℚ] H p)
    (Hodge : ∀ p, Submodule ℚ (H p)) (p : ℕ) (S : C p →ₗ[ℚ] C (p + 1))
    (h1 : ∀ W : C (p + 1), cl (p + 1) W ∈ Hodge (p + 1))
    (hS : ∀ Z : C p, cl p Z = 0 → cl (p + 1) (S Z) = 0) :
    ∃ T : GradedPair cl p (p + 1), T.cycleOperator = S ∧
      ∀ alpha : H p, T.cohomologyOperator alpha ∈ Hodge (p + 1) := by
  obtain ⟨P, hP⟩ := exists_extension_of_kernel_stable (cl p)
    (LinearMap.comp (cl (p + 1)) S) (fun Z hZ => by rw [LinearMap.comp_apply]; exact hS Z hZ)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range (cl p))
  have hproj_left : ∀ Z : C p,
      (LinearMap.range (cl p)).projection Q hQ (cl p Z) = cl p Z := fun Z =>
    Submodule.projection_apply_of_mem_left hQ (LinearMap.mem_range_self (cl p) Z)
  have hproj_mem : ∀ alpha : H p,
      (LinearMap.range (cl p)).projection Q hQ alpha ∈ LinearMap.range (cl p) := by
    intro alpha
    have hmem := LinearMap.mem_range_self ((LinearMap.range (cl p)).projection Q hQ) alpha
    rwa [Submodule.range_projection hQ] at hmem
  refine ⟨⟨S, LinearMap.comp P ((LinearMap.range (cl p)).projection Q hQ), ?_⟩, rfl, ?_⟩
  · intro Z
    rw [LinearMap.comp_apply, hproj_left Z]
    exact hP Z
  · intro alpha
    -- The goal is `GradedPair.cohomologyOperator ⟨S, P ∘ₗ proj, _⟩ alpha ∈ Hodge (p + 1)`; the
    -- projection of an explicit constructor reduces definitionally, which `show` exposes.
    show (P ∘ₗ (LinearMap.range (cl p)).projection Q hQ) alpha ∈ Hodge (p + 1)
    obtain ⟨Z, hZ⟩ := LinearMap.mem_range.mp (hproj_mem alpha)
    have hPZ : P (cl p Z) = cl (p + 1) (S Z) := (hP Z).symm
    rw [LinearMap.comp_apply, ← hZ, hPZ]
    exact h1 (S Z)

theorem abstractSpineLaws_of (cl : ∀ p, C p →ₗ[ℚ] H p) (Hodge : ∀ p, Submodule ℚ (H p))
    (push : End → ∀ p, C p →ₗ[ℚ] C p) (succ : ∀ p, C p →ₗ[ℚ] C (p + 1))
    (h1 : ∀ (p : ℕ) (Z : C p), cl p Z ∈ Hodge p)
    (h2 : ∀ (p : ℕ) (e : End) (Z : C p), cl p Z = 0 → cl p (push e p Z) = 0)
    (h3 : ∀ (p : ℕ) (Z : C p), cl p Z = 0 → cl (p + 1) (succ p Z) = 0) :
    AbstractSpineLaws cl Hodge push succ := by
  have hpair : ∀ p : ℕ, ∃ T : GradedPair cl p (p + 1), T.cycleOperator = succ p ∧
      ∀ alpha : H p, T.cohomologyOperator alpha ∈ Hodge (p + 1) :=
    fun p => exists_hodgePreserving_principalCutPair cl Hodge p (succ p)
      (fun W => h1 (p + 1) W) (h3 p)
  choose T hTn hTh using hpair
  exact ⟨h1,
    fun p e => (pushforward_naturality_iff_kernelStable cl p (push e p)).mpr (h2 p e),
    fun p => ⟨T p, hTn p⟩,
    fun p => ⟨T p, hTn p, fun alpha _ => hTh p alpha⟩⟩

/-- **WHAT THE FIVE LAWS PIN DOWN.**  The five spine laws hold for `cl` iff: every class is
Hodge (law 1); `ker (cl p)` is stable under every abstract pushforward (law 2); and `ker (cl p)`
is stable under the abstract successor (laws 3 + 4).  Law 5 adds nothing about `cl`.  In
particular nothing here says that `cl p` is nonzero on any cycle, injective, surjective onto the
Hodge fibre, multiplicative, or compatible with a cup product. -/
theorem abstractSpineLaws_iff (cl : ∀ p, C p →ₗ[ℚ] H p) (Hodge : ∀ p, Submodule ℚ (H p))
    (push : End → ∀ p, C p →ₗ[ℚ] C p) (succ : ∀ p, C p →ₗ[ℚ] C (p + 1)) :
    AbstractSpineLaws cl Hodge push succ ↔
      (∀ (p : ℕ) (Z : C p), cl p Z ∈ Hodge p) ∧
      (∀ (p : ℕ) (e : End) (Z : C p), cl p Z = 0 → cl p (push e p Z) = 0) ∧
      (∀ (p : ℕ) (Z : C p), cl p Z = 0 → cl (p + 1) (succ p Z) = 0) := by
  constructor
  · intro L
    refine ⟨L.algebraic_is_hodge, ?_, ?_⟩
    · intro p e
      exact (pushforward_naturality_iff_kernelStable cl p (push e p)).mp
        (L.pushforward_naturality p e)
    · intro p
      obtain ⟨T, hT⟩ := L.principalCutPair p
      exact (principalCutPair_iff_kernelStable cl p (succ p)).mp ⟨T, hT⟩
  · rintro ⟨h1, h2, h3⟩
    exact abstractSpineLaws_of cl Hodge push succ h1 h2 h3

end GLMW5_2

/-! ## §B The degenerate input record (typed against the repository; GLM-PROPOSED) -/

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTProjectivePointsGate
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTG0CArbitraryWorld
open GSTPositiveDimensionalLiveCoreKit
open GSTFinitePointHodgeData
open GSTHodgeSingleHypothesisConditional GSTHodgeProofSpine
open GSTCanonicalGenuineFamily

namespace GLMW5_2

/-- **THE DEGENERATE RECORD.**  Honest analytification (G0-A, unconditional), the stash
bigrading at every weight (`stashBigrading`, the `(⊤, ⊥, …, ⊥)` bigrading), the zero
cycle-class map, and the zero spine.  It is a term of `ClassicalG0Inputs`: the type of the input
record does not exclude it. -/
noncomputable def degenerateDatum (V : SmoothProjectiveComplexScheme) :
    HodgeBigradedBettiData V :=
  canonicalGenuineHodgeDataOf g0A_analytification_unconditional
    (fun V p =>
      stashBigrading (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (fun _ _ => 0) V

noncomputable def degenerateInputs : ClassicalG0Inputs where
  analytification := g0A_analytification_unconditional
  hodgeBigrading := fun V p =>
    stashBigrading (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)) (2 * p)
  cycleClass := fun _ _ => 0
  spine := fun V => zeroCycleClassSpine (degenerateDatum V)

/-- The canonical family of `degenerateInputs` is its own zero-cycle-class erasure
(definitional; the same reduction as `GSTDegenerateFamilyRefutation.zeroCycleClassData_degenerateFamily`). -/
theorem zeroCycleClassData_degenerateInputs (V : SmoothProjectiveComplexScheme) :
    zeroCycleClassData (canonicalGenuineFamilyOf degenerateInputs V) =
      canonicalGenuineFamilyOf degenerateInputs V := rfl

/-- **THE TARGET FAILS AT THE DEGENERATE RECORD.**  At every world whose honest analytification
is nonempty, the weight-`0` orbit law fails for `degenerateInputs`: the weight-`0` rational Hodge
fibre is all of `H⁰` for any Hodge data (`rationalHodgeSubspace_eq_top_of_degree_zero`), the
fundamental component class is nonzero (`arbitraryFundamentalClass_ne_zero`), and the zero
cycle-class map has no nonzero class in its range (`noOrbitLawForZeroCycleClass`).  The datum is
passed to every step EXPLICITLY so that no type has to be inferred through a metavariable. -/
theorem not_GSTHypothesis_degenerateInputs (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ GSTHypothesis (canonicalGenuineFamilyOf degenerateInputs) := by
  intro h
  have hlaw : NativeGSTSingleFoldOrbitLaw V
      (zeroCycleClassData (canonicalGenuineFamilyOf degenerateInputs V)) := by
    rw [zeroCycleClassData_degenerateInputs]
    exact h V
  -- Degree-zero membership is the owner's generic law, applied with a VARIABLE Hodge datum
  -- (on the concrete analytification term `Submodule.mem_top` cannot synthesise the
  -- `Module ℚ` instance).  The element's type is definitionally
  -- `RationalSingularCohomology (canonicalGenuineFamilyOf degenerateInputs V).analytification 0`.
  have ha : arbitraryFundamentalClass V (g0A_analytification_unconditional V) ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf degenerateInputs V).hodgeBigrading 0) :=
    GSTDegenerateFamilyRefutation.mem_rationalHodgeSubspace_of_degree_zero
      (canonicalGenuineFamilyOf degenerateInputs V)
      (arbitraryFundamentalClass V (g0A_analytification_unconditional V))
  exact noOrbitLawForZeroCycleClass (canonicalGenuineFamilyOf degenerateInputs V) 0
    (arbitraryFundamentalClass V (g0A_analytification_unconditional V)) ha
    (arbitraryFundamentalClass_ne_zero V (g0A_analytification_unconditional V) hne) hlaw

/-- **THE RECORD TYPE DOES NOT CARRY THE TARGET.**  If some world has a nonempty honest
analytification, then the target is not a theorem about the type `ClassicalG0Inputs`: it holds
at most for those records whose cycle-class field is the genuine fundamental-class map, and
"genuine" is not expressed by the type of the record. -/
theorem not_forall_inputs_GSTHypothesis
    (h : ∃ V : SmoothProjectiveComplexScheme,
      Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ ∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp) := by
  obtain ⟨V, hne⟩ := h
  intro hall
  exact not_GSTHypothesis_degenerateInputs V hne (hall degenerateInputs)

end GLMW5_2

end -- noncomputable section
