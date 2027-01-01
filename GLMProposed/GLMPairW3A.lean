/-
GLMPairW3A.lean — GLM-PROPOSED, unchecked (worker W3-A-build, Wave 3, Pair A).

GLM-PROPOSED unchecked. Typed against the repository's actual definitions
(`GSTQuantaFluxClosure.lean`, `GSTSOriginalWord.lean`, `GLMSingleWord.lean`) in §2–§4 and
against Mathlib only in §1. The imports are repository root modules plus Mathlib; checking
them requires the pinned Lean/Mathlib toolchain, which this worker was not permitted to run.
Every declaration below is GLM-PROPOSED: none is a statement of the owner. The file contains
no proof placeholder, no kernel-bridging tactic, no native decision procedure, no new
postulate, no changed target, no image-defined target and no renamed completeness premise.
The target `GSTHypothesis (canonicalGenuineFamilyOf inp)` is not redefined or restated; §4
proves one implication TOWARD it under explicit extra hypotheses.

Exact facts behind the report (glm/W3/W3-A-build.md):

* §1 `N_cyclic`, `cyclic_but_no_push` (Mathlib only) — the nilpotent-shift world. A CYCLIC
  word exists, yet every word `c + aN + bN²` of the licensed algebra is quiet at
  `(α, q, d, z) = (e₀, proj₀, proj₁, e₁)` and none of them moves `e₁` into sight of `proj₀`.
  So "a cyclic word exists at the weight" does not imply the Quanta-Flux push.
* §2 `AbstractBlocked`, `AbstractFinalPush`, `AbstractStart`, `AbstractQuiet` — the abstract
  vocabulary of `GSTQuantaFluxClosure.lean:69-79,141-151`; `witness_blocked` instantiates
  `Blocked` at the kernel-checked witness world of `GLMSingleWord`.
* §3 `finalPush_iff_not_blocked` (repo-typed) — `FinalPush H p ↔ ¬ Blocked H p`.
* §4 `RankOneOnFibreSupply`, `RankOneWordSupply`, `finalPush_of_rankOneOnFibreSupply`,
  `rankOneOnFibreSupply_of_rankOneWordSupply`, `gstHypothesis_of_rankOneOnFibreSupply`
  (repo-typed) — the extra letter-supply condition on the licensed words under which the push
  holds outright (fibre form, and its stronger whole-cohomology sibling).
-/
import Mathlib
import GLMSingleWord
import GSTQuantaFluxClosure

namespace GLMPairW3A

/-! ## 1. Mathlib-only negative fact: a cyclic word need not give the push -/

abbrev Wit := Fin 3 → ℚ

/-- GLM-PROPOSED: the nilpotent shift `e₀ ↦ e₁ ↦ e₂ ↦ 0` on `Fin 3 → ℚ`. -/
noncomputable def N : Wit →ₗ[ℚ] Wit where
  toFun w := ![0, w 0, w 1]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

theorem N_apply (w : Wit) : N w = ![0, w 0, w 1] := rfl

/-- GLM-PROPOSED: every vector of the fibre is a combination of `e₀, e₁, e₂`. -/
theorem expand (v : Wit) :
    v = v 0 • (![1, 0, 0] : Wit) + v 1 • (![0, 1, 0] : Wit) + v 2 • (![0, 0, 1] : Wit) := by
  funext i
  fin_cases i <;> simp

theorem N_e0 : N (![1, 0, 0] : Wit) = ![0, 1, 0] := by
  rw [N_apply]
  funext i
  fin_cases i <;> simp

theorem N_sq_e0 : ((N : Module.End ℚ Wit) ^ 2) (![1, 0, 0] : Wit) = ![0, 0, 1] := by
  simp only [pow_two, Module.End.mul_apply, N_apply]
  funext i
  fin_cases i <;> simp

/-- GLM-PROPOSED: `N` is cyclic from the seed `e₀`: its Krylov span is the whole fibre. -/
theorem N_cyclic :
    Submodule.span ℚ
      (Set.range (fun n : ℕ => ((N : Module.End ℚ Wit) ^ n) (![1, 0, 0] : Wit))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  rw [expand v]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by
       show ((N ^ 1) (![1, 0, 0] : Wit) : Wit) = _
       rw [pow_one]
       exact N_e0⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, N_sq_e0⟩)

/-- GLM-PROPOSED: the licensed algebra of the nilpotent-shift world, `c + aN + bN²`. -/
noncomputable def word (c a b : ℚ) : Module.End ℚ Wit :=
  c • (1 : Module.End ℚ Wit) + (a • N + b • (N : Module.End ℚ Wit) ^ 2)

theorem word_apply (c a b : ℚ) (w : Wit) :
    word c a b w = c • w + a • N w + b • ((N : Module.End ℚ Wit) ^ 2) w := by
  simp only [word, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, add_assoc]

theorem N_e1 : N (![0, 1, 0] : Wit) = ![0, 0, 1] := by
  rw [N_apply]
  funext i
  fin_cases i <;> simp

theorem N_sq_e1 : ((N : Module.End ℚ Wit) ^ 2) (![0, 1, 0] : Wit) = 0 := by
  simp only [pow_two, Module.End.mul_apply, N_apply]
  funext i
  fin_cases i <;> simp

theorem word_e1 (c a b : ℚ) :
    word c a b (![0, 1, 0] : Wit) = c • (![0, 1, 0] : Wit) + a • (![0, 0, 1] : Wit) := by
  rw [word_apply, N_e1, N_sq_e1, smul_zero, add_zero]

/-- GLM-PROPOSED: no licensed word moves the pivot `e₁` into sight of `proj₀`. -/
theorem word_no_hit (c a b : ℚ) :
    (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) (word c a b (![0, 1, 0] : Wit)) = 0 := by
  rw [word_e1, map_add, map_smul, map_smul]
  simp

/-- GLM-PROPOSED: every licensed word is quiet at the readings `(proj₀, proj₁)`. -/
theorem word_quiet (c a b : ℚ) (w : Wit)
    (h0 : (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) w = 0)
    (h1 : (LinearMap.proj 1 : Wit →ₗ[ℚ] ℚ) w = 0) :
    ∃ k : ℚ, word c a b w = k • w := by
  have e0 : w 0 = 0 := by simpa only [LinearMap.proj_apply] using h0
  have e1 : w 1 = 0 := by simpa only [LinearMap.proj_apply] using h1
  have hN : N w = 0 := by
    rw [N_apply, e0, e1]
    funext i
    fin_cases i <;> simp
  have hN2 : ((N : Module.End ℚ Wit) ^ 2) w = 0 := by
    simp only [pow_two, Module.End.mul_apply, hN, map_zero]
  refine ⟨c, ?_⟩
  rw [word_apply, hN, hN2, smul_zero, smul_zero, add_zero, add_zero]

/-- GLM-PROPOSED (negative fact, abstract vocabulary). In the nilpotent-shift world a cyclic
word exists (first conjunct) and the four premises of the push hold at
`(α, q, d, z) = (e₀, proj₀, proj₁, e₁)`, yet every licensed word is quiet there and none
hits: `q (A z) = 0` for all licensed `A`. -/
theorem cyclic_but_no_push :
    Submodule.span ℚ
        (Set.range (fun n : ℕ => ((N : Module.End ℚ Wit) ^ n) (![1, 0, 0] : Wit))) = ⊤ ∧
    (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) (![1, 0, 0] : Wit) ≠ 0 ∧
    (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) (![0, 1, 0] : Wit) = 0 ∧
    (LinearMap.proj 1 : Wit →ₗ[ℚ] ℚ) (![0, 1, 0] : Wit) ≠ 0 ∧
    ∀ c a b : ℚ,
      (∀ w : Wit, (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) w = 0 →
        (LinearMap.proj 1 : Wit →ₗ[ℚ] ℚ) w = 0 → ∃ k : ℚ, word c a b w = k • w) ∧
      (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) (word c a b (![0, 1, 0] : Wit)) = 0 := by
  refine ⟨N_cyclic, ?_, ?_, ?_, fun c a b => ⟨word_quiet c a b, word_no_hit c a b⟩⟩
  · simp
  · simp
  · simp

/-! ## 2. The abstract Quanta-Flux vocabulary (mirrors GSTQuantaFluxClosure.lean:69-79,141-151) -/

section Abstract

variable {E C : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup C] [Module ℚ C]

variable (cl : C →ₗ[ℚ] E) (U : Submodule ℚ E) (Lic : Set (Module.End ℚ E))

/-- Abstract `Quiet` (GSTQuantaFluxClosure.lean:69-72): on native Hodge pulses silent to both
readings the word rescales the pulse. -/
def AbstractQuiet (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop :=
  ∀ z : C, cl z ∈ U → q (cl z) = 0 → d (cl z) = 0 → ∃ c : ℚ, A (cl z) = c • cl z

/-- Abstract `Blocked` (GSTQuantaFluxClosure.lean:75-79). -/
def AbstractBlocked : Prop :=
  ∃ (α : U) (q d : E →ₗ[ℚ] ℚ) (z : C),
    q α.val ≠ 0 ∧ cl z ∈ U ∧ q (cl z) = 0 ∧ d (cl z) ≠ 0 ∧
    ∀ A ∈ Lic, AbstractQuiet cl U q d A → q (A (cl z)) = 0

/-- Abstract `FinalPush` (GSTQuantaFluxClosure.lean:141-145). -/
def AbstractFinalPush : Prop :=
  ∀ (α : U) (q d : E →ₗ[ℚ] ℚ) (z : C),
    q α.val ≠ 0 → cl z ∈ U → q (cl z) = 0 → d (cl z) ≠ 0 →
    ∃ A ∈ Lic, AbstractQuiet cl U q d A ∧ q (A (cl z)) ≠ 0

/-- Abstract `Start` (GSTQuantaFluxClosure.lean:149-151). -/
def AbstractStart : Prop :=
  (∀ α : U, α = 0) ∨ ∃ a : C, cl a ∈ U ∧ cl a ≠ 0

/-- GLM-PROPOSED: in the abstract vocabulary the push is exactly the negation of `Blocked`. -/
theorem abstract_finalPush_iff_not_blocked :
    AbstractFinalPush cl U Lic ↔ ¬ AbstractBlocked cl U Lic := by
  classical
  constructor
  · intro push blocked
    obtain ⟨α, q, d, z, see, hz, miss, read, block⟩ := blocked
    obtain ⟨A, hA, quiet, hit⟩ := push α q d z see hz miss read
    exact hit (block A hA quiet)
  · intro nb α q d z see hz miss read
    by_contra no
    refine nb ⟨α, q, d, z, see, hz, miss, read, ?_⟩
    intro A hA quiet
    by_contra hit
    exact no ⟨A, hA, quiet, hit⟩

end Abstract

/-- GLM-PROPOSED: at the kernel-checked witness world of `GLMSingleWord` (cycle-class map
the identity, every class Hodge, every word `GLMSingleWord.word c a b` licensed) `Blocked`
holds at `(α, q, d, z) = (e₀, proj₀, proj₁, e₁)`. This is `GLMSingleWord.witness_no_push`
read in the abstract vocabulary. -/
theorem witness_blocked :
    AbstractBlocked (LinearMap.id : Wit →ₗ[ℚ] Wit) ⊤
      (Set.range fun x : ℚ × ℚ × ℚ => GLMSingleWord.word x.1 x.2.1 x.2.2) := by
  refine ⟨⟨![1, 0, 0], Submodule.mem_top⟩, LinearMap.proj 0, LinearMap.proj 1, ![0, 1, 0],
    ?_, Submodule.mem_top, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · rintro A hA _quiet
    obtain ⟨y, hy⟩ := hA
    obtain ⟨c, a, b⟩ := y
    have hy' : GLMSingleWord.word c a b = A := hy
    subst hy'
    exact (GLMSingleWord.witness_no_push).2.2.2 c a b

/-- GLM-PROPOSED: at the same witness world the push fails although `Start` holds and the
fibre is finite-dimensional. -/
theorem witness_start :
    AbstractStart (LinearMap.id : Wit →ₗ[ℚ] Wit) ⊤ := by
  refine Or.inr ⟨![1, 0, 0], Submodule.mem_top, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

/-! ## 3. Repo-typed: `FinalPush` is exactly `¬ Blocked` -/

open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTSConstructionField.QuantaFlux GSTPermanentDivision.S GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)

/-- GLM-PROPOSED: the push consumed by `close_weight`/`close_family` is exactly the statement
that no stopped run is blocked. -/
theorem finalPush_iff_not_blocked : FinalPush H p ↔ ¬ Blocked H p := by
  classical
  constructor
  · intro push blocked
    obtain ⟨α, q, d, z, see, hz, miss, read, block⟩ := blocked
    obtain ⟨A, hA, quiet, hit⟩ := push α q d z see hz miss read
    exact hit (block A hA quiet)
  · intro nb α q d z see hz miss read
    by_contra no
    refine nb ⟨α, q, d, z, see, hz, miss, read, ?_⟩
    intro A hA quiet
    by_contra hit
    exact no ⟨A, hA, quiet, hit⟩

/-! ## 4. Repo-typed: the extra letter-supply condition that gives the push -/

/-- GLM-PROPOSED (extra condition on the licensed words, fibre form — the weakest
letter-supply form I can state): for every Hodge class `α` and every reading `e` of the Hodge
fibre there is ONE realized word which, on the Hodge fibre, is the rank-one operator
`v ↦ e v • α`. Nothing is asked about the word off the fibre, and no cycle, seed, dimension
or cyclicity enters. -/
def RankOneOnFibreSupply : Prop :=
  ∀ (α : ClassicalHodgeFiber V H p) (e : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ),
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ y : ClassicalHodgeFiber V H p,
        (realizedWordPair W).cohomologyOperator y.val = e y • α.val

/-- GLM-PROPOSED (stronger sibling, whole cohomology): every rank-one operator
`v ↦ d v • α` with Hodge target `α` and arbitrary reading `d` of the whole cohomology is the
cohomology operator of one realized word. -/
def RankOneWordSupply : Prop :=
  ∀ (α : ClassicalHodgeFiber V H p)
    (d : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ),
    ∃ W : RealizedCorrespondenceWord V H p,
      (realizedWordPair W).cohomologyOperator = LinearMap.smulRight d α.val

/-- GLM-PROPOSED: the Hodge-preservation half of `licensed` is free for these operators. -/
theorem licensed_smulRight (α : ClassicalHodgeFiber V H p)
    (d : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (hW : ∃ W : RealizedCorrespondenceWord V H p,
      (realizedWordPair W).cohomologyOperator = LinearMap.smulRight d α.val) :
    licensed H p (LinearMap.smulRight d α.val) := by
  refine ⟨hW, ?_⟩
  intro y _hy
  rw [LinearMap.smulRight_apply]
  exact (rationalHodgeSubspace (H.hodgeBigrading p)).smul_mem _ α.2

/-- GLM-PROPOSED: under the fibre-form rank-one letter supply the push holds. No cyclicity,
no finite-dimensionality and no seed is used: the push is a statement about the licensed
words alone. The witness word acts on the fibre as `v ↦ d v • α`; it is quiet because `d`
kills every pulse that is silent to `d`, and it hits because
`q (A (cl z)) = d (cl z) * q α ≠ 0`. -/
theorem finalPush_of_rankOneOnFibreSupply (supply : RankOneOnFibreSupply H p) :
    FinalPush H p := by
  intro α q d z hsee hz _hqz hdz
  obtain ⟨W, hW⟩ := supply α (d.comp (rationalHodgeSubspace (H.hodgeBigrading p)).subtype)
  have hA : ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
      (realizedWordPair W).cohomologyOperator y = d y • α.val := by
    intro y hy
    have h := hW ⟨y, hy⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using h
  refine ⟨(realizedWordPair W).cohomologyOperator, ⟨⟨W, rfl⟩, ?_⟩, ?_, ?_⟩
  · intro y hy
    rw [hA y hy]
    exact (rationalHodgeSubspace (H.hodgeBigrading p)).smul_mem _ α.2
  · intro w hw _hqw hdw
    refine ⟨0, ?_⟩
    rw [hA _ hw, hdw, zero_smul, zero_smul]
  · rw [hA _ hz, map_smul, smul_eq_mul]
    exact mul_ne_zero hdz hsee

/-- GLM-PROPOSED: the whole-cohomology supply implies the fibre-form supply (extend the fibre
reading with `LinearMap.exists_extend`, the idiom of GSTQuantaFluxResidualOrder.lean:69). -/
theorem rankOneOnFibreSupply_of_rankOneWordSupply (supply : RankOneWordSupply H p) :
    RankOneOnFibreSupply H p := by
  intro α e
  obtain ⟨d, hd⟩ := LinearMap.exists_extend e
  obtain ⟨W, hW⟩ := supply α d
  refine ⟨W, ?_⟩
  intro y
  have hext : d y.val = e y := LinearMap.congr_fun hd y
  rw [hW, LinearMap.smulRight_apply, hext]

/-- GLM-PROPOSED: what `close_family` consumes once the push is reduced to the letter
supply. The target `GSTHypothesis data` is the owner's; only the hypotheses are named here. -/
theorem gstHypothesis_of_rankOneOnFibreSupply (data : HodgeDataFamily)
    (fin : ∀ V p, FiniteDimensional ℚ (ClassicalHodgeFiber V (data V) p))
    (start : ∀ V p, Start (data V) p)
    (supply : ∀ V p, RankOneOnFibreSupply (data V) p) : GSTHypothesis data :=
  close_family data fin start
    (fun V p => finalPush_of_rankOneOnFibreSupply _ _ (supply V p))

end GLMPairW3A
