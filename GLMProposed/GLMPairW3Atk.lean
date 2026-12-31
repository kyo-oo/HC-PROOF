/-
GLMPairW3A-atk.lean — GLM-PROPOSED, unchecked (worker W3-A-ATTACK, Wave 3, Pair A).

GLM-PROPOSED unchecked. Nothing in this file is a statement of the owner and nothing here was
compiled (repo law: no local Lean). The file contains no proof placeholder, no kernel-bridging
tactic, no native decision procedure, no new assumption, no changed target, no image-defined
target and no renamed completeness premise. The target `GSTHypothesis (canonicalGenuineFamilyOf inp)`
is not restated; §2 states the verdict on the owner's `FinalPush` at the owner's quadric middle
datum `quadricHodgeDataC …` (which is `quadricDatum …` by definition, GSTQuadricSupplyDischarge.lean:276).

The question (glm/W3/W3-A-attack.md): on the rank-2 quadric fibre `span ℚ {α, β}`, with every
fibre vector a cycle class, is `FinalPush` true?

* §1 (Mathlib only, plus the owner's two letter definitions `foldLetter`/`swapLetter` of
  GSTQuadricSupplyDischarge.lean:79-82): the rank-2 model.
  - `forced_zero_of_rank_two`: the readings of a push configuration annihilate only `0`, so
    `Quiet` is vacuous at rank 2 (`modelQuiet_of_forced`).
  - `hit_fold_or_swap`, `modelFinalPush_of_two_letters`: the fold letter or the swap letter hits.
  - `modelFinalPush_iff`: at rank 2 `FinalPush` holds iff no nonzero fibre vector is a common
    eigenvector of the licensed words.
  - `swap_and_scalars_miss`: the span of `1` and the swap letter fails at `b 0 + b 1`.
  - `rotation_has_no_rank_one_word`: `FinalPush` holds for `span {1, J}`, `J² = -1`, although
    no word of that span is rank one `v ↦ (b.coord 1) v • α` — the "iff" with rank-one words is false.
* §2 (repo-typed): `quiet_vacuous_quadric`, `finalPush_quadricMiddle_of_foldGate` — `FinalPush`
  at the quadric middle datum under the owner's gate `QuadricRulingLetterRealized` (the E₁₀
  letter); and `swap_and_scalars_miss_quadric` — the explicit tuple at which every word
  `c • 1 + s • S` (the span of the unconditionally licensed operators) is licensed, quiet and misses.

Repo facts the §2 proofs consume (exact list):
  GSTQuadricRulingWordRouteC.quadricHodgeDataC_middleFiber           (:458-476)
  GSTQuadricRulingWordRouteC.quadricHodgeDataC_cycleClass_middle     (:424-451)
  GSTQuadricRulingWordRouteC.quadricMiddleCycleClassC_seedA/_seedB   (:356-368, :371-383)
  GSTQuadricRulingWordRouteC.quadricRulingSwapWordC                  (:575-588)
  GSTQuadricRulingWordRouteC.quadricRulingSwapWordC_operator         (:593-607)
  GSTQuadricRulingLetterSupply.QuadricRulingLetterRealized           (:545-549)
  GSTQuadricRulingLetterSupply.quadricRulingLetterC                  (:573-582)
  GSTQuadricRulingLetterSupply.quadricFoldOperator_fold              (:298-301)
  GSTQuadricRulingLetterSupply.quadricFoldOperator_mem_span          (:307-312)
  GSTQuadricRulingAction.quadricSwapOperator_swap                    (:333-341)
  GSTQuadricRulingAction.quadricSwapOperator_functionals             (:300-311)
  GSTQuadricRulingAction.quadricSwapOperator_mem_span                (:345-358)
  GSTQuadricSupplyDischarge.quadricRulingBasis                       (:280-282)
  GSTQuadricSupplyDischarge.basis_coord_dual                         (:84-86)
  GSTQuadricRulingWord.quadricOneLetterWord(_cohomologyOperator)     (:59-63, :67-77)
  GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized   (:62-70)
  GSTHodgeProofSpine.scaleRealizedWord(_cohomology)                  (GSTHodgeOrbitFrontier.lean:360-366)
  GSTPermanentDivision.S.licensed(_zero/_join)                       (GSTSOriginalWord.lean:19-32)
  GSTSConstructionField.QuantaFlux.Quiet / FinalPush                 (GSTQuantaFluxClosure.lean:69-72, :141-145)
-/
import Mathlib
import GSTQuadricRulingLetterSupply
import GSTQuadricSupplyDischarge
import GSTQuadricRulingWordRouteC
import GSTClassicalHodgeDiagonalIdentityCorrespondence
import GSTQuantaFluxClosure

namespace GLMPairW3Aatk

/-! ## §1 The rank-2 model (Mathlib only) -/

section Model

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- GLM-PROPOSED: `Quiet` when every fibre vector is a pulse. -/
def ModelQuiet (q d : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F) : Prop :=
  ∀ u : F, q u = 0 → d u = 0 → ∃ c : ℚ, A u = c • u

/-- GLM-PROPOSED: `FinalPush` when every fibre vector is a pulse and `Lic` is the licensed set. -/
def ModelFinalPush (Lic : Set (F →ₗ[ℚ] F)) : Prop :=
  ∀ (α₀ : F) (q d : F →ₗ[ℚ] ℚ) (v : F), q α₀ ≠ 0 → q v = 0 → d v ≠ 0 →
    ∃ A ∈ Lic, ModelQuiet q d A ∧ q (A v) ≠ 0

/-- GLM-PROPOSED (any rank): `Quiet` is free when only `0` is silent to both readings. -/
theorem modelQuiet_of_forced (q d : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F)
    (h : ∀ u, q u = 0 → d u = 0 → u = 0) : ModelQuiet q d A :=
  fun u hu hd => ⟨0, by rw [h u hu hd, map_zero, zero_smul]⟩

/-- GLM-PROPOSED: on a rank-2 space a Hodge class seen by `q` and a nonzero pivot killed by `q`
form a basis. -/
theorem pair_basis (b : Module.Basis (Fin 2) ℚ F) (q : F →ₗ[ℚ] ℚ) (α₀ v : F)
    (hq : q α₀ ≠ 0) (hqv : q v = 0) (hv : v ≠ 0) :
    ∃ e : Module.Basis (Fin 2) ℚ F, e 0 = α₀ ∧ e 1 = v := by
  have hα₀ : α₀ ≠ 0 := fun h => hq (by rw [h]; exact map_zero q)
  have hli : LinearIndependent ℚ (![α₀, v] : Fin 2 → F) := by
    rw [LinearIndependent.pair_iff' hα₀]
    intro a ha
    apply hqv
    have ha0 : a ≠ 0 := by
      intro h0
      apply hv
      rw [← ha, h0, zero_smul]
    rw [← ha, map_smul, smul_eq_mul]
    exact mul_ne_zero ha0 hq
  have hfin : FiniteDimensional ℚ F := b.finiteDimensional_of_finite
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ F := (Module.finrank_eq_card_basis b).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, ?_⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank hli hcard]
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank hli hcard]

/-- GLM-PROPOSED: at rank 2 the `q`-kernel is exactly the pivot's line. -/
theorem ker_eq_line_of_rank_two (b : Module.Basis (Fin 2) ℚ F) (q : F →ₗ[ℚ] ℚ) (α₀ v : F)
    (hq : q α₀ ≠ 0) (hqv : q v = 0) (hv : v ≠ 0) :
    ∀ w : F, q w = 0 → ∃ t : ℚ, w = t • v := by
  obtain ⟨e, he0, he1⟩ := pair_basis b q α₀ v hq hqv hv
  intro w hw
  have hrepr : e.repr w 0 • e 0 + e.repr w 1 • e 1 = w := by simpa using e.sum_repr w
  have hq0 : e.repr w 0 = 0 := by
    have h := congrArg q hrepr
    rw [hw, map_add, map_smul, map_smul, he0, he1, smul_eq_mul, smul_eq_mul, hqv, mul_zero,
      add_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hq
  refine ⟨e.repr w 1, ?_⟩
  rw [hrepr, hq0, zero_smul, zero_add]

/-- GLM-PROPOSED (rank 2): the readings of a push configuration annihilate only `0`. -/
theorem forced_zero_of_rank_two (b : Module.Basis (Fin 2) ℚ F) (q d : F →ₗ[ℚ] ℚ) (α₀ v : F)
    (hq : q α₀ ≠ 0) (hqv : q v = 0) (hdv : d v ≠ 0) :
    ∀ w : F, q w = 0 → d w = 0 → w = 0 := by
  have hv : v ≠ 0 := fun h => hdv (by rw [h]; exact map_zero d)
  intro w hwq hwd
  obtain ⟨t, ht⟩ := ker_eq_line_of_rank_two b q α₀ v hq hqv hv w hwq
  have h : t • d v = 0 := by rw [← map_smul, ← ht]; exact hwd
  rcases smul_eq_zero.mp h with h | h
  · rw [ht, h, zero_smul]
  · exact absurd h hdv

/-- GLM-PROPOSED (rank 2): with `q α₀ ≠ 0`, `q v = 0`, `v ≠ 0`, the fold letter or the swap letter
of the basis moves the pivot out of the `q`-kernel. -/
theorem hit_fold_or_swap (b : Module.Basis (Fin 2) ℚ F) (q : F →ₗ[ℚ] ℚ) (α₀ v : F)
    (hq : q α₀ ≠ 0) (hqv : q v = 0) (hv : v ≠ 0) :
    q (GSTQuadricSupplyDischarge.foldLetter b v) ≠ 0 ∨
      q (GSTQuadricSupplyDischarge.swapLetter b v) ≠ 0 := by
  have hα : b.repr α₀ 0 • b 0 + b.repr α₀ 1 • b 1 = α₀ := by simpa using b.sum_repr α₀
  have hv' : b.repr v 0 • b 0 + b.repr v 1 • b 1 = v := by simpa using b.sum_repr v
  have hqα0 : b.repr α₀ 0 * q (b 0) + b.repr α₀ 1 * q (b 1) = q α₀ := by
    have h := congrArg q hα
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hqv' : b.repr v 0 * q (b 0) + b.repr v 1 * q (b 1) = 0 := by
    have h := congrArg q hv'
    rw [hqv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hpair : q (b 0) = 0 ∧ q (b 1) = 0 → q α₀ = 0 := by
    rintro ⟨h0, h1⟩
    rw [← hqα0, h0, h1, mul_zero, mul_zero, add_zero]
  by_cases h0 : b.repr v 0 = 0
  · right
    have h1 : b.repr v 1 ≠ 0 := by
      intro h
      apply hv
      rw [hv', h0, h, zero_smul, zero_smul, add_zero]
    have hq1 : q (b 1) = 0 := by
      have h : b.repr v 1 * q (b 1) = 0 := by rw [← hqv', h0, zero_mul, zero_add]
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h h1
      · exact h
    have hq0 : q (b 0) ≠ 0 := fun h => hq (hpair ⟨h, hq1⟩)
    have hsw : GSTQuadricSupplyDischarge.swapLetter b v = b.repr v 1 • b 0 := by
      simp only [GSTQuadricSupplyDischarge.swapLetter, LinearMap.add_apply,
        LinearMap.smulRight_apply, Module.Basis.coord_apply, Finsupp.lapply_apply, h0,
        zero_smul, add_zero]
    rw [hsw, map_smul, smul_eq_mul]
    exact mul_ne_zero h1 hq0
  · left
    have hq1 : q (b 1) ≠ 0 := by
      intro h1
      have h : b.repr v 0 * q (b 0) = 0 := by rw [← hqv', h1, mul_zero, add_zero]
      have hq0 : q (b 0) = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h h0
        · exact h
      exact hq (hpair ⟨hq0, h1⟩)
    have hfo : GSTQuadricSupplyDischarge.foldLetter b v = b.repr v 0 • b 1 := by
      simp only [GSTQuadricSupplyDischarge.foldLetter, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, Finsupp.lapply_apply]
    rw [hfo, map_smul, smul_eq_mul]
    exact mul_ne_zero h0 hq1

/-- GLM-PROPOSED (rank 2): the fold letter and the swap letter of any basis of the fibre give
the push, with no hypothesis on the rest of the licensed set. -/
theorem modelFinalPush_of_two_letters (b : Module.Basis (Fin 2) ℚ F) (Lic : Set (F →ₗ[ℚ] F))
    (hfold : GSTQuadricSupplyDischarge.foldLetter b ∈ Lic)
    (hswap : GSTQuadricSupplyDischarge.swapLetter b ∈ Lic) : ModelFinalPush Lic := by
  intro α₀ q d v hqα hqv hdv
  have hv : v ≠ 0 := fun h => hdv (by rw [h]; exact map_zero d)
  have hforced := forced_zero_of_rank_two b q d α₀ v hqα hqv hdv
  rcases hit_fold_or_swap b q α₀ v hqα hqv hv with h | h
  · exact ⟨GSTQuadricSupplyDischarge.foldLetter b, hfold, modelQuiet_of_forced q d _ hforced, h⟩
  · exact ⟨GSTQuadricSupplyDischarge.swapLetter b, hswap, modelQuiet_of_forced q d _ hforced, h⟩

/-- GLM-PROPOSED (the rank-2 lemma): on a rank-2 fibre whose vectors are all pulses, `FinalPush`
holds iff every nonzero fibre vector is moved off its own line by some licensed word. -/
theorem modelFinalPush_iff (b : Module.Basis (Fin 2) ℚ F) (Lic : Set (F →ₗ[ℚ] F)) :
    ModelFinalPush Lic ↔ ∀ v : F, v ≠ 0 → ∃ A ∈ Lic, ∀ t : ℚ, A v ≠ t • v := by
  have h00 : b.coord 0 (b 0) = 1 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 0 0, if_pos rfl]
  have h01 : b.coord 0 (b 1) = 0 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 0 1, if_neg (by decide : (0 : Fin 2) ≠ 1)]
  have h10 : b.coord 1 (b 0) = 0 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 1 0, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have h11 : b.coord 1 (b 1) = 1 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 1 1, if_pos rfl]
  constructor
  · intro push v hv
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, b.coord i v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (b.forall_coord_eq_zero_iff.mp h)
    have hq : ∃ q : F →ₗ[ℚ] ℚ, q v = 0 ∧ ∃ α₀ : F, q α₀ ≠ 0 := by
      refine ⟨b.coord 1 v • b.coord 0 - b.coord 0 v • b.coord 1, ?_, ?_⟩
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring
      · by_cases h1 : b.coord 1 v = 0
        · have hi0 : b.coord 0 v ≠ 0 := by
            fin_cases i
            · exact hi
            · exact absurd hi h1
          refine ⟨b 1, ?_⟩
          rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1, zero_smul,
            smul_eq_mul, h11, mul_one, zero_sub]
          exact neg_ne_zero.mpr hi0
        · refine ⟨b 0, ?_⟩
          rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, h00,
            h10, mul_one, mul_zero, sub_zero]
          exact h1
    obtain ⟨q, hqv, α₀, hqα⟩ := hq
    obtain ⟨A, hA, _, hhit⟩ := push α₀ q (b.coord i) v hqα hqv hi
    exact ⟨A, hA, fun t ht => hhit (by rw [ht, map_smul, hqv, smul_zero])⟩
  · intro hmove α₀ q d v hqα hqv hdv
    have hv : v ≠ 0 := fun h => hdv (by rw [h]; exact map_zero d)
    obtain ⟨A, hA, hoff⟩ := hmove v hv
    refine ⟨A, hA, modelQuiet_of_forced q d A (forced_zero_of_rank_two b q d α₀ v hqα hqv hdv),
      fun hhit => ?_⟩
    obtain ⟨t, ht⟩ := ker_eq_line_of_rank_two b q α₀ v hqα hqv hv (A v) hhit
    exact hoff t ht

/-- GLM-PROPOSED (rank 2, negative): the span of the identity and the swap letter never moves
`b 0 + b 1` off its line, so it fails the push there. -/
theorem swap_and_scalars_miss (b : Module.Basis (Fin 2) ℚ F) :
    (b.coord 0 - b.coord 1) (b 0) ≠ 0 ∧
      (b.coord 0 - b.coord 1) (b 0 + b 1) = 0 ∧ b.coord 1 (b 0 + b 1) ≠ 0 ∧
      ∀ A ∈ (↑(Submodule.span ℚ ({LinearMap.id, GSTQuadricSupplyDischarge.swapLetter b} :
          Set (F →ₗ[ℚ] F))) : Set (F →ₗ[ℚ] F)),
        ModelQuiet (b.coord 0 - b.coord 1) (b.coord 1) A ∧
          (b.coord 0 - b.coord 1) (A (b 0 + b 1)) = 0 := by
  have h00 : b.coord 0 (b 0) = 1 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 0 0, if_pos rfl]
  have h01 : b.coord 0 (b 1) = 0 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 0 1, if_neg (by decide : (0 : Fin 2) ≠ 1)]
  have h10 : b.coord 1 (b 0) = 0 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 1 0, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have h11 : b.coord 1 (b 1) = 1 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 1 1, if_pos rfl]
  have hq0 : (b.coord 0 - b.coord 1) (b 0) ≠ 0 := by
    rw [LinearMap.sub_apply, h00, h10]; simp
  have hq1 : (b.coord 0 - b.coord 1) (b 0 + b 1) = 0 := by
    rw [map_add, LinearMap.sub_apply, LinearMap.sub_apply, h00, h01, h10, h11]; simp
  have hd1 : b.coord 1 (b 0 + b 1) ≠ 0 := by rw [map_add, h10, h11]; simp
  have hS : GSTQuadricSupplyDischarge.swapLetter b (b 0 + b 1) = b 0 + b 1 := by
    simp only [GSTQuadricSupplyDischarge.swapLetter, LinearMap.add_apply,
      LinearMap.smulRight_apply, Module.Basis.coord_apply, Finsupp.lapply_apply, map_add, h00, h01,
      h10, h11, one_smul, zero_smul, add_zero, zero_add]
  have hforced := forced_zero_of_rank_two b (b.coord 0 - b.coord 1) (b.coord 1) (b 0) (b 0 + b 1)
    hq0 hq1 hd1
  refine ⟨hq0, hq1, hd1, ?_⟩
  intro A hA
  have hA' : A ∈ Submodule.span ℚ ({LinearMap.id, GSTQuadricSupplyDischarge.swapLetter b} :
      Set (F →ₗ[ℚ] F)) := hA
  obtain ⟨c, s, rfl⟩ := (Submodule.mem_span_pair).mp hA'
  refine ⟨modelQuiet_of_forced _ _ _ hforced, ?_⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, hS,
    ← add_smul, map_smul, hq1, smul_zero]

/-- GLM-PROPOSED (rank 2): the rotation `J (b 0) = b 1`, `J (b 1) = - b 0`, `J * J = -1`. -/
noncomputable def rotation (b : Module.Basis (Fin 2) ℚ F) : F →ₗ[ℚ] F :=
  (b.coord 0).smulRight (b 1) - (b.coord 1).smulRight (b 0)

/-- GLM-PROPOSED: the refutation of "at rank 2 `FinalPush` holds iff for every pair of distinct
readings some licensed word acts as `v ↦ e v • α` with `q α ≠ 0`".  For
`Lic = span {1, rotation b}` the push holds (first conjunct, via `modelFinalPush_iff`), yet for
the distinct readings `(b.coord 0, b.coord 1)` no word of `Lic` acts as
`v ↦ (b.coord 1) v • α` with `b.coord 0 α ≠ 0` (second conjunct). -/
theorem rotation_has_no_rank_one_word (b : Module.Basis (Fin 2) ℚ F) :
    ModelFinalPush (↑(Submodule.span ℚ ({LinearMap.id, rotation b} : Set (F →ₗ[ℚ] F)))) ∧
      ¬ ∃ A ∈ (↑(Submodule.span ℚ ({LinearMap.id, rotation b} : Set (F →ₗ[ℚ] F))) :
          Set (F →ₗ[ℚ] F)),
        ∃ α : F, b.coord 0 α ≠ 0 ∧ ∀ v, A v = b.coord 1 v • α := by
  have h00 : b.coord 0 (b 0) = 1 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 0 0, if_pos rfl]
  have h01 : b.coord 0 (b 1) = 0 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 0 1, if_neg (by decide : (0 : Fin 2) ≠ 1)]
  have h10 : b.coord 1 (b 0) = 0 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 1 0, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have h11 : b.coord 1 (b 1) = 1 := by
    rw [GSTQuadricSupplyDischarge.basis_coord_dual b 1 1, if_pos rfl]
  have key : ∀ p t : ℚ, p • b 0 + t • b 1 = (0 : F) → p = 0 ∧ t = 0 := by
    intro p t h
    have e0 := congrArg (b.coord 0) h
    have e1 := congrArg (b.coord 1) h
    simp only [map_add, map_smul, smul_eq_mul, h00, h01, h10, h11, mul_one, mul_zero, add_zero,
      zero_add] at e0 e1
    exact ⟨e0, e1⟩
  have hJ : ∀ v : F, rotation b v = b.coord 0 v • b 1 - b.coord 1 v • b 0 := by
    intro v
    simp only [rotation, LinearMap.sub_apply, LinearMap.smulRight_apply]
  constructor
  · rw [modelFinalPush_iff b]
    intro v hv t ht
    refine ⟨rotation b, Submodule.subset_span (Or.inr rfl), ?_⟩
    have e0 := congrArg (b.coord 0) ht
    have e1 := congrArg (b.coord 1) ht
    simp only [hJ, map_sub, map_smul, smul_eq_mul, h00, h01, h10, h11, mul_one, mul_zero, sub_zero,
      zero_sub] at e0 e1
    have hx : (1 + t ^ 2) * b.coord 0 v = 0 := by
      linear_combination (-t) * e0 + e1
    have hx0 : b.coord 0 v = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · have : (0 : ℚ) ≤ t ^ 2 := sq_nonneg t
        linarith
      · exact h
    rw [hx0, mul_zero] at e0
    have hy0 : b.coord 1 v = 0 := by linarith
    exact hv (b.forall_coord_eq_zero_iff.mp (by intro i; fin_cases i <;> assumption))
  · rintro ⟨A, hA, α, hqα, hAe⟩
    have hA' : A ∈ Submodule.span ℚ ({LinearMap.id, rotation b} : Set (F →ₗ[ℚ] F)) := hA
    obtain ⟨c, s, rfl⟩ := (Submodule.mem_span_pair).mp hA'
    have e0 := hAe (b 0)
    have e1 := hAe (b 1)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hJ, h00, h01, h10,
      h11, one_smul, zero_smul, sub_zero, zero_sub] at e0 e1
    obtain ⟨hc, hs⟩ := key c s e0
    simp only [hc, hs, zero_smul, add_zero] at e1
    rw [← e1] at hqα
    exact hqα (map_zero _)

end Model

/-! ## §2 Repo-typed verdict at the quadric middle datum -/

open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTSConstructionField.QuantaFlux GSTPermanentDivision.S GSTHodgeProofSpine
open GSTQuadricRulingWordRouteC GSTQuadricSupplyDischarge GSTQuadricRulingLetterSupply
open GSTQuadricRulingAction GSTQuadricRulingWord GSTQuadricHodgeData
open GSTClassicalHodgeDiagonalIdentityCorrespondence

/-- GLM-PROPOSED: scalar multiples of licensed words are licensed. -/
theorem licensed_smul {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    {A : Module.End ℚ (RationalSingularCohomology H.analytification (2 * p))}
    (hA : licensed H p A) (c : ℚ) : licensed H p (c • A) := by
  obtain ⟨⟨W, hW⟩, hU⟩ := hA
  refine ⟨⟨scaleRealizedWord c W, ?_⟩, fun y hy =>
    (rationalHodgeSubspace (H.hodgeBigrading p)).smul_mem c (hU y hy)⟩
  rw [scaleRealizedWord_cohomology, hW]

section Quadric

variable (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
  (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
  (α β : RationalSingularCohomology A (2 * m))
  (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
  (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
  (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
  (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
  (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
  (hswap : QuadricRulingSeedSwap m Z_A Z_B)

/-- GLM-PROPOSED: the swap operator is licensed at the quadric middle datum (Route C's
unconditional σ-letter, GSTQuadricRulingWordRouteC.lean:552-568). -/
theorem licensed_swap_quadric :
    licensed (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricSwapOperator m A α β hαβ) := by
  refine ⟨⟨quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap,
    quadricRulingSwapWordC_operator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap⟩, ?_⟩
  intro y hy
  have hmem : y ∈ Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) := by
    rw [← quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]; exact hy
  rw [quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
  exact quadricSwapOperator_mem_span m A α β hαβ y hmem

/-- GLM-PROPOSED: the identity is licensed at the quadric middle datum (the diagonal letter). -/
theorem licensed_id_quadric :
    licensed (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (LinearMap.id : Module.End ℚ (RationalSingularCohomology A (2 * m))) :=
  ⟨⟨quadricOneLetterWord (diagonalRealized (V := quadricWorld m)
    (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)),
    by rw [quadricOneLetterWord_cohomologyOperator, diagonalRealized_cohomologyOperator]⟩,
    fun _ hy => hy⟩

/-- GLM-PROPOSED: at the quadric middle datum `Quiet` is vacuous — the readings of a push
configuration annihilate only `0` on the rank-2 fibre. -/
theorem quiet_vacuous_quadric
    (q d : RationalSingularCohomology A (2 * m) →ₗ[ℚ] ℚ)
    (α₀ : ClassicalHodgeFiber (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (z : codimensionCycles (quadricWorld m).X m)
    (hz : (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z ∈
      rationalHodgeSubspace ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
    (hqα : q α₀.val ≠ 0)
    (hqv : q ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z) = 0)
    (hdv : d ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z) ≠ 0) :
    ∀ W : Module.End ℚ (RationalSingularCohomology A (2 * m)),
      Quiet (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m q d W := by
  intro W w hw hqw hdw
  have hzero : (⟨(quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m w, hw⟩ :
      ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m) = 0 :=
    forced_zero_of_rank_two (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
      (q.comp (rationalHodgeSubspace
        ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m)).subtype)
      (d.comp (rationalHodgeSubspace
        ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m)).subtype)
      ⟨α₀.val, α₀.2⟩
      ⟨(quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z, hz⟩
      (by simpa using hqα) (by simpa using hqv) (by simpa using hdv)
      ⟨(quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m w, hw⟩
      (by simpa using hqw) (by simpa using hdw)
  exact ⟨0, by rw [show (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m w = 0 from
    congrArg Subtype.val hzero, map_zero, zero_smul]⟩

/-- GLM-PROPOSED (the verdict): `FinalPush` at the quadric middle datum follows from the owner's
E₁₀ gate `QuadricRulingLetterRealized` alone; the swap letter is unconditional. The witness word
is the swap when the pivot's first ruling coordinate vanishes and the fold otherwise. -/
theorem finalPush_quadricMiddle_of_foldGate
    (hgate : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    FinalPush (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m := by
  classical
  obtain ⟨K, hK⟩ := hgate
  intro α₀ q d z hqα hz hqv hdv
  have hcoord : ∀ u ∈ rationalHodgeSubspace
        ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m),
      ∃ a c : ℚ, a • α + c • β = u := by
    intro u hu
    rw [quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap] at hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hu
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc]
    simp [Fin.sum_univ_two]
  have hquiet := quiet_vacuous_quadric m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap q d α₀ z hz hqα hqv hdv
  have hlicF : licensed (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricFoldOperator m A α β hαβ) := by
    refine ⟨⟨quadricOneLetterWord (quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK),
      (quadricOneLetterWord_cohomologyOperator _).trans rfl⟩, ?_⟩
    intro y hy
    have hmem : y ∈ Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) := by
      rw [← quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]; exact hy
    rw [quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
    exact quadricFoldOperator_mem_span m A α β hαβ y
  obtain ⟨a, c, hac⟩ := hcoord _ hz
  obtain ⟨r, s, hrs⟩ := hcoord α₀.val α₀.2
  have hpair : q α = 0 ∧ q β = 0 → q α₀.val = 0 := by
    rintro ⟨h0, h1⟩
    rw [← hrs, map_add, map_smul, map_smul, h0, h1]
    simp
  have hvne : (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z ≠ 0 :=
    fun h => hdv (by rw [h]; exact map_zero d)
  by_cases ha : a = 0
  · refine ⟨_, licensed_swap_quadric m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap, hquiet _, ?_⟩
    rw [← hac, quadricSwapOperator_swap m A α β hαβ a c, ha, zero_smul, add_zero, map_smul,
      smul_eq_mul]
    have hc0 : c ≠ 0 := by
      intro h
      apply hvne
      rw [hac, ha, h, zero_smul, zero_smul, add_zero]
    have hqβ : q β = 0 := by
      have h : c • q β = 0 := by rw [← hqv, ← hac, ha, zero_smul, zero_add, map_smul]
      rcases smul_eq_zero.mp h with h | h
      · exact absurd h hc0
      · exact h
    exact mul_ne_zero hc0 (fun h => hqα (hpair ⟨h, hqβ⟩))
  · refine ⟨_, hlicF, hquiet _, ?_⟩
    rw [← hac, quadricFoldOperator_fold m A α β hαβ a c, map_smul, smul_eq_mul]
    have hqβ : q β ≠ 0 := by
      intro h1
      have h : a • q α = 0 := by
        rw [← hqv, ← hac, map_add, map_smul, map_smul, h1, smul_zero, add_zero]
      have hqα0 : q α = 0 := by
        rcases smul_eq_zero.mp h with h | h
        · exact absurd h ha
        · exact h
      exact hqα (hpair ⟨hqα0, h1⟩)
    exact mul_ne_zero ha hqβ

/-- GLM-PROPOSED (negative half): the explicit tuple `(α, f - g, g, Z_A + Z_B)` at which every
word `c • 1 + s • S` — the span of the unconditionally licensed operators — is licensed, quiet
and misses. `FinalPush` at the quadric middle datum is therefore NOT a consequence of the
unconditional words alone; a letter off the two eigelines of the swap is needed. -/
theorem swap_and_scalars_miss_quadric :
    ∃ (α₀ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
      (q d : RationalSingularCohomology A (2 * m) →ₗ[ℚ] ℚ)
      (z : codimensionCycles (quadricWorld m).X m),
      q α₀.val ≠ 0 ∧
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z ∈
          rationalHodgeSubspace ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) ∧
        q ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z) = 0 ∧
        d ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z) ≠ 0 ∧
        ∀ c s : ℚ,
          licensed (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m
            (c • (LinearMap.id : Module.End ℚ (RationalSingularCohomology A (2 * m))) +
              s • quadricSwapOperator m A α β hαβ) ∧
          Quiet (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m q d
            (c • (LinearMap.id : Module.End ℚ (RationalSingularCohomology A (2 * m))) +
              s • quadricSwapOperator m A α β hαβ) ∧
          q ((c • (LinearMap.id : Module.End ℚ (RationalSingularCohomology A (2 * m))) +
              s • quadricSwapOperator m A α β hαβ)
            ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z)) = 0 := by
  classical
  obtain ⟨f, g, hfa, hfb, hga, hgb, _⟩ := quadricSwapOperator_functionals m A α β hαβ
  have hmemα : α ∈ rationalHodgeSubspace
      ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) := by
    rw [quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hcl : (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m (Z_A + Z_B) = α + β := by
    rw [quadricHodgeDataC_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap, map_add,
      quadricMiddleCycleClassC_seedA m A κ α β Z Z_A Z_B hZne hZAB hswap,
      quadricMiddleCycleClassC_seedB m A κ α β Z Z_A Z_B hZne hZAB hswap]
  have hmemv : α + β ∈ rationalHodgeSubspace
      ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) := by
    rw [quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hqα : (f - g) α ≠ 0 := by
    rw [LinearMap.sub_apply, hfa, hga]; simp
  have hqv : (f - g) (α + β) = 0 := by
    rw [map_add, LinearMap.sub_apply, LinearMap.sub_apply, hfa, hga, hfb, hgb]; simp
  have hdv : g (α + β) ≠ 0 := by rw [map_add, hga, hgb]; simp
  have hquiet := quiet_vacuous_quadric m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap (f - g) g
    ⟨α, hmemα⟩ (Z_A + Z_B) (by rw [hcl]; exact hmemv) hqα (by rw [hcl]; exact hqv)
    (by rw [hcl]; exact hdv)
  have hSv : quadricSwapOperator m A α β hαβ (α + β) = α + β := by
    have h := quadricSwapOperator_swap m A α β hαβ 1 1
    simpa [add_comm] using h
  refine ⟨⟨α, hmemα⟩, f - g, g, Z_A + Z_B, hqα, ?_, ?_, ?_, ?_⟩
  · rw [hcl]; exact hmemv
  · rw [hcl]; exact hqv
  · rw [hcl]; exact hdv
  · intro c s
    refine ⟨licensed_join _ _ _ _
        (licensed_smul _ _ (licensed_id_quadric m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) c)
        (licensed_swap_quadric m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) s, hquiet _, ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, hcl,
      hSv, ← add_smul, map_smul, hqv, smul_zero]

end Quadric

end GLMPairW3Aatk
