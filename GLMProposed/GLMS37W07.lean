/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W07)

Task A.7 (abstract content): the reading `q` of the FULL signed push and of its residual
components. Mathlib-only; never compiled here (no Lean toolchain in this sandbox).
DOT (gst-auto-runs/2027-01-01-0953-ist.md §1): the full correspondence `C = B ×_{P^{2p}} X`
has class `(f × g)^*[Δ]`, a diagonal sum `Σ_i h^i ⊗ h^{n−i}`; after `a_* b^*` "only i = p term
integrates", so `a_* b^*(x) = d_g^p (∫_X x H^p) · π_* M^p`, a rank-one operator.
Model: `F` the fibre, `π : C →ₗ[ℚ] F` the push of cycles, `v i` the diagonal component `i`,
`c i : F →ₗ[ℚ] ℚ` its coefficient (linear in `x`; DOT's `c p = d_g^p • θ`, `θ x = ∫_X x H^p`),
full signed push `pushMap π v c x = ∑ i, c i x • π (v i)`.
(a) `push_apply` (b) `only_one_component_survives` (c) `read_needs_both_factors`
(d) `push_eq_rank_one`, `rank_one_span`, `finrank_le_two_of_cyclic`: residual components push
    to zero AS CLASSES ⇒ rank one, cyclic only in rank ≤ 2.
(e) `reading_independent_of_residual`, `zero_reading_nonzero_residual`: under (b) alone the
    residual classes are invisible to `q`.
-/
import Mathlib

namespace GLMS37W07

section Push

variable {n : ℕ} {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]
/-- The full signed push `x ↦ ∑ i, c i x • π (v i)`: a sum of rank-one maps. -/
noncomputable def pushMap (π : C →ₗ[ℚ] F) (v : Fin (n + 1) → C)
    (c : Fin (n + 1) → F →ₗ[ℚ] ℚ) : F →ₗ[ℚ] F :=
  ∑ i, (c i).smulRight (π (v i))

/-- (a) The push is a linear map; its value is the component sum. -/
theorem push_apply (π : C →ₗ[ℚ] F) (v : Fin (n + 1) → C) (c : Fin (n + 1) → F →ₗ[ℚ] ℚ)
    (x : F) : pushMap π v c x = ∑ i, c i x • π (v i) := by
  simp only [pushMap, LinearMap.sum_apply, LinearMap.smulRight_apply]

/-- (b) If `q` kills every residual component `i ≠ p`, the reading of the full push is ONE
product `c p x * q (π (v p))`. -/
theorem only_one_component_survives (q : F →ₗ[ℚ] ℚ) (π : C →ₗ[ℚ] F) (v : Fin (n + 1) → C)
    (c : Fin (n + 1) → F →ₗ[ℚ] ℚ) (p : Fin (n + 1)) (hq : ∀ i, i ≠ p → q (π (v i)) = 0)
    (x : F) : q (pushMap π v c x) = c p x * q (π (v p)) := by
  rw [push_apply, map_sum, Finset.sum_eq_single p]
  · rw [map_smul, smul_eq_mul]
  · intro i _ hi; rw [map_smul, smul_eq_mul, hq i hi, mul_zero]
  · intro h; simp at h

/-- (c) The reading is nonzero exactly when BOTH factors are nonzero. -/
theorem read_needs_both_factors (q : F →ₗ[ℚ] ℚ) (π : C →ₗ[ℚ] F) (v : Fin (n + 1) → C)
    (c : Fin (n + 1) → F →ₗ[ℚ] ℚ) (p : Fin (n + 1)) (hq : ∀ i, i ≠ p → q (π (v i)) = 0)
    (x : F) : q (pushMap π v c x) ≠ 0 ↔ c p x ≠ 0 ∧ q (π (v p)) ≠ 0 := by
  rw [only_one_component_survives q π v c p hq x]
  constructor
  · intro h
    exact ⟨fun h0 => h (by rw [h0, zero_mul]), fun h0 => h (by rw [h0, mul_zero])⟩
  · rintro ⟨h1, h2⟩
    exact mul_ne_zero h1 h2

end Push

section RankOne

variable {F : Type*} [AddCommGroup F] [Module ℚ F]
/-- `W = f.smulRight β` keeps the line of `β`: `W^k β = (f β)^k • β`. -/
theorem smulRight_pow_beta (f : F →ₗ[ℚ] ℚ) (β : F) (k : ℕ) :
    ((LinearMap.smulRight f β : Module.End ℚ F) ^ k) β = (f β) ^ k • β := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, ih, smul_smul,
        pow_succ']

/-- The whole orbit of the rank-one word `f.smulRight β` from `z` lies in `span {z, β}`. -/
theorem smulRight_span_le (f : F →ₗ[ℚ] ℚ) (β z : F) :
    Submodule.span ℚ (Set.range (fun k => ((LinearMap.smulRight f β : Module.End ℚ F) ^ k) z)) ≤
      Submodule.span ℚ (Set.range (![z, β] : Fin 2 → F)) := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 ?_)
  intro k
  have hz : z ∈ Submodule.span ℚ (Set.range (![z, β] : Fin 2 → F)) := by
    simpa using Submodule.subset_span (R := ℚ) (s := Set.range (![z, β] : Fin 2 → F))
      (Set.mem_range_self 0)
  have hβ : β ∈ Submodule.span ℚ (Set.range (![z, β] : Fin 2 → F)) := by
    simpa using Submodule.subset_span (R := ℚ) (s := Set.range (![z, β] : Fin 2 → F))
      (Set.mem_range_self 1)
  rcases k with _ | k
  · have h : ((LinearMap.smulRight f β : Module.End ℚ F) ^ 0) z = z := by simp
    rw [h]; exact hz
  · rw [pow_succ, Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, smulRight_pow_beta]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hβ)

/-- A rank-one word is cyclic on `F` only if `finrank F ≤ 2`. -/
theorem finrank_le_two_of_cyclic_smulRight [FiniteDimensional ℚ F] (f : F →ₗ[ℚ] ℚ) (β z : F)
    (hcyc : Submodule.span ℚ (Set.range
      (fun k => ((LinearMap.smulRight f β : Module.End ℚ F) ^ k) z)) = ⊤) :
    Module.finrank ℚ F ≤ 2 := by
  classical
  have h := smulRight_span_le (F := F) f β z; rw [hcyc] at h
  have h2 := Submodule.finrank_mono (R := ℚ) h; rw [finrank_top ℚ F] at h2
  have hcard := finrank_span_le_card (R := ℚ) (Set.range (![z, β] : Fin 2 → F))
  have hcr : Fintype.card (Set.range (![z, β] : Fin 2 → F)) ≤ 2 := by
    simpa using Fintype.card_range_le (![z, β] : Fin 2 → F)
  rw [Set.toFinset_card] at hcard
  omega

end RankOne

section PushRankOne

variable {n : ℕ} {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]
/-- (d) If the residual components push to ZERO AS CLASSES, the full push is the rank-one word
`(c p).smulRight (π (v p))`: the shape of DOT's `a_* b^*(x) = d_g^p (∫_X x H^p) · π_* M^p`. -/
theorem push_eq_rank_one (π : C →ₗ[ℚ] F) (v : Fin (n + 1) → C) (c : Fin (n + 1) → F →ₗ[ℚ] ℚ)
    (p : Fin (n + 1)) (hres : ∀ i, i ≠ p → π (v i) = 0) :
    pushMap π v c = (c p).smulRight (π (v p)) := by
  ext x
  rw [push_apply, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · rw [LinearMap.smulRight_apply]
  · intro i _ hi; rw [hres i hi, smul_zero]

/-- (d) The whole orbit of the push from any seed `z` lies in `span {z, π (v p)}`. -/
theorem rank_one_span (π : C →ₗ[ℚ] F) (v : Fin (n + 1) → C) (c : Fin (n + 1) → F →ₗ[ℚ] ℚ)
    (p : Fin (n + 1)) (hres : ∀ i, i ≠ p → π (v i) = 0) (z : F) :
    Submodule.span ℚ (Set.range (fun k => ((pushMap π v c : Module.End ℚ F) ^ k) z)) ≤
      Submodule.span ℚ (Set.range (![z, π (v p)] : Fin 2 → F)) := by
  rw [push_eq_rank_one π v c p hres]
  exact smulRight_span_le (F := F) (c p) (π (v p)) z

/-- (d) DOT's canonical whole-product action is cyclic only on fibres of rank ≤ 2. -/
theorem finrank_le_two_of_cyclic [FiniteDimensional ℚ F] (π : C →ₗ[ℚ] F) (v : Fin (n + 1) → C)
    (c : Fin (n + 1) → F →ₗ[ℚ] ℚ) (p : Fin (n + 1)) (hres : ∀ i, i ≠ p → π (v i) = 0) (z : F)
    (hcyc : Submodule.span ℚ (Set.range (fun k => ((pushMap π v c : Module.End ℚ F) ^ k) z)) = ⊤) :
    Module.finrank ℚ F ≤ 2 := by
  rw [push_eq_rank_one π v c p hres] at hcyc
  exact finrank_le_two_of_cyclic_smulRight (F := F) (c p) (π (v p)) z hcyc

end PushRankOne

section Residual

variable {n : ℕ} {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]
/-- (e) Under (b) the reading sees only the `p`-component: residual classes can change freely
inside `ker q` without changing any reading. -/
theorem reading_independent_of_residual (q : F →ₗ[ℚ] ℚ) (π : C →ₗ[ℚ] F)
    (v v' : Fin (n + 1) → C) (c : Fin (n + 1) → F →ₗ[ℚ] ℚ) (p : Fin (n + 1))
    (hq : ∀ i, i ≠ p → q (π (v i)) = 0) (hq' : ∀ i, i ≠ p → q (π (v' i)) = 0)
    (hp : v' p = v p) (x : F) :
    q (pushMap π v c x) = q (pushMap π v' c x) := by
  rw [only_one_component_survives q π v c p hq x, only_one_component_survives q π v' c p hq' x, hp]

/-- Witness (`p = 1`): the residual component `i = 0` is the nonzero class `(0, 1)`, invisible
to `q = fst`; the coefficient of the surviving component is `0` (DOT: "trapped arbitrary u may
have f_H(u) = 0"); `(0, 0)` is the zero of `ℚ × ℚ`. -/
noncomputable def witC : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
noncomputable def witV : Fin 2 → ℚ × ℚ := ![(0, 1), (1, 0)]
noncomputable def witK : Fin 2 → ℚ × ℚ →ₗ[ℚ] ℚ := ![witC, 0]

/-- (e) The witness satisfies (b) at `p = 1` with a NONZERO residual class; the total reading
vanishes for every `x`, yet the pushed class is NOT zero. -/
theorem zero_reading_nonzero_residual :
    LinearMap.fst ℚ ℚ ℚ (witV 0) = 0 ∧ witV 0 ≠ (0, 0) ∧
      (∀ x : ℚ × ℚ, LinearMap.fst ℚ ℚ ℚ (pushMap LinearMap.id witV witK x) = 0) ∧
      pushMap LinearMap.id witV witK (0, 1) ≠ (0, 0) := by
  have hpush : ∀ x : ℚ × ℚ, pushMap LinearMap.id witV witK x = x.2 • (0, 1) := by
    intro x
    rw [push_apply, Fin.sum_univ_two]
    simp [witV, witK, witC]
  refine ⟨by simp [witV], by simp [witV, Prod.mk.injEq], ?_, ?_⟩
  · intro x; rw [hpush x]
    simp
  · rw [hpush (0, 1)]
    simp [Prod.mk.injEq]

end Residual

#print axioms push_apply
#print axioms only_one_component_survives
#print axioms read_needs_both_factors
#print axioms smulRight_pow_beta
#print axioms smulRight_span_le
#print axioms finrank_le_two_of_cyclic_smulRight
#print axioms push_eq_rank_one
#print axioms rank_one_span
#print axioms finrank_le_two_of_cyclic
#print axioms reading_independent_of_residual
#print axioms zero_reading_nonzero_residual

end GLMS37W07
