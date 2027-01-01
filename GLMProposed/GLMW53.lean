import Mathlib

/-!
# GLM-PROPOSED (Wave 5, worker 3) — the stop of the native orbit growth is a rank statement

GLM-PROPOSED, UNCHECKED: no Lean toolchain was run on this file.  Mathlib only
(mathlib4 v4.33.0-rc2, the revision pinned by HC-PROOF's lakefile.toml).

Abstract transcription of the owner's S-construction (HC-PROOF, branch glm53/universal-gst-word):
`past` = `GSTSPulseWord.past` (GSTSPulseWord.lean:12); `Respects` = `GSTSPulseWord.respects` (:15);
`Fresh` = the conjunct `∀ i < n, x (i+1) ∉ past x i` of `S.grow_original` (GSTSOriginalWord.lean:72),
the hypothesis `fresh` of `GSTQuantaFluxClosure.past_bound` (:19) and `.last_read` (:40);
`Live` = GSTSPulseWord.lean:136; `Stopped` = the second disjunct of `S.grow` (:137), for all words.

Results (GLM-PROPOSED, Mathlib only, no `sorry`):
* `finrank_past_eq`        : `x 0 ≠ 0` and fresh pulses give `finrank ℚ (past x n) = n + 1`
                             (sharpens `past_bound`'s `n ≤ finrank ℚ U`, GSTQuantaFluxClosure.lean:20).
* `budget_never_reached`   : with the owner's `budget = finrank ℚ U + 1` (GSTQuantaFluxClosure.lean:90)
                             the disjunct `n = budget` of `grow` is impossible.
* `stopped_of_eq_top`      : when `past x n = U` the stop is forced for every word preserving `U`.
* `krylov_eq_past`         : at the stop, the Krylov span of the final word IS `past x n`.
* `cyclic_iff_finrank`     : the final word is cyclic on `U` exactly when `n + 1 = finrank ℚ U`.
* `stopped_state`          : otherwise a read `q` is blind on the orbit and on the image of every
                             order-respecting word at `x n`, sees a pivot outside `past x n`, is
                             unchanged by subtracting any old packet, and `n + 1 < finrank ℚ U`.
* `orbit_fresh_le_finrank` : a word whose orbit spans rank `r` produces at most `r - 1` fresh pulses.

Termination is a rank statement.  Nothing here extinguishes `q`: that needs a word that does not
respect the order (the owner's `FinalPush`, GSTQuantaFluxClosure.lean:141-145), a hypothesis of
`close_weight`, not a theorem.
-/

namespace GLMW5_3

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- `GSTSPulseWord.past`. -/
def past (x : ℕ → F) (i : ℕ) : Submodule ℚ F :=
  Submodule.span ℚ {y | ∃ j ≤ i, x j = y}

/-- Fresh pulses. -/
def Fresh (x : ℕ → F) (n : ℕ) : Prop := ∀ i < n, x (i+1) ∉ past x i

/-- `GSTSPulseWord.respects`: the word follows the pulse order up to old packets. -/
def Respects (x : ℕ → F) (n : ℕ) (A : F →ₗ[ℚ] F) : Prop :=
  ∀ i < n, ∃ q : ℚ, A (x i) - q • x (i+1) ∈ past x i

/-- The word moves every earlier pulse out of its own past. -/
def Live (x : ℕ → F) (n : ℕ) (A : F →ₗ[ℚ] F) : Prop := ∀ i < n, A (x i) ∉ past x i

/-- The stopped-state alternative of `grow`. -/
def Stopped (x : ℕ → F) (n : ℕ) : Prop :=
  ∀ B : F →ₗ[ℚ] F, Respects x n B → B (x n) ∈ past x n

/-! ### The past -/

/-- A nonzero vector of a rational vector space is seen by some linear functional. -/
theorem exists_functional_ne_zero {M : Type*} [AddCommGroup M] [Module ℚ M] {z : M}
    (hz : z ≠ 0) : ∃ φ : M →ₗ[ℚ] ℚ, φ z ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ M
  have hr : b.repr z ≠ 0 := fun h => hz (b.repr.map_eq_zero_iff.mp h)
  have hs : (b.repr z).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
  let i := hs.choose
  have hi : (b.repr z) i ≠ 0 := Finsupp.mem_support_iff.mp hs.choose_spec
  refine ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, ?_⟩
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply]
  exact hi

/-- A vector outside a rational submodule `K` is seen by a functional that kills `K`. -/
theorem exists_functional_vanishing_on {M : Type*} [AddCommGroup M] [Module ℚ M]
    (K : Submodule ℚ M) {α : M} (hα : α ∉ K) :
    ∃ q : M →ₗ[ℚ] ℚ, (∀ z ∈ K, q z = 0) ∧ q α ≠ 0 := by
  classical
  have h0 : (Submodule.mkQ K α : M ⧸ K) ≠ 0 := by
    intro h
    exact hα ((Submodule.Quotient.mk_eq_zero K).mp h)
  obtain ⟨φ, hφ⟩ := exists_functional_ne_zero (M := M ⧸ K) h0
  refine ⟨φ.comp (Submodule.mkQ K), ?_, ?_⟩
  · intro z hz
    have hz0 : Submodule.mkQ K z = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hz
    rw [LinearMap.comp_apply, hz0, map_zero]
  · rw [LinearMap.comp_apply]
    exact hφ

theorem past_mono (x : ℕ → F) {i j : ℕ} (h : i ≤ j) : past x i ≤ past x j := by
  apply Submodule.span_mono
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans h, rfl⟩

theorem past_zero (x : ℕ → F) : past x 0 = ℚ ∙ x 0 := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    have hj0 : j = 0 := by omega
    rw [hj0]
    exact Submodule.mem_span_singleton_self _
  · rw [Submodule.span_le]
    rintro _ rfl
    exact Submodule.subset_span ⟨0, le_rfl, rfl⟩

theorem past_lt_past (x : ℕ → F) {i : ℕ} (h : x (i+1) ∉ past x i) : past x i < past x (i+1) :=
  lt_of_le_not_ge (past_mono x (Nat.le_succ i))
    (fun le => h (le (Submodule.subset_span ⟨i+1, le_rfl, rfl⟩)))

/-- `past x (i+1)` is `past x i` plus the one new pulse. -/
theorem past_succ (x : ℕ → F) (i : ℕ) : past x (i+1) = past x i ⊔ ℚ ∙ x (i+1) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    by_cases h : j < i + 1
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, Nat.le_of_lt_succ h, rfl⟩)
    · have hj' : j = i + 1 := by omega
      rw [hj']
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · apply sup_le
    · apply Submodule.span_mono
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, hj.trans (Nat.le_succ i), rfl⟩
    · intro v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i+1, le_rfl, rfl⟩)

/-- The owner's `reserve_scale` (GSTSPulseWord.lean:18-20). -/
theorem reserve_scale {P : Submodule ℚ F} {q : ℚ} (hq : q ≠ 0) {v : F} (hv : q • v ∈ P) : v ∈ P := by
  simpa only [smul_smul, inv_mul_cancel₀ hq, one_smul] using P.smul_mem q⁻¹ hv

/-! ### The rank of the stop -/

/-- Exact rank of the past: fresh pulses from a nonzero seed are independent. -/
theorem finrank_past_eq (x : ℕ → F) (h0 : x 0 ≠ 0) {n : ℕ} (hf : Fresh x n)
    {U : Submodule ℚ F} [FiniteDimensional ℚ U] (hU : past x n ≤ U) :
    Module.finrank ℚ (past x n) = n + 1 := by
  have key : ∀ i ≤ n, Module.finrank ℚ (past x i) = i + 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      haveI : FiniteDimensional ℚ (past x i) :=
        Submodule.finiteDimensional_of_le ((past_mono x hi).trans hU)
      cases i with
      | zero =>
          show Module.finrank ℚ (past x 0) = 1
          rw [past_zero x, finrank_span_singleton h0]
      | succ i =>
          -- Every submodule entering the rank bookkeeping below sits inside `U`.
          have hi_le : i ≤ n := by omega
          have h_i : past x i ≤ U := (past_mono x hi_le).trans hU
          have hleU : past x (i+1) ≤ U := (past_mono x hi).trans hU
          have hxU : x (i+1) ∈ U := hleU (Submodule.subset_span ⟨i+1, le_rfl, rfl⟩)
          have hsingle : (ℚ ∙ x (i+1)) ≤ U :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxU)
          haveI : FiniteDimensional ℚ (past x i) := Submodule.finiteDimensional_of_le h_i
          haveI : FiniteDimensional ℚ (past x (i+1)) := Submodule.finiteDimensional_of_le hleU
          haveI : FiniteDimensional ℚ (ℚ ∙ x (i+1)) :=
            Submodule.finiteDimensional_of_le hsingle
          haveI : FiniteDimensional ℚ ↥(past x i ⊔ (ℚ ∙ x (i+1)) : Submodule ℚ F) :=
            Submodule.finiteDimensional_of_le (sup_le (α := Submodule ℚ F) h_i hsingle)
          have prev : Module.finrank ℚ (past x i) = i + 1 :=
            ih i (Nat.lt_succ_self i) (by omega)
          have hlt : past x i < past x (i+1) := past_lt_past x (hf i (by omega))
          have hne : x (i+1) ≠ 0 := by
            intro e
            exact hf i (by omega) (by rw [e]; exact Submodule.zero_mem _)
          -- `past x i < past x (i+1)` is a strict rank increase; `prev` names the smaller rank.
          have lower : i + 1 < Module.finrank ℚ (past x (i+1)) := by
            have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
            rw [prev] at hlt'
            exact hlt'
          have upper : Module.finrank ℚ (past x (i+1)) ≤ i + 1 + 1 := by
            have hle : past x (i+1) ≤ past x i ⊔ ℚ ∙ x (i+1) := le_of_eq (past_succ x i)
            have hsup := Submodule.finrank_add_le_finrank_add_finrank (past x i) (ℚ ∙ x (i+1))
            rw [prev, finrank_span_singleton hne] at hsup
            exact (Submodule.finrank_mono hle).trans hsup
          omega
  exact key n le_rfl

/-- With the owner's budget `finrank ℚ U + 1` the run never stops through `n = budget`. -/
theorem budget_never_reached (x : ℕ → F) (n : ℕ) (h0 : x 0 ≠ 0) (hf : Fresh x n)
    {U : Submodule ℚ F} [FiniteDimensional ℚ U] (hU : past x n ≤ U) :
    n ≠ Module.finrank ℚ U + 1 := by
  have h1 := finrank_past_eq x h0 hf hU
  have h2 := Submodule.finrank_mono hU
  omega

/-- When the dimension bound is reached the stop is forced for every word preserving `U`. -/
theorem stopped_of_eq_top (x : ℕ → F) (n : ℕ) {U : Submodule ℚ F} (hU : past x n = U)
    (B : F →ₗ[ℚ] F) (keep : ∀ v ∈ U, B v ∈ U) : B (x n) ∈ past x n := by
  have hx : x n ∈ U := by rw [← hU]; exact Submodule.subset_span ⟨n, le_rfl, rfl⟩
  have hb := keep (x n) hx
  rw [← hU] at hb
  exact hb

/-! ### The stopped state -/

/-- At the stop the Krylov span of the final word is exactly `past x n`
(the two inclusions of `S.advance`, GSTSPulseWord.lean:105-127, and its converse). -/
theorem krylov_eq_past (x : ℕ → F) (n : ℕ) (T : F →ₗ[ℚ] F)
    (r : Respects x n T) (l : Live x n T) (stop : T (x n) ∈ past x n) :
    Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] (x 0))) = past x n := by
  let K := Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] (x 0)))
  have hK : ∀ v ∈ K, T v ∈ K := by
    intro v hv
    refine Submodule.span_induction (fun w hw => ?_) ?_ ?_ ?_ hv
    · obtain ⟨j, rfl⟩ := hw
      have hmem : T^[j+1] (x 0) ∈ K := Submodule.subset_span ⟨j+1, rfl⟩
      rwa [Function.iterate_succ_apply'] at hmem
    · simp
    · intro u w _ _ hu hw
      rw [LinearMap.map_add]
      exact Submodule.add_mem _ hu hw
    · intro a u _ hu
      rw [LinearMap.map_smul]
      exact Submodule.smul_mem _ _ hu
  have hP : ∀ v ∈ past x n, T v ∈ past x n := by
    intro v hv
    refine Submodule.span_induction (fun w hw => ?_) ?_ ?_ ?_ hv
    · obtain ⟨j, hj, rfl⟩ := hw
      by_cases hn : j = n
      · rw [hn]; exact stop
      · obtain ⟨q, hq⟩ := r j (by omega)
        have h1 : T (x j) - q • x (j+1) ∈ past x n := (past_mono x (by omega)) hq
        have h2 : q • x (j+1) ∈ past x n :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j+1, by omega, rfl⟩)
        rw [← sub_add_cancel (T (x j)) (q • x (j+1))]
        exact Submodule.add_mem _ h1 h2
    · simp
    · intro u w _ _ hu hw
      rw [LinearMap.map_add]
      exact Submodule.add_mem _ hu hw
    · intro a u _ hu
      rw [LinearMap.map_smul]
      exact Submodule.smul_mem _ _ hu
  have orbit : ∀ j, T^[j] (x 0) ∈ past x n := by
    intro j
    induction j with
    | zero => exact Submodule.subset_span ⟨0, Nat.zero_le n, rfl⟩
    | succ j ih => rw [Function.iterate_succ_apply']; exact hP _ ih
  have pulses : ∀ i ≤ n, x i ∈ K := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      cases i with
      | zero => exact Submodule.subset_span ⟨0, rfl⟩
      | succ i =>
          obtain ⟨q, hq⟩ := r i (by omega)
          have hxi : x i ∈ K := ih i (Nat.lt_succ_self i) (by omega)
          have hKpast : past x i ≤ K := by
            apply Submodule.span_le.2
            rintro _ ⟨j, hj, rfl⟩
            exact ih j (by omega) (by omega)
          have hne : q ≠ 0 := by
            intro e
            apply l i (by omega)
            simpa only [e, zero_smul, sub_zero] using hq
          have hsub : q • x (i+1) ∈ K := by
            simpa only [sub_sub_cancel] using K.sub_mem (hK _ hxi) (hKpast hq)
          exact reserve_scale hne hsub
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    exact orbit j
  · apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    exact pulses j hj

/-- Cyclicity of the final word on `U` is the rank statement `n + 1 = finrank ℚ U`. -/
theorem cyclic_iff_finrank (x : ℕ → F) (n : ℕ) (T : F →ₗ[ℚ] F) (h0 : x 0 ≠ 0) (hf : Fresh x n)
    (r : Respects x n T) (l : Live x n T) (stop : T (x n) ∈ past x n)
    {U : Submodule ℚ F} [FiniteDimensional ℚ U] (hU : past x n ≤ U) :
    Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] (x 0))) = U ↔ Module.finrank ℚ U = n + 1 := by
  have eq := krylov_eq_past x n T r l stop
  have hrank := finrank_past_eq x h0 hf hU
  constructor
  · intro h
    rw [eq] at h
    have h2 : Module.finrank ℚ (past x n) = Module.finrank ℚ U := by rw [h]
    exact h2.symm.trans hrank
  · intro h
    rw [eq]
    exact Submodule.eq_of_le_of_finrank_eq hU (by rw [hrank]; exact h.symm)

/-- The stopped state below the dimension bound (the abstract shape of
`GSTQuantaFluxClosure.Blocked`, :75-79, without the geometric `licensed`/`Quiet`). -/
theorem stopped_state (x : ℕ → F) (n : ℕ) (T : F →ₗ[ℚ] F) (h0 : x 0 ≠ 0) (hf : Fresh x n)
    (r : Respects x n T) (l : Live x n T) (stop : Stopped x n)
    {U : Submodule ℚ F} [FiniteDimensional ℚ U] (hU : past x n ≤ U)
    {α : F} (hαU : α ∈ U) (hα : α ∉ past x n) :
    ∃ q : F →ₗ[ℚ] ℚ,
      (∀ j, q (T^[j] (x 0)) = 0) ∧
      (∀ B : F →ₗ[ℚ] F, Respects x n B → q (B (x n)) = 0) ∧
      q α ≠ 0 ∧
      (∀ p ∈ past x n, q (α - p) = q α) ∧
      n + 1 < Module.finrank ℚ U := by
  have hPn : past x n ≠ U := fun e => hα (by rw [e]; exact hαU)
  have hlt : past x n < U := lt_of_le_of_ne hU hPn
  have eq := krylov_eq_past x n T r l (stop T r)
  obtain ⟨q, hq0, hq⟩ := exists_functional_vanishing_on (past x n) hα
  have blind : ∀ v ∈ past x n, q v = 0 := hq0
  refine ⟨q, ?_, ?_, hq, ?_, ?_⟩
  · intro j
    refine blind _ ?_
    rw [← eq]
    exact Submodule.subset_span ⟨j, rfl⟩
  · intro B hB
    exact blind _ (stop B hB)
  · intro p hp
    rw [map_sub, blind p hp, sub_zero]
  · have h1 := finrank_past_eq x h0 hf hU
    have h2 : Module.finrank ℚ (past x n) < Module.finrank ℚ U :=
      Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- A word whose orbit spans a space of rank `r` produces at most `r - 1` fresh pulses
after its seed: the orbit stops being fresh after at most `r` steps. -/
theorem orbit_fresh_le_finrank (T : F →ₗ[ℚ] F) (z : F) (hz : z ≠ 0) (n : ℕ)
    (hf : Fresh (fun j : ℕ => T^[j] z) n)
    [FiniteDimensional ℚ (Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] z)))] :
    n + 1 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] z))) := by
  have h0 : (fun j : ℕ => T^[j] z) 0 ≠ 0 := by simpa using hz
  have hle : past (fun j : ℕ => T^[j] z) n ≤
      Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] z)) := by
    apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  have h1 := finrank_past_eq (fun j : ℕ => T^[j] z) h0 hf hle
  have h2 := Submodule.finrank_mono hle
  omega

#print axioms past_lt_past
#print axioms finrank_past_eq
#print axioms budget_never_reached
#print axioms stopped_of_eq_top
#print axioms krylov_eq_past
#print axioms cyclic_iff_finrank
#print axioms stopped_state
#print axioms orbit_fresh_le_finrank

end GLMW5_3
