import GSTSPulseGlobalMax

/-! Same-chart source and fixed-word search with no prescribed seed.
Keep the two finite budgets separate. -/
noncomputable section
namespace GSTPermanentDivision.S.Global

variable {H Z : Type*} [AddCommGroup H] [Module ℚ H] [AddCommGroup Z] [Module ℚ Z]
  {r : ℕ} (F : Z →ₗ[ℚ] H) (read : Fin r → H →ₗ[ℚ] ℚ)

theorem seed_ticks (A : H →ₗ[ℚ] H) (i : ℕ) :
    bound 1 (fun z => A^[i] (F z)) := by
  induction i with
  | zero =>
    change bound 1 (fun z => F z)
    rw [bound]
    intro a
    rw [bound]
    intro x y
    simp [wave]
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact mapped ih A

theorem seed_bound (A : H →ₗ[ℚ] H) :
    bound r (fun z => receipt (F z) read A) := by
  unfold receipt
  simp only [Matrix.det_apply',Matrix.of_apply]
  refine total Finset.univ _ (fun σ : Equiv.Perm (Fin r) => fun z : Z =>
    ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : Fin r, read (σ i) (A^[i.val] (F z))) ?_
  intro σ
  have h := product Finset.univ (fun _ : Fin r => (1 : ℕ))
    (fun j (z : Z) => read (σ j) (A^[j.val] (F z)))
    (fun j => mapped (seed_ticks F A j.val) (read (σ j)))
  have e : (∑ _j : Fin r, (1 : ℕ)) = r := by simp
  rw [e] at h
  exact mapped h (LinearMap.lsmul ℚ ℚ ((Equiv.Perm.sign σ : ℤ) : ℚ))

/-- Search the actual input carrier Z before taking its class. Bank
membership does not require matching a target vector. -/
theorem joint_test (D : Set Z) (S : Set (H →ₗ[ℚ] H)) :
    (∃ z ∈ Submodule.span ℚ D, ∃ A ∈ Submodule.span ℚ S, receipt (F z) read A ≠ 0) ↔
    ∃ (v : List Z) (w : List (H →ₗ[ℚ] H)),
      v.length ≤ r ∧ (∀ a ∈ v, a ∈ D) ∧
      w.length ≤ ∑ j : Fin r, j.val ∧ (∀ B ∈ w, B ∈ S) ∧
      receipt (F v.sum) read w.sum ≠ 0 := by
  classical
  constructor
  · rintro ⟨z,hz,A,hA,hit⟩
    have seeds : ∃ v : List Z, v.length ≤ r ∧ (∀ a ∈ v, a ∈ D) ∧
        receipt (F v.sum) read A ≠ 0 := by
      by_contra no
      apply hit
      apply grid (seed_bound F read A) D _ z hz
      intro v short good
      by_contra h
      exact no ⟨v,short,good,h⟩
    obtain ⟨v,hv,good,ok⟩ := seeds
    obtain ⟨w,hw,letters,test⟩ := (global_test (F v.sum) read S).mp ⟨A,hA,ok⟩
    exact ⟨v,w,hv,good,hw,letters,test⟩
  · rintro ⟨v,w,_,good,hw,letters,test⟩
    exact ⟨v.sum,(Submodule.span ℚ D).list_sum_mem
      (fun a h => Submodule.subset_span (good a h)),
      (global_test (F v.sum) read S).mpr ⟨w,hw,letters,test⟩⟩

#print axioms joint_test
end GSTPermanentDivision.S.Global
end
