import GSTSPhysicalRepair

/-! A permanent S cutoff for DOT's dated sources. There can be arbitrarily
long gaps between births. The controller tests every dated source and uses
only the finite set of addresses which survived division. -/
noncomputable section
namespace GSTPermanentDivision.S

variable {A H I : Type*} [AddCommGroup H] [Module ℚ H]

abbrev Dated (bank : ℕ → Set A) := Σ n, {a : A // a ∈ bank n}

/-- The same finite prefix and the same packet controller work for every
future reading. A miss produces a probe combination killing every source
at every date. The width bound is on addresses, never on their dates. -/
theorem permanent_prefix (bank : ℕ → Set A) (read : A → H)
    (q : I → H →ₗ[ℚ] ℚ) (s : Finset I) (sep : Separates q s) :
    let C := Finsupp.linearCombination ℚ (fun d : Dated bank => read d.2.val)
    ∃ (N : ℕ) (U : Finset (Dated bank)) (L : H →ₗ[ℚ] Packet (Dated bank)),
      U.card ≤ s.card ∧ (∀ d ∈ U, d.1 ≤ N) ∧
      (∀ x, (L x).support ⊆ U) ∧
      (∀ n, ∀ a ∈ bank n, C (L (read a)) = read a) ∧
      ∀ x, C (L x) = x ∨
        ∃ i ∈ s, q i (defect C L x) ≠ 0 ∧
          ∀ n, ∀ a ∈ bank n, q i (defect C L (read a)) = 0 := by
  classical
  intro C
  obtain ⟨L,⟨T,U,h⟩,replay⟩ := replay_all C q s sep 0
  have every (n) (a) (ha : a ∈ bank n) : C (L (read a)) = read a := by
    let d : Dated bank := ⟨n,a,ha⟩
    have e : C (Finsupp.single d 1) = read a := by
      simp only [C,Finsupp.linearCombination_single,one_smul,d]
    simpa only [e] using replay (Finsupp.single d 1)
  refine ⟨U.sup (fun d => d.1), U,L,h.count.trans (Finset.card_le_card h.inside),
    fun d hd => Finset.le_sup (f := fun e : Dated bank => e.1) hd,?_,every,?_⟩
  · intro x d hd
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hd) (h.localize x d hn)
  · intro x
    by_cases hx : C (L x) = x
    · exact Or.inl hx
    right
    have live : ¬ ∀ i ∈ s, q i (defect C L x) = 0 := by
      intro zero
      have e := sep _ zero
      rw [defect_apply,sub_eq_zero] at e
      exact hx e.symm
    obtain ⟨i,hi⟩ := not_forall.mp live
    obtain ⟨hi,ne⟩ := Classical.not_imp.mp hi
    refine ⟨i,hi,ne,fun n a ha => ?_⟩
    rw [defect_apply,every n a ha,sub_self,map_zero]

#print axioms permanent_prefix
end GSTPermanentDivision.S
end
