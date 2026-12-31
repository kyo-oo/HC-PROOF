import Mathlib.FieldTheory.IsAlgClosed.Classification
namespace GSTNativeTranscendentalParameterBank
open Cardinal

theorem independent_finite_bank {k E : Type} [Field k] [Field E] [Algebra k E]
    [IsAlgClosed E] [Countable k] [Uncountable E] (m : ℕ) :
    ∃ t : Fin m → E, AlgebraicIndependent k t := by
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' k E
  have he : #E = #ι :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' x hx
      (Cardinal.mk_le_aleph0) (Cardinal.aleph0_lt_mk)
  have hh : #(Fin m) ≤ #ι := by
    rw [← he]
    exact (show #(Fin m) ≤ ℵ₀ by simp).trans (Cardinal.aleph0_lt_mk.le)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hh
  exact ⟨x ∘ f,hx.1.comp f f.injective⟩
theorem countable_generated_coefficient_field {k E : Type} [Field k] [Field E]
    [Algebra k E] [Countable k] (m : ℕ) (coeff : Fin m → E) :
    Countable (IntermediateField.adjoin k (Set.range coeff)) := by
  let f : MvPolynomial (Fin m) k × MvPolynomial (Fin m) k →
      IntermediateField.adjoin k (Set.range coeff) := fun q =>
    ⟨MvPolynomial.aeval coeff q.1 / MvPolynomial.aeval coeff q.2,
      (IntermediateField.mem_adjoin_range_iff k coeff _).mpr ⟨q.1,q.2,rfl⟩⟩
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨r,s,hs⟩ := (IntermediateField.mem_adjoin_range_iff k coeff _).mp x.2
    exact ⟨(r,s),Subtype.ext hs.symm⟩
  letI : Countable (MvPolynomial (Fin m) k) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (by simp))
  exact hs.countable

theorem independent_over_finite_coeffs {k E : Type} [Field k] [Field E]
    [Algebra k E] [Countable k] [IsAlgClosed E] [Uncountable E]
    (m r : ℕ) (coeff : Fin m → E) :
    ∃ t : Fin r → E, AlgebraicIndependent (IntermediateField.adjoin k (Set.range coeff)) t := by
  letI := countable_generated_coefficient_field (k := k) m coeff
  exact independent_finite_bank (k := IntermediateField.adjoin k (Set.range coeff)) r
end GSTNativeTranscendentalParameterBank
