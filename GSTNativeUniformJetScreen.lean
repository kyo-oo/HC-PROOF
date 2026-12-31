import GSTNativeTranscendentalJetScreen
import GSTNativeTranscendentalParameterBank

/-! A single finite parameter bank avoids every full-rank affine bad-jet
system over every admissible point field, even with point-dependent pivot
partition. The geometric input is actual point-field bound and jet rank. -/
namespace GSTNativeUniformJetScreen
open Cardinal Algebra GSTNativeTranscendentalJetScreen GSTNativeTranscendentalParameterBank
open scoped BigOperators
variable {k E : Type} [Field k] [Field E] [Algebra k E]

def UniformScreen (m : ℕ) (t : Fin m → E) : Prop :=
  ∀ (F : IntermediateField k E) (n r : ℕ)
    (σ : Fin (n+1) ⊕ Fin r ≃ Fin m)
    (hn : trdeg k F ≤ (n : Cardinal))
    (A L : Fin (n+1) → Fin (n+1) → F)
    (b : Fin (n+1) → F) (B : Fin (n+1) → Fin r → F)
    (hleft : ∀ i j, ∑ l, L i l * A l j = if i = j then 1 else 0),
    ∃ i, (∑ j, (A i j : E) * t (σ (Sum.inl j))) ≠
      (b i : E) + ∑ j, (B i j : E) * t (σ (Sum.inr j))

theorem independent_bank_uniform_screen (m : ℕ) (t : Fin m → E)
    (ht : AlgebraicIndependent k t) : UniformScreen (k := k) m t := by
  intro F n r σ hn A L b B hleft
  by_contra hall
  push_neg at hall
  have h := ht.comp σ σ.injective
  exact no_full_rank_affine_jets F n r (t ∘ σ) h hn A L b B hleft hall

theorem exists_uniform_screen [Countable k] [IsAlgClosed E] [Uncountable E]
    (m : ℕ) : ∃ t : Fin m → E, AlgebraicIndependent k t ∧ UniformScreen (k := k) m t := by
  obtain ⟨t,ht⟩ := independent_finite_bank (k := k) (E := E) m
  exact ⟨t,ht,independent_bank_uniform_screen m t ht⟩

theorem exists_uniform_screen_over_finite_coeffs [Countable k] [IsAlgClosed E] [Uncountable E]
    (m r : ℕ) (coeff : Fin m → E) :
    ∃ t : Fin r → E,
      AlgebraicIndependent (IntermediateField.adjoin k (Set.range coeff)) t ∧
      UniformScreen (k := IntermediateField.adjoin k (Set.range coeff)) r t := by
  letI := countable_generated_coefficient_field (k := k) m coeff
  exact exists_uniform_screen (k := IntermediateField.adjoin k (Set.range coeff)) r

end GSTNativeUniformJetScreen
