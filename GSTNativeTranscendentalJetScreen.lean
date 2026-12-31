import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
namespace GSTNativeTranscendentalJetScreen
open Cardinal Algebra
open scoped IntermediateField.algebraAdjoinAdjoin
open scoped BigOperators

theorem adjoin_range_trdeg_le {F E : Type} [Field F] [Field E] [Algebra F E]
    (r : ℕ) (xs : Fin r → E) :
    trdeg F (IntermediateField.adjoin F (Set.range xs)) ≤ (r : Cardinal) := by
  have hr := trdeg_le_of_surjective (MvPolynomial.aeval (R := F) xs).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)
  rw [MvPolynomial.trdeg_of_isDomain, ← Algebra.adjoin_range_eq_range_aeval] at hr
  have hh := trdeg_add_eq F (Algebra.adjoin F (Set.range xs))
    (A := IntermediateField.adjoin F (Set.range xs))
  rw [trdeg_eq_zero (R := Algebra.adjoin F (Set.range xs)) (A := IntermediateField.adjoin F (Set.range xs)), add_zero] at hh
  rw [← hh]
  simpa using hr

theorem no_finite_jet_bad_field {k E : Type} [Field k] [Field E] [Algebra k E]
    (F : IntermediateField k E) (n r : ℕ)
    (t : Fin (n+1) ⊕ Fin r → E)
    (hi : AlgebraicIndependent k t)
    (hn : trdeg k F ≤ (n : Cardinal))
    (hmem : ∀ i, t (Sum.inl i) ∈
      IntermediateField.adjoin F (Set.range (fun j : Fin r => t (Sum.inr j)))) : False := by
  let G := IntermediateField.adjoin F (Set.range (fun j : Fin r => t (Sum.inr j)))
  let t' : Fin (n+1) ⊕ Fin r → G := fun i =>
    ⟨t i, by
      cases i with
      | inl i => exact hmem i
      | inr j => exact IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩⟩
  have ha : AlgebraicIndependent k t' :=
    AlgebraicIndependent.of_comp (G.val.restrictScalars k) hi
  have hsize : ((n+1+r : ℕ) : Cardinal) ≤ trdeg k G := by
    simpa [Cardinal.mk_sum, Cardinal.mk_fintype] using ha.cardinalMk_le_trdeg
  have hbound : trdeg F G ≤ (r : Cardinal) := adjoin_range_trdeg_le r _
  rw [← trdeg_add_eq k F (A := G)] at hsize
  have hlarge := hsize.trans (add_le_add hn hbound)
  simpa using hlarge
end GSTNativeTranscendentalJetScreen
namespace GSTNativeTranscendentalJetScreen
open Cardinal Algebra
open scoped BigOperators

theorem no_affine_solved_jets {k E : Type} [Field k] [Field E] [Algebra k E]
    (F : IntermediateField k E) (n r : ℕ)
    (t : Fin (n+1) ⊕ Fin r → E)
    (hi : AlgebraicIndependent k t)
    (hn : trdeg k F ≤ (n : Cardinal))
    (b : Fin (n+1) → F) (C : Fin (n+1) → Fin r → F)
    (hsol : ∀ i, t (Sum.inl i) = (b i : E) +
      ∑ j, (C i j : E) * t (Sum.inr j)) : False := by
  apply no_finite_jet_bad_field F n r t hi hn
  let G := IntermediateField.adjoin F (Set.range (fun j : Fin r => t (Sum.inr j)))
  intro i
  change t (Sum.inl i) ∈ G
  rw [hsol]
  apply G.add_mem (G.algebraMap_mem (b i))
  apply G.sum_mem
  intro j hj
  exact G.mul_mem (G.algebraMap_mem (C i j)) (IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩)

theorem no_full_rank_affine_jets {k E : Type} [Field k] [Field E] [Algebra k E]
    (F : IntermediateField k E) (n r : ℕ)
    (t : Fin (n+1) ⊕ Fin r → E)
    (hi : AlgebraicIndependent k t)
    (hn : trdeg k F ≤ (n : Cardinal))
    (A L : Fin (n+1) → Fin (n+1) → F)
    (b : Fin (n+1) → F) (B : Fin (n+1) → Fin r → F)
    (hleft : ∀ i j, ∑ l, L i l * A l j = if i = j then 1 else 0)
    (heq : ∀ i, ∑ j, (A i j : E) * t (Sum.inl j) =
      (b i : E) + ∑ j, (B i j : E) * t (Sum.inr j)) : False := by
  classical
  apply no_finite_jet_bad_field F n r t hi hn
  let G := IntermediateField.adjoin F (Set.range (fun j : Fin r => t (Sum.inr j)))
  have hr : ∀ i : Fin (n+1), (∑ j, (A i j : E) * t (Sum.inl j)) ∈ G := by
    intro i
    rw [heq]
    apply G.add_mem (G.algebraMap_mem (b i))
    apply G.sum_mem
    intro j hj
    exact G.mul_mem (G.algebraMap_mem (B i j)) (IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩)
  intro i
  change t (Sum.inl i) ∈ G
  have h : (∑ l, (L i l : E) * (∑ j, (A l j : E) * t (Sum.inl j))) ∈ G := by
    apply G.sum_mem
    intro l hl
    exact G.mul_mem (G.algebraMap_mem (L i l)) (hr l)
  have hcalc : (∑ l, (L i l : E) * (∑ j, (A l j : E) * t (Sum.inl j))) = t (Sum.inl i) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← IntermediateField.coe_mul, ← IntermediateField.coe_sum, hleft]
    simp_rw [apply_ite ((↑) : F → E), IntermediateField.coe_one, IntermediateField.coe_zero]
    simp
  simpa only [hcalc] using h
end GSTNativeTranscendentalJetScreen
