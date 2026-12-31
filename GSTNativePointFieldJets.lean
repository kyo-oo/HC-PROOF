import GSTNativeTranscendentalJetScreen
import GSTNativeTranscendentalParameterBank
import GSTNativeAffineDerivationJets
import GSTNativeUnitJetBank

/-! Point-field dimension receipt from n parameters and algebraic
coordinates. This connects finite coordinate generation with the exact
transcendental screen. No arbitrary variety is assumed to satisfy the
receipt without proving its actual chart presentation. -/
namespace GSTNativePointFieldJets
open Cardinal Algebra GSTNativeTranscendentalJetScreen

theorem point_field_trdeg_le {k F : Type} [Field k] [Field F] [Algebra k F]
    (n : ℕ) (x : Fin n → F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) F] :
    trdeg k F ≤ (n : Cardinal) := by
  rw [← trdeg_add_eq k (IntermediateField.adjoin k (Set.range x)) (A := F)]
  rw [trdeg_eq_zero (R := IntermediateField.adjoin k (Set.range x)) (A := F),add_zero]
  exact adjoin_range_trdeg_le n x

theorem screen_at_algebraic_coordinate_point {k E : Type} [Field k] [Field E] [Algebra k E]
    (F : IntermediateField k E) (n r : ℕ) (x : Fin n → F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) F]
    (t : Fin (n+1) ⊕ Fin r → E)
    (hi : AlgebraicIndependent k t)
    (A L : Fin (n+1) → Fin (n+1) → F)
    (b : Fin (n+1) → F) (B : Fin (n+1) → Fin r → F)
    (hleft : ∀ i j, ∑ l, L i l * A l j = if i = j then 1 else 0)
    (heq : ∀ i, ∑ j, (A i j : E) * t (Sum.inl j) =
      (b i : E) + ∑ j, (B i j : E) * t (Sum.inr j)) : False :=
  no_full_rank_affine_jets F n r t hi (point_field_trdeg_le n x) A L b B hleft heq

end GSTNativePointFieldJets
