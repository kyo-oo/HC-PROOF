import GSTNativeActualPencilScreen

/-! # Point-local source screen
The transcendence obstruction only requires the intrinsic tangent rank at
the particular point. No common component dimension or chart-wide bound is
needed. The rank bound is independently proved from the finite model. -/
noncomputable section
namespace GSTNativePointRankScreen
open AlgebraicGeometry CategoryTheory Cardinal Algebra
open GSTNativeActualPencilScreen
open scoped BigOperators
variable {X : Scheme.{0}} {k E : Type} [Field k] [Field E] [Algebra k E]

structure PointRankReceipt (m : ℕ) (p : Spec (.of E) ⟶ X) where
  model : ActualPointModel (k := k) p
  n : ℕ
  pointRank : trdeg k model.pointField ≤ (n : Cardinal)
  W : Matrix (Fin (n+1)) (Fin m) model.pointField
  b : Fin (n+1) → model.pointField
  fullJet : Function.Surjective (W.map model.pointField.val).mulVec

theorem PointRankReceipt.ofChartRank {m : ℕ} {p : Spec (.of E) ⟶ X}
    (R : ActualJetReceipt (k := k) m p) :
    Nonempty (PointRankReceipt (k := k) m p) :=
  ⟨⟨R.model,R.n,R.model.local_field_dimension R.n R.localDim,R.W,R.b,R.fullJet⟩⟩

/-- A single fixed parameter perturbation avoids all points in every sample,
including on a disjoint union of smooth components of different dimensions.
Only a genuine point-local rank certificate is consumed. -/
theorem simultaneous_pointRank_screen
    [Countable k] [IsAlgClosed E] [Uncountable E]
    (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f]
    {S : Type} (m : ℕ) (B : Set X) (hB : IsClosed B)
    (J : S → (Fin m → E) → Set X)
    (hJ : ∀ s t, IsClosed (J s t))
    (hjet : ∀ (p : Spec (.of E) ⟶ X), p ≫ f = 𝟙 _ →
      p (IsLocalRing.closedPoint E) ∉ B → ∀ s : S,
      ∃ R : PointRankReceipt (k := k) m p,
      ∀ t, p (IsLocalRing.closedPoint E) ∈ J s t →
        ∀ i, (∑ j, (R.W i j : E) * t j) = (R.b i : E)) :
    ∃ t : Fin m → E, AlgebraicIndependent k t ∧ ∀ s, J s t ⊆ B := by
  obtain ⟨t,hind,hs⟩ := GSTNativeUniformJetScreen.exists_uniform_screen (k := k) (E := E) m
  refine ⟨t,hind,?_⟩
  intro s
  apply GSTNativeClosedPointScreen.support_le_bank_of_K_point_screen f _ B (hJ s t) hB
  intro p hp hj
  by_contra hb
  obtain ⟨R,hR⟩ := hjet p hp hb s
  exact no_bad_jet_of_actual_full_rank t hs R.model.pointField
    R.pointRank R.W R.b R.fullJet (hR t hj)

/-- Equivalent screen for a point field presented by its exact residue-field
embedding. No need to rewrite that embedding as an intermediate-field adjoin
inside the universal parameter contradiction. -/
theorem simultaneous_residue_point_screen
    [Countable k] [IsAlgClosed E] [Uncountable E]
    (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f]
    {S : Type} (m : ℕ) (B : Set X) (hB : IsClosed B)
    (J : S → (Fin m → E) → Set X)
    (hJ : ∀ s t, IsClosed (J s t))
    (hjet : ∀ (p : Spec (.of E) ⟶ X), p ≫ f = 𝟙 _ →
      p (IsLocalRing.closedPoint E) ∉ B → ∀ s : S,
      ∃ (F : IntermediateField k E) (n : ℕ),
      trdeg k F ≤ (n : Cardinal) ∧
      ∃ (W : Matrix (Fin (n+1)) (Fin m) F) (b : Fin (n+1) → F),
      Function.Surjective (W.map F.val).mulVec ∧
      ∀ t, p (IsLocalRing.closedPoint E) ∈ J s t →
        ∀ i, (∑ j, (W i j : E) * t j) = (b i : E)) :
    ∃ t : Fin m → E, AlgebraicIndependent k t ∧ ∀ s, J s t ⊆ B := by
  obtain ⟨t,hind,hs⟩ := GSTNativeUniformJetScreen.exists_uniform_screen (k := k) (E := E) m
  refine ⟨t,hind,?_⟩
  intro s
  apply GSTNativeClosedPointScreen.support_le_bank_of_K_point_screen f _ B (hJ s t) hB
  intro p hp hj
  by_contra hb
  obtain ⟨F,n,hr,W,b,hfull,hR⟩ := hjet p hp hb s
  exact no_bad_jet_of_actual_full_rank t hs F hr W b hfull (hR t hj)

#print axioms simultaneous_residue_point_screen
#print axioms simultaneous_pointRank_screen
end GSTNativePointRankScreen
