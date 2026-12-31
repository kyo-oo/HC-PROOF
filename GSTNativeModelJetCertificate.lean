import GSTNativeActualModelJets
import GSTNativePointTangentRank

/-! Native finite model to the exact point-specific matrix certificate. -/
noncomputable section
namespace GSTNativeModelJetCertificate
open Algebra Cardinal GSTNativeAffineDerivationJets GSTNativeActualModelJets
open GSTNativeActualPencilScreen GSTNativePointTangentRank
open scoped TensorProduct BigOperators
variable {k E A : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
  [CommRing A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
  [Algebra A E] [IsScalarTower E A E] [SMulCommClass A E E]

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
variable (P : Algebra.Presentation E A ι σ) [P.HasCoeffs k]

theorem modelToActual_eq_rankModel :
    modelToActual (k:=k) P = commonModelToActual (k:=k) P := by
  ext x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [modelToActual_mk]
  change _ = MvPolynomial.aeval P.val q
  rw [MvPolynomial.aeval_map_algebraMap]

theorem rank_bound (d : ℕ) (D : Module.Basis (Fin d) E (Tangent (K:=E) (A:=A))) :
    trdeg k (IntermediateField.adjoin k (Set.range (modelEval (k:=k) P))) ≤ (d : Cardinal) := by
  letI : Algebra.FiniteType E A := P.finiteType
  have hr := actual_chart_point_rank_bound (k:=k) P (IsScalarTower.toAlgHom E A E)
  rw [← modelToActual_eq_rankModel (k:=k) P] at hr
  have hAlg : (IsScalarTower.toAlgHom E A E).toRingHom.toAlgebra = ‹Algebra A E› :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [hAlg] at hr
  rw [tangent_dual_rank E A, Module.finrank_eq_card_basis D, Fintype.card_fin] at hr
  exact hr

/-- The full jet matrix certificate is obtained using the descended
basis, including the prescribed sample's actual value and tangent RHS. -/
theorem point_jet_certificate {m : ℕ} (g : Fin m → A) (f : A)
    (hg : ∀ j, ∃ q : P.ModelOfHasCoeffs k, modelToActual (k:=k) P q = g j)
    (hf : ∃ q : P.ModelOfHasCoeffs k, modelToActual (k:=k) P q = f)
    (hjets : ∀ v : E, ∀ φ : Tangent (K := E) (A := A) →ₗ[E] E,
      ∃ c : Fin m → E, (∑ j, c j * algebraMap A E (g j)) = v ∧
        ∀ d, φ d = ∑ j, c j * d (g j)) :
    ∃ (F : IntermediateField k E) (n : ℕ),
      trdeg k F ≤ (n : Cardinal) ∧
      ∃ (W : Matrix (Fin (n+1)) (Fin m) F) (b : Fin (n+1) → F),
      Function.Surjective (W.map F.val).mulVec ∧
      ∀ t : Fin m → E,
        algebraMap A E f + (∑ j, algebraMap A E (g j) * t j) = 0 →
        (∀ d : Tangent (K:=E) (A:=A), d f + (∑ j, d (g j) * t j) = 0) →
        ∀ i, (∑ j, (W i j : E) * t j) = (b i : E) := by
  obtain ⟨n,D,hD⟩ := actual_model_jet_basis_on_model (k:=k) P
  let F := IntermediateField.adjoin k (Set.range (modelEval (k:=k) P))
  have hvalue (j : Fin m) : algebraMap A E (g j) ∈ F := by
    obtain ⟨q,hq⟩ := hg j
    rw [← hq]
    exact (hD q).1
  have hderiv (i : Fin n) (j : Fin m) : D i (g j) ∈ F := by
    obtain ⟨q,hq⟩ := hg j
    rw [← hq]
    exact (hD q).2 i
  obtain ⟨q,hq⟩ := hf
  have hv : algebraMap A E f ∈ F := by rw [← hq]; exact (hD q).1
  have hd (i : Fin n) : D i f ∈ F := by rw [← hq]; exact (hD q).2 i
  let W := actualRestrictedJetMatrix F g D hvalue hderiv
  let b : Fin (n+1) → F := fun i => Fin.cases ⟨-(algebraMap A E f), F.neg_mem hv⟩
    (fun l => ⟨-(D l f), F.neg_mem (hd l)⟩) i
  refine ⟨F,n,rank_bound P n D,W,b,actualRestrictedJetMatrix_full F g D hvalue hderiv hjets,?_⟩
  intro t ht hd' i
  refine Fin.cases ?_ (fun l => ?_) i
  · change (∑ j, algebraMap A E (g j) * t j) = -(algebraMap A E f)
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using ht)
  · change (∑ j, D l (g j) * t j) = -(D l f)
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hd' (D l))

end GSTNativeModelJetCertificate

namespace GSTNativeModelJetCertificate
open GSTNativeCommonCoefficientModel GSTNativeAffineDerivationJets GSTNativeActualModelJets Algebra Cardinal
open scoped TensorProduct BigOperators
variable {E : Type} [Field E] [CharZero E]
variable {I J : Type} [Finite I] [Finite J]
variable {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra E (A i)]
variable {n m : I → ℕ}
variable (P : ∀ i, Algebra.Presentation E (A i) (Fin (n i)) (Fin (m i)))
variable (r : ∀ i, J → MvPolynomial (Fin (n i)) E)
variable (extra : Set E) (i : I)
variable [Algebra (A i) E] [IsScalarTower E (A i) E] [SMulCommClass (A i) E E]

/-- A common finite coefficient bank pays the exact point-field rank,
all value/derivative membership and the bad-jet equations for every
sample. The only geometric input is genuine full value+tangent jets. -/
theorem common_bank_point_jet_certificate {c : ℕ} (jbank : Fin c → J) (jsample : J)
    (hjets : ∀ v : E, ∀ φ : Tangent (K:=E) (A:=A i) →ₗ[E] E,
      ∃ t : Fin c → E,
        (∑ j, t j * algebraMap (A i) E (MvPolynomial.aeval (P i).val (r i (jbank j)))) = v ∧
        ∀ d, φ d = ∑ j, t j * d (MvPolynomial.aeval (P i).val (r i (jbank j)))) :
    let k := commonField P r extra
    let g := fun j => MvPolynomial.aeval (P i).val (r i (jbank j))
    let f := MvPolynomial.aeval (P i).val (r i jsample)
    ∃ (F : IntermediateField k E) (d : ℕ),
      trdeg k F ≤ (d : Cardinal) ∧
      ∃ (W : Matrix (Fin (d+1)) (Fin c) F) (b : Fin (d+1) → F),
      Function.Surjective (W.map F.val).mulVec ∧
      ∀ t : Fin c → E,
        algebraMap (A i) E f + (∑ j, algebraMap (A i) E (g j) * t j) = 0 →
        (∀ δ : Tangent (K:=E) (A:=A i), δ f + (∑ j, δ (g j) * t j) = 0) →
        ∀ l, (∑ j, (W l j : E) * t j) = (b l : E) := by
  dsimp only
  let k := commonField P r extra
  have hmodel (j : J) :
      ∃ q : (P i).ModelOfHasCoeffs k,
        modelToActual (k:=k) (P i) q = MvPolynomial.aeval (P i).val (r i j) := by
    obtain ⟨q,hq⟩ := actual_sections_lift P r extra i j
    exact ⟨q,hq⟩
  exact point_jet_certificate (k:=k) (P i) _ _
    (fun j => hmodel (jbank j)) (hmodel jsample) hjets

#print axioms rank_bound
#print axioms point_jet_certificate
#print axioms common_bank_point_jet_certificate
end GSTNativeModelJetCertificate
