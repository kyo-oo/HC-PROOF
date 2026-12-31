import GSTNativeModelTangentBasis
import GSTNativeCommonCoefficientModel
import GSTNativeActualPencilScreen

/-! A common finite coefficient model carries every listed section's value
and derivative reads in the point-value field. The basis is chosen from
the actual relation kernel, not from an arbitrary complex coordinate change. -/
noncomputable section
namespace GSTNativeActualModelJets
open Algebra GSTNativeModelTangentBasis GSTNativeAffineDerivationJets GSTNativeCommonCoefficientModel
open scoped TensorProduct
variable {E A k : Type} [Field E] [Field k] [Algebra k E]
  [CommRing A] [Algebra E A] [Algebra A E] [IsScalarTower E A E]
  [SMulCommClass A E E] [Algebra k A] [IsScalarTower k E A]
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
variable (P : Algebra.Presentation E A ι σ) [P.HasCoeffs k]

def generatorPointField : IntermediateField k E :=
  IntermediateField.adjoin k (Set.range (fun i => algebraMap A E (P.val i)))

theorem generator_value_mem (i : ι) :
    algebraMap A E (P.val i) ∈ generatorPointField (k:=k) P :=
  IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩

instance : P.HasCoeffs (generatorPointField (k:=k) P) := by
  let F := generatorPointField (k:=k) P
  exact Algebra.Presentation.HasCoeffs.of_isScalarTower k

theorem polynomial_reads_mem
    (F : IntermediateField k E)
    (hgen : ∀ i, algebraMap A E (P.val i) ∈ F)
    (D : Tangent (K:=E) (A:=A))
    (hD : ∀ i, D (P.val i) ∈ F)
    (q : MvPolynomial ι k) :
    algebraMap A E (MvPolynomial.aeval P.val (MvPolynomial.map (algebraMap k E) q)) ∈ F ∧
    D (MvPolynomial.aeval P.val (MvPolynomial.map (algebraMap k E) q)) ∈ F := by
  induction q using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, D.map_algebraMap, map_zero]
      exact ⟨by rw [← IsScalarTower.algebraMap_apply E A E]; exact F.algebraMap_mem c, F.zero_mem⟩
  | add x y hx hy =>
      simp only [map_add]
      exact ⟨F.add_mem hx.1 hy.1,F.add_mem hx.2 hy.2⟩
  | mul_X x i hx =>
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, D.leibniz, Algebra.smul_def]
      exact ⟨F.mul_mem hx.1 (hgen i),
        F.add_mem (F.mul_mem hx.1 (hD i)) (F.mul_mem (hgen i) hx.2)⟩

theorem actual_model_jet_basis :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) E (Tangent (K:=E) (A:=A))),
      ∀ q : MvPolynomial ι k,
        algebraMap A E (MvPolynomial.aeval P.val (MvPolynomial.map (algebraMap k E) q)) ∈
          generatorPointField (k:=k) P ∧
        ∀ l, b l (MvPolynomial.aeval P.val (MvPolynomial.map (algebraMap k E) q)) ∈
          generatorPointField (k:=k) P := by
  let F := generatorPointField (k:=k) P
  let z : ι → F := fun i => ⟨algebraMap A E (P.val i), generator_value_mem (k:=k) P i⟩
  obtain ⟨n,b,hb⟩ := actual_descended_tangent_basis P z (fun _ => rfl)
  have hb' (l : Fin n) (i : ι) : b l (P.val i) ∈ F := by
    obtain ⟨x,hx⟩ := hb l i
    rw [hx]
    exact x.property
  refine ⟨n,b,?_⟩
  intro q
  have hv := polynomial_reads_mem P F (generator_value_mem (k:=k) P) (0 : Tangent (K:=E) (A:=A))
    (fun i => by simp) q
  exact ⟨hv.1,fun l => (polynomial_reads_mem P F (generator_value_mem (k:=k) P) (b l) (hb' l) q).2⟩


/-- The genuine model sits in the actual chart by the standard tensor
    comparison. This map is not guessed from evaluation values. -/
def modelToActual : P.ModelOfHasCoeffs k →ₐ[k] A :=
  ((P.tensorModelOfHasCoeffsEquiv k).toAlgHom.restrictScalars k).comp
    Algebra.TensorProduct.includeRight

theorem modelToActual_mk (q : MvPolynomial ι k) :
    modelToActual (k:=k) P (Ideal.Quotient.mk _ q) =
      MvPolynomial.aeval P.val (MvPolynomial.map (algebraMap k E) q) := by
  change P.tensorModelOfHasCoeffsHom k (1 ⊗ₜ _) = _
  rw [Algebra.Presentation.tensorModelOfHasCoeffsHom_tmul, map_one, one_mul,
    ← MvPolynomial.aeval_map_algebraMap E]

def modelEval : P.ModelOfHasCoeffs k →ₐ[k] E :=
  ((IsScalarTower.toAlgHom E A E).restrictScalars k).comp (modelToActual (k:=k) P)

theorem generatorPointField_eq_modelEval :
    generatorPointField (k:=k) P =
      IntermediateField.adjoin k (Set.range (modelEval (k:=k) P)) := by
  apply le_antisymm
  · rw [generatorPointField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X i),?_⟩
    change algebraMap A E (modelToActual (k:=k) P _) = _
    rw [modelToActual_mk, MvPolynomial.map_X, MvPolynomial.aeval_X]
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a,rfl⟩
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective a
    change algebraMap A E (modelToActual (k:=k) P _) ∈ _
    rw [modelToActual_mk]
    obtain ⟨n,b,hb⟩ := actual_model_jet_basis (k:=k) P
    exact (hb q).1

theorem actual_model_jet_basis_on_model :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) E (Tangent (K:=E) (A:=A))),
      ∀ a : P.ModelOfHasCoeffs k,
        algebraMap A E (modelToActual (k:=k) P a) ∈ IntermediateField.adjoin k (Set.range (modelEval (k:=k) P)) ∧
        ∀ l, b l (modelToActual (k:=k) P a) ∈ IntermediateField.adjoin k (Set.range (modelEval (k:=k) P)) := by
  obtain ⟨n,b,hb⟩ := actual_model_jet_basis (k:=k) P
  refine ⟨n,b,?_⟩
  intro a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [modelToActual_mk, ← generatorPointField_eq_modelEval (k:=k) P]
  exact hb q

#print axioms actual_model_jet_basis
#print axioms generatorPointField_eq_modelEval
#print axioms actual_model_jet_basis_on_model
end GSTNativeActualModelJets

namespace GSTNativeActualModelJets
open GSTNativeCommonCoefficientModel GSTNativeAffineDerivationJets
open scoped TensorProduct
variable {E : Type} [Field E] [CharZero E]
variable {I J : Type} [Finite I] [Finite J]
variable {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra E (A i)]
variable {n m : I → ℕ}
variable (P : ∀ i, Algebra.Presentation E (A i) (Fin (n i)) (Fin (m i)))
variable (r : ∀ i, J → MvPolynomial (Fin (n i)) E)
variable (extra : Set E) (i : I)
variable [Algebra (A i) E] [IsScalarTower E (A i) E] [SMulCommClass (A i) E E]

theorem common_bank_descended_basis :
    let k := commonField P r extra
    let F := IntermediateField.adjoin k (Set.range (modelEval (k:=k) (P i)))
    ∃ (d : ℕ) (b : Module.Basis (Fin d) E (Tangent (K:=E) (A:=A i))),
      ∀ j, algebraMap (A i) E (MvPolynomial.aeval (P i).val (r i j)) ∈ F ∧
        ∀ l, b l (MvPolynomial.aeval (P i).val (r i j)) ∈ F := by
  dsimp only
  let k := commonField P r extra
  obtain ⟨d,b,hb⟩ := actual_model_jet_basis_on_model (k:=k) (P i)
  refine ⟨d,b,?_⟩
  intro j
  obtain ⟨q,hq⟩ := section_lifts P r extra i j
  have h := hb (Ideal.Quotient.mk _ q)
  rw [modelToActual_mk, hq] at h
  exact h

#print axioms common_bank_descended_basis
end GSTNativeActualModelJets
