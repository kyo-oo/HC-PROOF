import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.FinitePresentation
import GSTNativeIntrinsicPointDimension
import GSTNativeTranscendentalParameterBank
import GSTNativeFaithfulChartDimension

/-! Native chart model with actual finite coefficient descent. The comparison is
a genuine scalar-extension ring isomorphism, not an ambient coordinate count. -/
noncomputable section
namespace GSTNativeFiniteCoefficientChart
open scoped TensorProduct
open Cardinal Algebra
variable {E A : Type} [Field E] [CharZero E] [CommRing A] [Algebra E A]
variable {ι σ : Type} [Finite ι] [Finite σ]


noncomputable def modelField (P : Algebra.Presentation E A ι σ) (extra : Set E) : IntermediateField ℚ E :=
  IntermediateField.adjoin ℚ (P.coeffs ∪ extra)

theorem finite_chart_coefficients (P : Algebra.Presentation E A ι σ) (extra : Set E)
    (he : extra.Finite) : (P.coeffs ∪ extra).Finite :=
  P.finite_coeffs.union he

theorem chart_coefficients_lie_in_field (P : Algebra.Presentation E A ι σ) (extra : Set E) :
    P.coeffs ⊆ modelField P extra := by
  exact subset_trans Set.subset_union_left (IntermediateField.subset_adjoin _ _)

instance (P : Algebra.Presentation E A ι σ) (extra : Set E) :
    P.HasCoeffs (modelField P extra) where
  coeffs_subset_range := by
    intro x hx
    exact ⟨⟨x,chart_coefficients_lie_in_field P extra hx⟩,rfl⟩

abbrev Model (P : Algebra.Presentation E A ι σ) (extra : Set E) :=
  P.ModelOfHasCoeffs (modelField P extra)

theorem model_relations_lift (P : Algebra.Presentation E A ι σ) (extra : Set E) (r : σ) :
    MvPolynomial.map (algebraMap (modelField P extra) E)
      (P.relationOfHasCoeffs (modelField P extra) r) = P.relation r :=
  P.map_relationOfHasCoeffs (modelField P extra) r

def actualBaseChange (P : Algebra.Presentation E A ι σ) (extra : Set E) :
    (Model P extra ⊗[modelField P extra] E) ≃+* A :=
  ((Algebra.TensorProduct.comm (modelField P extra) (Model P extra) E).toRingEquiv).trans
     (P.tensorModelOfHasCoeffsEquiv (modelField P extra)).toRingEquiv

theorem actualModelDimension (P : Algebra.Presentation E A ι σ) (extra : Set E) :
    ringKrullDim (Model P extra) ≤ ringKrullDim A :=
  GSTNativeFaithfulChartDimension.actual_chart_model_dimension_lower
    (modelField P extra) E (Model P extra) A (actualBaseChange P extra)

theorem model_finite_presentation (P : Algebra.Presentation E A ι σ) (extra : Set E) :
    Algebra.FinitePresentation (modelField P extra) (Model P extra) :=
  inferInstance

theorem exists_finite_chart_presentation [Algebra.FiniteType E A] :
    ∃ n m, Nonempty (Algebra.Presentation E A (Fin n) (Fin m)) := by
  letI : Algebra.FinitePresentation E A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Presentation.exists_presentation_fin E A


def modelToActual (P : Algebra.Presentation E A ι σ) (extra : Set E) :
    Model P extra →ₐ[modelField P extra] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval P.val) (by
    simp_rw [← RingHom.mem_ker, ← SetLike.le_def, Ideal.span_le]
    rintro a ⟨i, rfl⟩
    simp)

theorem actual_point_field_bound {k L R : Type} [Field k] [Field L] [CommRing R]
    [Algebra k L] [Algebra k R] [Algebra.FiniteType k R]
    (χ : R →ₐ[k] L) (d : ℕ) (hd : ringKrullDim R ≤ d) :
    ∃ F : IntermediateField k L, trdeg k F ≤ (d : Cardinal) ∧
      ∀ x : R, χ x ∈ F := by
  let Q := RingHom.ker χ
  letI : Q.IsPrime := RingHom.ker_isPrime χ
  let g : R ⧸ Q →ₐ[k] L := Ideal.kerLiftAlg χ
  have hg : Function.Injective g := Ideal.kerLiftAlg_injective χ
  let f : Q.ResidueField →ₐ[k] L := IsFractionRing.liftAlgHom hg
  refine ⟨f.fieldRange, ?_, ?_⟩
  · rw [← f.equivFieldRange.trdeg_eq]
    exact GSTNativeIntrinsicPointDimension.actual_residue_trdeg_bound Q d hd
  · intro x
    refine ⟨algebraMap (R ⧸ Q) Q.ResidueField (Ideal.Quotient.mk Q x), ?_⟩
    change f (algebraMap (R ⧸ Q) Q.ResidueField (Ideal.Quotient.mk Q x)) = χ x
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl

theorem actual_chart_point_field_bound (P : Algebra.Presentation E A ι σ) (extra : Set E)
    (point : A →ₐ[E] E) (d : ℕ) (hd : ringKrullDim A ≤ d) :
    ∃ F : IntermediateField (modelField P extra) E,
      trdeg (modelField P extra) F ≤ (d : Cardinal) ∧
      ∀ x : Model P extra, point (modelToActual P extra x) ∈ F := by
  let χ := (point.restrictScalars (modelField P extra)).comp (modelToActual P extra)
  exact actual_point_field_bound χ d ((actualModelDimension P extra).trans hd)


theorem countable_model_field (P : Algebra.Presentation E A ι σ) (extra : Set E)
    (he : extra.Finite) : Countable (modelField P extra) := by
  let S := P.coeffs ∪ extra
  letI : Finite ↑S := Set.finite_coe_iff.mp (finite_chart_coefficients P extra he)
  letI : Fintype ↑S := Fintype.ofFinite _
  let e := Fintype.equivFin ↑S
  let c : Fin (Fintype.card ↑S) → E := fun i => (e.symm i).val
  have h : Set.range c = S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [c]⟩
  change Countable (IntermediateField.adjoin ℚ S)
  rw [← h]
  exact GSTNativeTranscendentalParameterBank.countable_generated_coefficient_field _ c

theorem fresh_chart_parameter_bank (P : Algebra.Presentation E A ι σ) (extra : Set E)
    (he : extra.Finite) [IsAlgClosed E] [Uncountable E] (m : ℕ) :
    ∃ t : Fin m → E, AlgebraicIndependent (modelField P extra) t := by
  letI := countable_model_field P extra he
  exact GSTNativeTranscendentalParameterBank.independent_finite_bank m

#print axioms countable_model_field
#print axioms fresh_chart_parameter_bank
#print axioms actualBaseChange
#print axioms actualModelDimension
#print axioms actual_chart_point_field_bound
end GSTNativeFiniteCoefficientChart

