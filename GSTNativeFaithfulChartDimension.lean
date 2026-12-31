import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Intrinsic chart-dimension receipt from faithful scalar extension.
     No Hodge source or cycle-class premise enters this theorem. -/
namespace GSTNativeFaithfulChartDimension

theorem faithfullyFlat_dimension_lower (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] :
    ringKrullDim A ≤ ringKrullDim B := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro l
  obtain ⟨P, hP⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) l.last
  letI : P.asIdeal.LiesOver l.last.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hP).symm⟩
  obtain ⟨L,hl,_,_⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P.asIdeal
  exact le_iSup_of_le L (by rw [hl])

open scoped TensorProduct

theorem field_baseChange_dimension_lower (k L A : Type*) [Field k] [Field L]
    [CommRing A] [Algebra k L] [Algebra k A] :
    ringKrullDim A ≤ ringKrullDim (A ⊗[k] L) := by
  exact faithfullyFlat_dimension_lower A (A ⊗[k] L)

theorem actual_chart_model_dimension_lower (k L A B : Type*) [Field k] [Field L]
    [CommRing A] [CommRing B] [Algebra k L] [Algebra k A]
    (e : (A ⊗[k] L) ≃+* B) :
    ringKrullDim A ≤ ringKrullDim B := by
  rw [← ringKrullDim_eq_of_ringEquiv e]
  exact field_baseChange_dimension_lower k L A

end GSTNativeFaithfulChartDimension
#print axioms GSTNativeFaithfulChartDimension.faithfullyFlat_dimension_lower
#print axioms GSTNativeFaithfulChartDimension.field_baseChange_dimension_lower
#print axioms GSTNativeFaithfulChartDimension.actual_chart_model_dimension_lower
