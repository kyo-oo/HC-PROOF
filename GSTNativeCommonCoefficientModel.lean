import GSTNativeFiniteCoefficientChart
import Mathlib.Algebra.MvPolynomial.Eval

/-! A single finite coefficient field for the whole actual chart and
sample bank. Includes polynomial representatives of every pulse/perturbation
section, not merely the equations defining the ambient variety. -/
noncomputable section
namespace GSTNativeCommonCoefficientModel
open scoped TensorProduct
variable {E : Type} [Field E] [CharZero E]
variable {I J : Type} [Finite I] [Finite J]
variable {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra E (A i)]
variable {n m : I → ℕ}
variable (P : ∀ i, Algebra.Presentation E (A i) (Fin (n i)) (Fin (m i)))
variable (r : ∀ i, J → MvPolynomial (Fin (n i)) E)
variable (extra : Set E)

def coeffSet : Set E :=
  (⋃ i, (P i).coeffs) ∪ (⋃ i, ⋃ j, ((r i j).coeffs : Set E)) ∪ extra

def commonField : IntermediateField ℚ E :=
  IntermediateField.adjoin ℚ (coeffSet P r extra)

theorem coeffSet_finite (he : extra.Finite) : (coeffSet P r extra).Finite :=
  ((Set.finite_iUnion fun i => (P i).finite_coeffs).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => Finset.finite_toSet _)).union he

theorem commonField_countable (he : extra.Finite) : Countable (commonField P r extra) := by
  let S := coeffSet P r extra
  letI : Finite ↑S := Set.finite_coe_iff.mp (coeffSet_finite P r extra he)
  letI : Fintype ↑S := Fintype.ofFinite _
  let e := Fintype.equivFin ↑S
  let c : Fin (Fintype.card ↑S) → E := fun i => (e.symm i).val
  have h : Set.range c = S := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [c]⟩
  change Countable (IntermediateField.adjoin ℚ S)
  rw [← h]
  exact GSTNativeTranscendentalParameterBank.countable_generated_coefficient_field _ c

theorem relation_coeff_mem (i : I) : (P i).coeffs ⊆ commonField P r extra := by
  apply subset_trans _ (IntermediateField.subset_adjoin _ _)
  exact subset_trans (Set.subset_iUnion (fun i => (P i).coeffs) i)
    (Set.subset_union_left.trans Set.subset_union_left)

instance commonHasCoeffs (i : I) : (P i).HasCoeffs (commonField P r extra) where
  coeffs_subset_range := by
    intro x hx
    exact ⟨⟨x,relation_coeff_mem P r extra i hx⟩,rfl⟩

theorem pulse_coeff_mem (i : I) (j : J) :
    ((r i j).coeffs : Set E) ⊆ commonField P r extra := by
  apply subset_trans _ (IntermediateField.subset_adjoin _ _)
  exact (Set.subset_iUnion (fun j => ((r i j).coeffs : Set E)) j).trans
    ((Set.subset_iUnion (fun i => ⋃ j, ((r i j).coeffs : Set E)) i).trans
      (Set.subset_union_right.trans Set.subset_union_left))

abbrev Model (i : I) := (P i).ModelOfHasCoeffs (commonField P r extra)

def actualBaseChange (i : I) :
    (E ⊗[commonField P r extra] Model P r extra i) ≃ₐ[E] A i :=
  (P i).tensorModelOfHasCoeffsEquiv (commonField P r extra)

theorem section_lifts (i : I) (j : J) :
    ∃ q : MvPolynomial (Fin (n i)) (commonField P r extra),
      MvPolynomial.map (algebraMap (commonField P r extra) E) q = r i j := by
  rw [← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro x hx
  exact ⟨⟨x,pulse_coeff_mem P r extra i j hx⟩,rfl⟩

/-- Every listed actual chart section comes from its common-field model. -/
theorem actual_sections_lift (i : I) (j : J) :
    ∃ q : Model P r extra i,
      actualBaseChange P r extra i (1 ⊗ₜ q) = MvPolynomial.aeval (P i).val (r i j) := by
  obtain ⟨q,hq⟩ := section_lifts P r extra i j
  refine ⟨Ideal.Quotient.mk _ q, ?_⟩
  change (P i).tensorModelOfHasCoeffsHom (commonField P r extra) (1 ⊗ₜ Ideal.Quotient.mk _ q) = _
  rw [Algebra.Presentation.tensorModelOfHasCoeffsHom_tmul, map_one, one_mul,
    ← MvPolynomial.aeval_map_algebraMap E, hq]

theorem exists_common_section_representatives (s : ∀ i, J → A i) :
    ∃ r : ∀ i, J → MvPolynomial (Fin (n i)) E,
      ∀ i j, MvPolynomial.aeval (P i).val (r i j) = s i j := by
  choose r hr using fun i j => (P i).aeval_val_surjective (s i j)
  exact ⟨r,hr⟩

#print axioms commonField_countable
#print axioms actual_sections_lift
end GSTNativeCommonCoefficientModel
