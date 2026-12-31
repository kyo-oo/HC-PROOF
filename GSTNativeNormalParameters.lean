import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A finite actual parameter basis for the split square-zero normal ring.
The input is an actual local ring, not a class-coordinate model. -/
noncomputable section
open IsLocalRing
namespace GSTNativeNormalParameters
variable (R : Type*) [CommRing R] [IsLocalRing R]

abbrev Q2 := R ⧸ maximalIdeal R ^ 2

def reduced : Q2 R →+* ResidueField R :=
  Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 2 ≠ 0))

theorem reduced_mk (x : R) :
    reduced R (Ideal.Quotient.mk (maximalIdeal R ^ 2) x) = residue R x := rfl

theorem reduced_kernel (y : Q2 R) :
    reduced R y = 0 ↔ y ∈ (maximalIdeal R).cotangentIdeal := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [reduced_mk, residue_eq_zero_iff, Ideal.mk_mem_cotangentIdeal]

theorem square_zero_mul (a b : Q2 R) (ha : reduced R a = 0) (hb : reduced R b = 0) :
    a * b = 0 := by
  have h := Ideal.mul_mem_mul ((reduced_kernel R a).mp ha) ((reduced_kernel R b).mp hb)
  rw [← pow_two, Ideal.cotangentIdeal_square] at h
  exact (Ideal.mem_bot).mp h

section Split
variable [Algebra (ResidueField R) (Q2 R)]
    (hsec : ∀ a : ResidueField R, reduced R (algebraMap (ResidueField R) (Q2 R) a) = a)

def cotangentNormalMap : CotangentSpace R →ₗ[ResidueField R] Q2 R where
  toFun := (maximalIdeal R).cotangentToQuotientSquare
  map_add' := map_add _
  map_smul' a x := by
    obtain ⟨r, rfl⟩ := residue_surjective (R := R) a
    obtain ⟨y, rfl⟩ := (maximalIdeal R).toCotangent_surjective x
    change (maximalIdeal R).cotangentToQuotientSquare
      (residue R r • (maximalIdeal R).toCotangent y) =
        residue R r • (maximalIdeal R).cotangentToQuotientSquare ((maximalIdeal R).toCotangent y)
    rw [← ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul, map_smul]
    rw [Ideal.toCotangent_to_quotient_square]
    simp only [Algebra.smul_def, ResidueField.algebraMap_eq]
    change Ideal.Quotient.mk (maximalIdeal R ^ 2) r *
      Ideal.Quotient.mk (maximalIdeal R ^ 2) (y : R) =
      algebraMap (ResidueField R) (Q2 R) (residue R r) *
      Ideal.Quotient.mk (maximalIdeal R ^ 2) (y : R)
    apply sub_eq_zero.mp
    rw [← sub_mul]
    apply square_zero_mul R
    · rw [map_sub, reduced_mk, hsec, sub_self]
    · rw [reduced_mk, residue_eq_zero_iff]
      exact y.property

theorem cotangentNormalMap_injective :
    Function.Injective (cotangentNormalMap R hsec) :=
  (maximalIdeal R).cotangentToQuotientSquare_injective

theorem cotangentNormalMap_apply (x : maximalIdeal R) :
    cotangentNormalMap R hsec ((maximalIdeal R).toCotangent x) =
      Ideal.Quotient.mk (maximalIdeal R ^ 2) (x : R) := rfl

include hsec in
theorem actual_normal_parameters [IsNoetherianRing R] :
    ∃ (x : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → R),
      Ideal.span (Set.range x) = maximalIdeal R ∧
      LinearIndependent (ResidueField R)
        (fun i => Ideal.Quotient.mk (maximalIdeal R ^ 2) (x i)) := by
  classical
  let b := Module.finBasis (ResidueField R) (CotangentSpace R)
  choose y hy using fun i => (maximalIdeal R).toCotangent_surjective (b i)
  have hytop : Submodule.span R (Set.range y) = ⊤ := by
    apply (CotangentSpace.span_image_eq_top_iff (R := R)).mp
    rw [← Set.range_comp]
    have he : (maximalIdeal R).toCotangent ∘ y = b := funext hy
    rw [he]
    exact b.span_eq
  refine ⟨fun i => (y i : R), ?_, ?_⟩
  · have h := congrArg (Submodule.map (maximalIdeal R).subtype) hytop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
    exact h
  · have h := b.linearIndependent.map_injOn (cotangentNormalMap R hsec)
      (cotangentNormalMap_injective R hsec).injOn
    convert h using 1
    funext i
    change Ideal.Quotient.mk (maximalIdeal R ^ 2) (y i : R) = cotangentNormalMap R hsec (b i)
    rw [← hy, cotangentNormalMap_apply]

include hsec in
theorem actual_regular_normal_parameters [IsRegularLocalRing R] (p : ℕ)
    (hd : ringKrullDim R = p) :
    ∃ (x : Fin p → R),
      Ideal.span (Set.range x) = maximalIdeal R ∧
      LinearIndependent (ResidueField R)
        (fun i => Ideal.Quotient.mk (maximalIdeal R ^ 2) (x i)) := by
  have he := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp
    (inferInstance : IsRegularLocalRing R)
  rw [hd] at he
  have h : Module.finrank (ResidueField R) (CotangentSpace R) = p := by exact_mod_cast he
  rw [← h]
  exact actual_normal_parameters R hsec

end Split

theorem actual_normal_parameters_of_section [IsNoetherianRing R]
    (s : ResidueField R →+* Q2 R) (hsec : (reduced R).comp s = RingHom.id _) :
    letI : Algebra (ResidueField R) (Q2 R) := s.toAlgebra
    ∃ (x : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → R),
      Ideal.span (Set.range x) = maximalIdeal R ∧
      LinearIndependent (ResidueField R)
        (fun i => Ideal.Quotient.mk (maximalIdeal R ^ 2) (x i)) := by
  letI : Algebra (ResidueField R) (Q2 R) := s.toAlgebra
  apply actual_normal_parameters R
  intro a
  exact DFunLike.congr_fun hsec a

theorem actual_regular_normal_parameters_of_section [IsRegularLocalRing R] (p : ℕ)
    (hd : ringKrullDim R = p)
    (s : ResidueField R →+* Q2 R) (hsec : (reduced R).comp s = RingHom.id _) :
    letI : Algebra (ResidueField R) (Q2 R) := s.toAlgebra
    ∃ (x : Fin p → R),
      Ideal.span (Set.range x) = maximalIdeal R ∧
      LinearIndependent (ResidueField R)
        (fun i => Ideal.Quotient.mk (maximalIdeal R ^ 2) (x i)) := by
  letI : Algebra (ResidueField R) (Q2 R) := s.toAlgebra
  apply actual_regular_normal_parameters R _ p hd
  intro a
  exact DFunLike.congr_fun hsec a

end GSTNativeNormalParameters

#print axioms GSTNativeNormalParameters.actual_normal_parameters
#print axioms GSTNativeNormalParameters.actual_regular_normal_parameters_of_section
