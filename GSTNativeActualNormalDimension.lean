import GSTNativeNormalDerivationRegularity
import GSTNativeSchemeLocalUnitPulse
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.Height

/-! Actual smooth native normal-coordinate rank, obtained from the owner's
residue-section / lifted derivation construction and exact derivative regularity.
The number of normal generators is the actual Krull dimension of the local
ring, hence precisely the coheight on the original scheme. No assumed regularity,
external Hodge theorem, or prescribed nonzero Hodge read is used. -/
noncomputable section
namespace GSTNativeActualNormalDimension

open IsLocalRing AlgebraicGeometry CategoryTheory
open GSTNativeNormalDerivationRegularity GSTNativeSmoothLocalUnitPulse
open GSTNativeSchemeLocalUnitPulse
universe u

section Local

variable {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [IsNoetherianRing R] [Algebra.EssFiniteType K R]
  [Algebra.FormallySmooth K R]

include K in
/-- Exact native normal derivations determine the actual Krull dimension,
rather than assuming smoothness implies regularity. -/
theorem native_smooth_normal_dimension :
    ringKrullDim R = Module.finrank (ResidueField R) (CotangentSpace R) := by
  obtain ⟨x,δ,hx,hδ⟩ := native_normal_parameters_derivations (K:=K) (R:=R)
  obtain ⟨D,hD⟩ := exact_normal_derivations (K:=K) x δ hδ
  exact exact_normal_dimension (K:=K) _ R x D hx hD

include K in
theorem native_smooth_regular_local : IsRegularLocalRing R :=
  (IsRegularLocalRing.iff_finrank_cotangentSpace R).mpr
    (native_smooth_normal_dimension (K:=K) (R:=R)).symm

theorem native_smooth_exact_normal_parameters (p : ℕ)
    (hp : ringKrullDim R = p) :
    ∃ (x : Fin p → R) (D : Fin p → Derivation K R R),
      Ideal.span (Set.range x) = maximalIdeal R ∧
      ∀ i j, D i (x j) = if i=j then 1 else 0 := by
  obtain ⟨x,δ,hx,hδ⟩ := native_normal_parameters_derivations (K:=K) (R:=R)
  obtain ⟨D,hD⟩ := exact_normal_derivations (K:=K) x δ hδ
  have hn : Module.finrank (ResidueField R) (CotangentSpace R) = p := by
    have he := exact_normal_dimension (K:=K) _ R x D hx hD
    rw [hp] at he
    exact_mod_cast he.symm
  rw [← hn]
  exact ⟨x,D,hx,hD⟩

end Local

section Scheme

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}

/-- Genuine stalk regularity established by native exact normal derivatives. -/
theorem actual_stalk_regular (f : X ⟶ Spec (.of K)) [Smooth f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  let R := X.presheaf.stalk x
  letI : Algebra K R := (nativeStalkScalar f x).toAlgebra
  obtain ⟨ht,hs,hn,hl⟩ := nativeStalkScalar_properties f x
  letI : Algebra.EssFiniteType K R := RingHom.essFiniteType_algebraMap.mp ht
  letI : Algebra.FormallySmooth K R := RingHom.formallySmooth_algebraMap.mp hs
  letI : IsNoetherianRing R := hn
  letI : IsLocalRing R := hl
  exact native_smooth_regular_local (K:=K) (R:=R)

theorem actual_stalk_normal_generator_count (f : X ⟶ Spec (.of K)) [Smooth f]
    (x : X) (p : ℕ) (hp : Order.coheight x = p) :
    (maximalIdeal (X.presheaf.stalk x)).spanFinrank = p := by
  letI := actual_stalk_regular f x
  have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R:=X.presheaf.stalk x)
  rw [ringKrullDim_stalk_eq_coheight x,hp] at he
  exact_mod_cast he

theorem actual_stalk_exact_normal_parameters (f : X ⟶ Spec (.of K)) [Smooth f]
    (x : X) (p : ℕ) (hp : Order.coheight x = p) :
    letI : Algebra K (X.presheaf.stalk x) := (nativeStalkScalar f x).toAlgebra
    ∃ (v : Fin p → X.presheaf.stalk x)
      (D : Fin p → Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x)),
      Ideal.span (Set.range v) = maximalIdeal (X.presheaf.stalk x) ∧
      ∀ i j, D i (v j) = if i=j then 1 else 0 := by
  let R := X.presheaf.stalk x
  letI : Algebra K R := (nativeStalkScalar f x).toAlgebra
  obtain ⟨ht,hs,hn,hl⟩ := nativeStalkScalar_properties f x
  letI : Algebra.EssFiniteType K R := RingHom.essFiniteType_algebraMap.mp ht
  letI : Algebra.FormallySmooth K R := RingHom.formallySmooth_algebraMap.mp hs
  letI : IsNoetherianRing R := hn
  letI : IsLocalRing R := hl
  apply native_smooth_exact_normal_parameters (K:=K)
  rw [ringKrullDim_stalk_eq_coheight x,hp] <;> rfl

/-- Any genuine prime localization on a smooth actual affine chart is
regular, by the same owner-derived exact normal-coordinate argument. -/
theorem actual_affine_prime_regular (f : X ⟶ Spec (.of K)) [Smooth f]
    (U : X.Opens) (hU : IsAffineOpen U) (P : Ideal Γ(X,U)) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let A := Γ(X,U)
  let R := Localization.AtPrime P
  letI : Algebra K A := (nativeAffineScalar f U).toAlgebra
  obtain ⟨hs,hn⟩ := nativeAffineScalar_properties f U hU
  letI : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp hs
  letI : IsNoetherianRing A := hn
  letI : IsNoetherianRing R := inferInstance
  letI : Algebra.EssFiniteType K R := inferInstance
  letI : Algebra.FormallySmooth A R := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  letI : Algebra.FormallySmooth K R := Algebra.FormallySmooth.comp K A R
  exact native_smooth_regular_local (K:=K) (R:=R)

theorem actual_affine_prime_generator_count (f : X ⟶ Spec (.of K)) [Smooth f]
    (U : X.Opens) (hU : IsAffineOpen U) (P : Ideal Γ(X,U)) [P.IsPrime]
    (p : ℕ) (hp : P.height = p) :
    (maximalIdeal (Localization.AtPrime P)).spanFinrank = p := by
  letI := actual_affine_prime_regular f U hU P
  have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R:=Localization.AtPrime P)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),hp] at he
  exact_mod_cast he

theorem actual_affine_prime_exact_normal_parameters (f : X ⟶ Spec (.of K)) [Smooth f]
    (U : X.Opens) (hU : IsAffineOpen U) (P : Ideal Γ(X,U)) [P.IsPrime]
    (p : ℕ) (hp : P.height = p) :
    letI : Algebra K Γ(X,U) := (nativeAffineScalar f U).toAlgebra
    ∃ (v : Fin p → Localization.AtPrime P)
      (D : Fin p → Derivation K (Localization.AtPrime P) (Localization.AtPrime P)),
      Ideal.span (Set.range v) = maximalIdeal (Localization.AtPrime P) ∧
      ∀ i j, D i (v j) = if i=j then 1 else 0 := by
  let A := Γ(X,U)
  let R := Localization.AtPrime P
  letI : Algebra K A := (nativeAffineScalar f U).toAlgebra
  obtain ⟨hs,hn⟩ := nativeAffineScalar_properties f U hU
  letI : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp hs
  letI : IsNoetherianRing A := hn
  letI : IsNoetherianRing R := inferInstance
  letI : Algebra.EssFiniteType K R := inferInstance
  letI : Algebra.FormallySmooth A R := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  letI : Algebra.FormallySmooth K R := Algebra.FormallySmooth.comp K A R
  apply native_smooth_exact_normal_parameters (K:=K)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),hp] <;> rfl

end Scheme

#print axioms native_smooth_normal_dimension
#print axioms native_smooth_regular_local
#print axioms native_smooth_exact_normal_parameters
#print axioms actual_stalk_regular
#print axioms actual_stalk_normal_generator_count
#print axioms actual_stalk_exact_normal_parameters
#print axioms actual_affine_prime_regular
#print axioms actual_affine_prime_generator_count
#print axioms actual_affine_prime_exact_normal_parameters
end GSTNativeActualNormalDimension
