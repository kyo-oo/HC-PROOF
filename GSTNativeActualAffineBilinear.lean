import GSTNativeSchemeLocalUnitPulse
import GSTNativeBilinearPrimePencil

/-! On any genuine affine chart of the original smooth scheme, every
finite incomparable positive-height prime bank has one actual affine
pencil whose full intrinsic local Jacobian lengths independently jump. -/
noncomputable section
namespace GSTNativeActualAffineBilinear
open AlgebraicGeometry CategoryTheory GSTNativeSchemeLocalUnitPulse
open GSTNativeBilinearPrimePencil GSTNativeJacobianPulse
attribute [local instance] Classical.decEq
universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable {B : Type u} [Fintype B] [DecidableEq B]

theorem actual_affine_bilinear_stable
    (f : X ⟶ Spec (.of K)) [Smooth f] (U : X.Opens) (hU : IsAffineOpen U)
    (P : B → Ideal Γ(X,U)) [∀ b, (P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (hpos : ∀ b, (P b).height ≠ 0)
    (role : B → Fin 3) :
    letI : Algebra K Γ(X,U) := (nativeAffineScalar f U).toAlgebra
    ∃ F : Fin 4 → Γ(X,U), ∀ b (s t : K) (h : Localization.AtPrime (P b)),
      h ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))^4 → Module.length (Localization.AtPrime (P b))
      ((Localization.AtPrime (P b)) ⧸
        jacIdeal (algebraMap Γ(X,U) (Localization.AtPrime (P b)) (affineFamily (K:=K) F s t)+h)
          (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
              d (algebraMap Γ(X,U) (Localization.AtPrime (P b)) (affineFamily (K:=K) F s t)+h))) =
      if control (role b) s t=1 then 2 else 1 := by
  let A := Γ(X,U)
  letI : Algebra K A := (nativeAffineScalar f U).toAlgebra
  obtain ⟨hs,hn⟩ := nativeAffineScalar_properties f U hU
  letI : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp hs
  letI : IsNoetherianRing A := hn
  letI : ∀ b, IsNoetherianRing (Localization.AtPrime (P b)) := fun b => inferInstance
  letI : ∀ b, Algebra.EssFiniteType K (Localization.AtPrime (P b)) := fun b => inferInstance
  letI : ∀ b, Algebra.FormallySmooth K (Localization.AtPrime (P b)) := fun b => by
    letI : Algebra.FormallySmooth A (Localization.AtPrime (P b)) :=
      Algebra.FormallySmooth.of_isLocalization (P b).primeCompl
    exact Algebra.FormallySmooth.comp K A (Localization.AtPrime (P b))
  exact smooth_bilinear_prime_stable P hincomp
    (fun b => GSTNativeSmoothPrimePencil.positive_height_maximal_ne_bot (P b) (hpos b)) role

#print axioms actual_affine_bilinear_stable
end GSTNativeActualAffineBilinear
