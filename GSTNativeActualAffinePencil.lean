import GSTNativeSchemeLocalUnitPulse
import GSTNativeSmoothPrimePencil

/-! On any genuine affine chart of the original smooth scheme, every
finite incomparable positive-height prime bank has one actual affine
pencil whose full intrinsic local Jacobian lengths independently jump. -/
noncomputable section
namespace GSTNativeActualAffinePencil
open AlgebraicGeometry CategoryTheory GSTNativeSchemeLocalUnitPulse
open GSTNativeSmoothPrimePencil GSTNativeJacobianPulse
attribute [local instance] Classical.decEq
universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable {B : Type u} [Fintype B] [DecidableEq B]

theorem actual_affine_chart_pencil_lengths
    (f : X ⟶ Spec (.of K)) [Smooth f] (U : X.Opens) (hU : IsAffineOpen U)
    (P : B → Ideal Γ(X,U)) [∀ b, (P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (hpos : ∀ b, (P b).height ≠ 0)
    (c : B → K) :
    letI : Algebra K Γ(X,U) := (nativeAffineScalar f U).toAlgebra
    ∃ r s : Γ(X,U), ∀ b t, Module.length (Localization.AtPrime (P b))
      ((Localization.AtPrime (P b)) ⧸
        jacIdeal (algebraMap Γ(X,U) (Localization.AtPrime (P b)) (r+algebraMap K Γ(X,U) t*s))
          (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
              d (algebraMap Γ(X,U) (Localization.AtPrime (P b)) (r+algebraMap K Γ(X,U) t*s)))) =
      if t=c b then 2 else 1 := by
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
  exact smooth_actual_prime_pencil_lengths P hincomp
    (fun b => positive_height_maximal_ne_bot (P b) (hpos b)) c
theorem actual_affine_chart_pencil_stable
    (f : X ⟶ Spec (.of K)) [Smooth f] (U : X.Opens) (hU : IsAffineOpen U)
    (P : B → Ideal Γ(X,U)) [∀ b, (P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (hpos : ∀ b, (P b).height ≠ 0)
    (c : B → K) :
    letI : Algebra K Γ(X,U) := (nativeAffineScalar f U).toAlgebra
    ∃ r s : Γ(X,U), ∀ b t (h : Localization.AtPrime (P b)),
      h ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))^4 → Module.length (Localization.AtPrime (P b))
      ((Localization.AtPrime (P b)) ⧸
        jacIdeal (algebraMap Γ(X,U) (Localization.AtPrime (P b)) (r+algebraMap K Γ(X,U) t*s)+h)
          (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
              d (algebraMap Γ(X,U) (Localization.AtPrime (P b)) (r+algebraMap K Γ(X,U) t*s)+h))) =
      if t=c b then 2 else 1 := by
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
  exact smooth_actual_prime_pencil_stable P hincomp
    (fun b => positive_height_maximal_ne_bot (P b) (hpos b)) c
end GSTNativeActualAffinePencil
