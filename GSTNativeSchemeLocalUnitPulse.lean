import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import GSTNativeSmoothLocalUnitPulse

/-! Genuine smooth-scheme stalk and affine-ring receipts, using the actual
structure morphism. The native local unit source now applies at each actual
point over a characteristic-zero field, without conormal rank assumed. -/
namespace GSTNativeSchemeLocalUnitPulse
open AlgebraicGeometry CategoryTheory GSTNativeJacobianPulse IsLocalRing
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false in
noncomputable def nativeStalkScalar (f : X ⟶ Spec (.of K)) (x : X) : K →+* X.presheaf.stalk x :=
  (f.stalkMap x).hom.comp (algebraMap K ((Spec.structureSheaf K).presheaf.stalk (f x)))
set_option backward.isDefEq.respectTransparency false in
theorem nativeStalkScalar_properties (f : X ⟶ Spec (.of K)) [Smooth f] (x : X) :
    (nativeStalkScalar f x).EssFiniteType ∧ (nativeStalkScalar f x).FormallySmooth ∧
      IsNoetherianRing (X.presheaf.stalk x) ∧ IsLocalRing (X.presheaf.stalk x) := by
  let K' := (Spec.structureSheaf K).presheaf.stalk (f x)
  let e : K ≃ₐ[K] K' := IsLocalization.atUnits _ (f x).asIdeal.primeCompl
    (fun z hz ↦ by aesop (add simp IsUnit.mem_submonoid_iff))
  have he : Function.Bijective (algebraMap K K') := by
    have h : (⇑e : K → K') = algebraMap K K' := by
      funext k
      exact e.commutes k
    rw [← h]
    exact e.bijective
  have hm : (f.stalkMap x).hom.FormallySmooth :=
    Scheme.Hom.mem_smoothLocus.mp (by rw [f.smoothLocus_eq_top]; trivial)
  have ht : (f.stalkMap x).hom.EssFiniteType := LocallyOfFiniteType.stalkMap f x
  have hs := RingHom.Smooth.of_bijective he
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ⟨?_, ?_, inferInstance, inferInstance⟩
  · exact (RingHom.FiniteType.essFiniteType (RingHom.FiniteType.of_surjective _ he.surjective)).comp ht
  · exact hs.formallySmooth.comp hm

noncomputable def nativeAffineScalar (f : X ⟶ Spec (.of K)) (U : X.Opens) : K →+* Γ(X,U) :=
  (f.appLE ⊤ U (by rw [f.preimage_top]; exact le_top)).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom

theorem nativeAffineScalar_properties (f : X ⟶ Spec (.of K)) [Smooth f]
    (U : X.Opens) (hU : IsAffineOpen U) :
    (nativeAffineScalar f U).Smooth ∧ IsNoetherianRing Γ(X,U) := by
  have he : Function.Bijective ((Scheme.ΓSpecIso (.of K)).inv.hom) := ConcreteCategory.bijective_of_isIso _
  have hm := f.smooth_appLE (isAffineOpen_top (Spec (.of K))) hU (by rw [f.preimage_top]; exact le_top)
  constructor
  · exact (RingHom.Smooth.of_bijective he).comp hm
  · letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    exact IsLocallyNoetherian.component_noetherian ⟨U,hU⟩

variable [CharZero K]
theorem actual_scheme_stalk_has_unit_pulse (f : X ⟶ Spec (.of K)) [Smooth f] (x : X) :
    letI : Algebra K (X.presheaf.stalk x) := (nativeStalkScalar f x).toAlgebra
    ∃ p : X.presheaf.stalk x,
      jacIdeal p (fun d : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x) => d p) =
        maximalIdeal (X.presheaf.stalk x) ∧
      Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸
        jacIdeal p (fun d : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x) => d p)) = 1 := by
  letI : Algebra K (X.presheaf.stalk x) := (nativeStalkScalar f x).toAlgebra
  obtain ⟨ht, hs, hn, hl⟩ := nativeStalkScalar_properties f x
  letI : Algebra.EssFiniteType K (X.presheaf.stalk x) := RingHom.essFiniteType_algebraMap.mp ht
  letI : Algebra.FormallySmooth K (X.presheaf.stalk x) := RingHom.formallySmooth_algebraMap.mp hs
  letI : IsNoetherianRing (X.presheaf.stalk x) := hn
  exact GSTNativeSmoothLocalUnitPulse.native_smooth_local_unit_length (K := K) (R := X.presheaf.stalk x)
end GSTNativeSchemeLocalUnitPulse
#print axioms GSTNativeSchemeLocalUnitPulse.actual_scheme_stalk_has_unit_pulse
