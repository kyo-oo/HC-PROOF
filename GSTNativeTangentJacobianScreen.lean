import GSTNativeJacobianPulse
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Module.Projective

/-! On the actual smooth affine algebra, every tangent derivation at a
rational point lifts along its evaluation map to a ring-valued
derivation. Thus the intrinsic Jacobian zero locus is exactly zero
value and zero actual tangent jets. -/
namespace GSTNativeTangentJacobianScreen
open GSTNativeJacobianPulse
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Module.Projective A (KaehlerDifferential K A)]

theorem eval_intrinsic_jacobian_iff (e : A →ₐ[K] K) (f : A) :
    letI : Algebra A K := e.toRingHom.toAlgebra
    letI : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun k =>
      (e.commutes k).symm
    jacIdeal f (fun d : Derivation K A A => d f) ≤ RingHom.ker e.toRingHom ↔
      e f = 0 ∧ ∀ d : Derivation K A K, d f = 0 := by
  letI : Algebra A K := e.toRingHom.toAlgebra
  letI : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun k =>
    (e.commutes k).symm
  have hes : Function.Surjective (Algebra.linearMap A K) := by
    intro k
    exact ⟨algebraMap K A k, e.commutes k⟩
  constructor
  · intro h
    refine ⟨h (value_mem f _),?_⟩
    intro d
    obtain ⟨L,hL⟩ := Module.projective_lifting_property (Algebra.linearMap A K)
      d.liftKaehlerDifferential hes
    let D := L.compDer (KaehlerDifferential.D K A)
    have hD : e (D f)=0 := h (row_mem f _ D)
    have he := LinearMap.congr_fun hL (KaehlerDifferential.D K A f)
    change e (L (KaehlerDifferential.D K A f)) =
      d.liftKaehlerDifferential (KaehlerDifferential.D K A f) at he
    rw [Derivation.liftKaehlerDifferential_comp_D] at he
    change e (L (KaehlerDifferential.D K A f)) = 0 at hD
    exact he.symm.trans hD
  · rintro ⟨hf,hd⟩
    apply Ideal.span_le.mpr
    rintro z (hz | ⟨D,rfl⟩)
    · rw [Set.mem_singleton_iff.mp hz]
      exact hf
    · let d := (Algebra.linearMap A K).compDer D
      exact hd d
end GSTNativeTangentJacobianScreen
