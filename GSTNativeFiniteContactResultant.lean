import Mathlib.RingTheory.Polynomial.Resultant.Basic
import GSTNativeMonicKernelDescent

/-! Exact algebraic part of finite-contact navigation: a genuine root
jet annihilates the Sylvester determinant, by its adjugate identity.
A separately computed coefficient-degree bound and faithful jet read
then recover the actual global monic component, not a finite sheet. -/
noncomputable section
namespace GSTNativeFiniteContactResultant
open Polynomial
variable {R J F : Type*} [CommRing R] [CommRing J] [Field F]

theorem shared_jet_resultant (φ : R →+* J) (y : J) (f g : R[X])
    (hD : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (hf : f.eval₂ φ y = 0) (hg : g.eval₂ φ y = 0) :
    φ (f.resultant g) = 0 := by
  obtain ⟨a,b,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hD
  have hh := congrArg (Polynomial.eval₂RingHom φ y) he
  simpa [hf,hg] using hh.symm

theorem monic_component_of_resultant_zero (ι : R →+* F) (hi : Function.Injective ι)
    (f g : R[X]) (hf : f.Monic) (hirr : Irreducible (f.map ι))
    (hzero : f.resultant g = 0) : f ∣ g := by
  have hres : (f.map ι).resultant (g.map ι) = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hi,Polynomial.natDegree_map_eq_of_injective hi,
      Polynomial.resultant_map_map,hzero,map_zero]
  have hn : ¬ IsCoprime (f.map ι) (g.map ι) := (Polynomial.resultant_eq_zero_iff.mp hres).2
  have hd : f.map ι ∣ g.map ι := by
    by_contra hnd
    exact hn ((Irreducible.coprime_iff_not_dvd hirr).mpr hnd)
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hf).mp
  apply (Polynomial.map_eq_zero_iff hi).mp
  rw [Polynomial.map_modByMonic _ hf]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hf.map _)).mpr hd

theorem finite_jet_component_certificate (ι : R →+* F) (hi : Function.Injective ι)
    (φ : R →+* J) (y : J) (f g : R[X])
    (hf : f.Monic) (hirr : Irreducible (f.map ι))
    (hD : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (hfjet : f.eval₂ φ y=0) (hgjet : g.eval₂ φ y=0)
    (hfaithful : φ (f.resultant g)=0 → f.resultant g=0) :
    f ∣ g :=
  monic_component_of_resultant_zero ι hi f g hf hirr
    (hfaithful (shared_jet_resultant φ y f g hD hfjet hgjet))

#print axioms shared_jet_resultant
#print axioms monic_component_of_resultant_zero
#print axioms finite_jet_component_certificate
end GSTNativeFiniteContactResultant
