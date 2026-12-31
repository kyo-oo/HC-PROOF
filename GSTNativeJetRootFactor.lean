import GSTNativeJetResidue
import Mathlib.Algebra.Polynomial.FieldDivision
open scoped BigOperators
noncomputable section
namespace GSTNativeJetRootFactor
open GSTNativeFiniteJetQuotient GSTNativeJetResidue MvPolynomial Polynomial
variable {σ K:Type*} [Field K]

theorem factor_from_root (D:ℕ) (f g:Polynomial (MvPolynomial σ K)) (root0:K)
    (y:MvPolynomial σ K ⧸ jetIdeal D) (hy:read0 D y=root0)
    (hf:f.eval₂ MvPolynomial.constantCoeff root0=0)
    (hd:(f*g).derivative.eval₂ MvPolynomial.constantCoeff root0≠0)
    (hroot:(f*g).eval₂ (jetMap D) y=0) : f.eval₂ (jetMap D) y=0 := by
  have hg : g.eval₂ MvPolynomial.constantCoeff root0≠0 := by
    intro h
    apply hd
    simp [Polynomial.derivative_mul,Polynomial.eval₂_add,Polynomial.eval₂_mul,hf,h]
  have hu : IsUnit (g.eval₂ (jetMap D) y) := unit_of_residue_nonzero D _ (by
    rw [Polynomial.hom_eval₂,hy]
    exact hg)
  rw [Polynomial.eval₂_mul] at hroot
  obtain ⟨u,hu⟩ := hu
  rw [←hu] at hroot
  calc
    f.eval₂ (jetMap D) y = (f.eval₂ (jetMap D) y * ↑u) * ↑u⁻¹ := by simp [mul_assoc]
    _ = 0 := by rw [hroot,zero_mul]

#print axioms factor_from_root
end GSTNativeJetRootFactor
