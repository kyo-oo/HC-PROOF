import GSTNativeJetRootFactor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
open scoped BigOperators
noncomputable section
namespace GSTNativeMonogenicDegreeRecovery
open GSTNativeFiniteJetQuotient GSTNativeJetRootFactor GSTNativeJetResidue MvPolynomial Polynomial
variable {σ K:Type*} [Field K]

def full (p:Polynomial (MvPolynomial σ K)) := (MvPolynomial.optionEquivLeft K σ).symm p

theorem budget_of_full (p:Polynomial (MvPolynomial σ K)) (d:ℕ)
    (hd:(full p).totalDegree≤d) :
    p.natDegree≤d ∧ ∀ i≤p.natDegree, ((p.coeff i).totalDegree:ℤ)+i≤d := by
  have hN : p.natDegree=(full p).degreeOf none := by
    simpa [full] using MvPolynomial.natDegree_optionEquivLeft K (full p)
  have hN' : p.natDegree≤(full p).totalDegree := hN.le.trans (MvPolynomial.degreeOf_le_totalDegree _ _)
  refine ⟨hN'.trans hd,?_⟩
  intro i hi
  have h := MvPolynomial.totalDegree_coeff_optionEquivLeft_add_le K σ (full p) i (hi.trans hN')
  have h' : (p.coeff i).totalDegree+i≤(full p).totalDegree := by simpa [full] using h
  exact_mod_cast h'.trans hd

theorem factor_full_budget (f P:Polynomial (MvPolynomial σ K)) (hd:f∣P) (hP:P≠0) :
    (full f).totalDegree≤(full P).totalDegree := by
  apply MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd (MvPolynomial.optionEquivLeft K σ).symm hd)
  intro h
  apply hP
  apply (MvPolynomial.optionEquivLeft K σ).symm.injective
  simpa [full] using h

variable {F:Type*} [Field F]
theorem recover_candidate (ι:MvPolynomial σ K→+*F) (hi:Function.Injective ι)
    (P f g:Polynomial (MvPolynomial σ K)) (hf:f.Monic) (hirr:Irreducible (f.map ι))
    (hfd:f∣P) (hP:P≠0) (hg:(full g).totalDegree≤(full P).totalDegree)
    (y:MvPolynomial σ K ⧸ jetIdeal ((full P).totalDegree*(full P).totalDegree))
    (hfy:f.eval₂ (jetMap ((full P).totalDegree*(full P).totalDegree)) y=0)
    (hgy:g.eval₂ (jetMap ((full P).totalDegree*(full P).totalDegree)) y=0) : f∣g := by
  let d := (full P).totalDegree
  obtain ⟨hm,hF⟩ := budget_of_full f d (factor_full_budget f P hfd hP)
  obtain ⟨hn,hG⟩ := budget_of_full g d hg
  have hpos := hirr.natDegree_pos
  rw [Polynomial.natDegree_map_eq_of_injective hi] at hpos
  exact degree_budgeted_component ι hi f g d d hf hirr hm hn hF hG (Or.inl (Nat.ne_of_gt hpos)) y hfy hgy

#print axioms budget_of_full
#print axioms factor_full_budget
#print axioms recover_candidate
end GSTNativeMonogenicDegreeRecovery
