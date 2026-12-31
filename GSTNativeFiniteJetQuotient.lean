import GSTNativeDegreeBudgetedJet
import GSTNativeFiniteContactResultant
import GSTNativeSylvesterDegreeBudget
import Mathlib.RingTheory.Ideal.Quotient.Basic
open scoped BigOperators
noncomputable section
namespace GSTNativeFiniteJetQuotient
open MvPolynomial Polynomial
variable {σ K:Type*} [CommRing K]

/-- Actual finite jet ideal at the translated origin, retaining every
coefficient of total degree at most D. No supplied faithfulness axiom. -/
def jetIdeal (D:ℕ) : Ideal (MvPolynomial σ K) where
  carrier := {p | ∀ a:σ→₀ℕ, a.sum (fun _ n=>n)≤D → p.coeff a=0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    change (p+q).coeff a=0
    rw [MvPolynomial.coeff_add,hp a ha,hq a ha,add_zero]
  smul_mem' := by
    classical
    intro p q hq a ha
    change (p*q).coeff a=0
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro b hb
    have he : b.1+b.2=a := Finset.mem_antidiagonal.mp hb
    have hs : b.1.sum (fun _ n=>n)+b.2.sum (fun _ n=>n)=a.sum (fun _ n=>n) := by
      rw [←he,Finsupp.sum_add_index'] <;> simp
    rw [hq b.2 (by omega),mul_zero]

abbrev jetMap (D:ℕ) : MvPolynomial σ K →+* MvPolynomial σ K ⧸ jetIdeal (σ:=σ) (K:=K) D :=
  Ideal.Quotient.mk _

theorem jet_faithful (D:ℕ) (p:MvPolynomial σ K) (hdeg:p.totalDegree≤D)
    (h:jetMap D p=0) : p=0 := by
  exact GSTNativeDegreeBudgetedJet.mv_degree_jet_faithful p D hdeg (Ideal.Quotient.eq_zero_iff_mem.mp h)

variable {F:Type*} [Field F]
theorem degree_budgeted_component (ι:MvPolynomial σ K→+*F) (hi:Function.Injective ι)
    (f g:Polynomial (MvPolynomial σ K)) (d e:ℕ)
    (hf:f.Monic) (hirr:Irreducible (f.map ι))
    (hm:f.natDegree≤d) (hn:g.natDegree≤e)
    (hF:∀ i≤f.natDegree, (((f.coeff i).totalDegree:ℤ)+i)≤d)
    (hG:∀ i≤g.natDegree, (((g.coeff i).totalDegree:ℤ)+i)≤e)
    (hD:f.natDegree≠0 ∨ g.natDegree≠0)
    (y : MvPolynomial σ K ⧸ jetIdeal (d*e))
    (hfj:f.eval₂ (jetMap (d*e)) y=0) (hgj:g.eval₂ (jetMap (d*e)) y=0) :
    f ∣ g := by
  apply GSTNativeFiniteContactResultant.finite_jet_component_certificate ι hi (jetMap (d*e)) y f g hf hirr hD hfj hgj
  intro hz
  exact jet_faithful _ _ (GSTNativeSylvesterDegreeBudget.resultant_total_degree_le f g _ _ d e hm hn hF hG) hz

/-- In particular a monic minimal normal-degree candidate is uniquely
the actual global monic component whenever the actual factor is in
the bank and the degree-qualified jets vanish. -/
theorem monic_minimal_unique (f g:Polynomial (MvPolynomial σ K))
    (hf:f.Monic) (hg:g.Monic) (hd:f∣g) (hmin:g.natDegree≤f.natDegree) :
    g=f := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf hg hd hmin

#print axioms jetIdeal
#print axioms jet_faithful
#print axioms degree_budgeted_component
#print axioms monic_minimal_unique
end GSTNativeFiniteJetQuotient
