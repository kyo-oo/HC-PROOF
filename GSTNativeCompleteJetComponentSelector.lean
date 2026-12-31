import GSTNativeJetSimpleRootReceipt
import GSTNativeMonogenicDegreeRecovery
open scoped BigOperators
noncomputable section
namespace GSTNativeCompleteJetComponentSelector
open GSTNativeJetSimpleRootReceipt GSTNativeMonogenicDegreeRecovery GSTNativeJetRootFactor
open GSTNativeFiniteJetQuotient GSTNativeJetResidue MvPolynomial Polynomial
variable {σ K F:Type*} [Field K] [Field F]

/-- An actual simple residue of a monic monogenic cut polynomial picks
its genuine global component. The degree-squared jet is computed by
the owner Newton law; it forces divisibility of every degree-qualified
candidate. The actual factor is the unique monic least normal-degree
candidate. The original good chart and actual irreducible factor
descent are the geometric inputs; no component label is postulated. -/
theorem complete_selector (ι:MvPolynomial σ K→+* F) (hi:Function.Injective ι)
    (f g:Polynomial (MvPolynomial σ K)) (hf:f.Monic) (hirr:Irreducible (f.map ι)) (hP:f*g≠0)
    (root0:K) (hf0:f.eval₂ MvPolynomial.constantCoeff root0=0)
    (hd:(f*g).derivative.eval₂ MvPolynomial.constantCoeff root0≠0) :
    let D := (full (f*g)).totalDegree*(full (f*g)).totalDegree
    ∃ y:MvPolynomial σ K ⧸ jetIdeal D,
      read0 D y=root0 ∧ (f*g).eval₂ (jetMap D) y=0 ∧ f.eval₂ (jetMap D) y=0 ∧
      ∀ h:Polynomial (MvPolynomial σ K), (full h).totalDegree≤(full (f*g)).totalDegree →
        h.eval₂ (jetMap D) y=0 →
        f∣h ∧ (h.Monic→h.natDegree≤f.natDegree→h=f) := by
  dsimp only
  let D := (full (f*g)).totalDegree*(full (f*g)).totalDegree
  have hp0 : (f*g).eval₂ MvPolynomial.constantCoeff root0=0 := by rw [Polynomial.eval₂_mul,hf0,zero_mul]
  obtain ⟨y,⟨hy,hroot⟩,_⟩:=actual_simple_root D (f*g) root0 hp0 hd
  have hfy := factor_from_root D f g root0 y hy hf0 hd hroot
  refine ⟨y,hy,hroot,hfy,?_⟩
  intro h hh hhy
  have hdiv : f∣h := recover_candidate ι hi (f*g) f h hf hirr (dvd_mul_right f g) hP hh y hfy hhy
  exact ⟨hdiv,fun hm hle=>monic_minimal_unique _ _ hf hm hdiv hle⟩

#print axioms complete_selector
end GSTNativeCompleteJetComponentSelector
