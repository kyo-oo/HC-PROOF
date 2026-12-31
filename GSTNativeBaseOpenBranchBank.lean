import GSTNativeReducedBranchClassifier
import GSTNativeIntegralBaseDenominator
namespace GSTNativeBaseOpenBranchBank
open scoped BigOperators
variable {A R S I : Type*} [CommRing A] [CommRing R] [CommRing S] [Fintype I]

theorem bank_of_inverse (f : R →+* S) (d : R) (a : I → R)
    (hsum : d = ∑ i,a i) (horth : ∀ i j,i ≠ j → a i*a j=0)
    (hsq : ∀ i,a i*a i=d*a i) (z : S) (hz : f d*z=1) :
    ∃ e : I→S, (∀ i,e i*e i=e i) ∧ (∀ i j,i≠j→e i*e j=0) ∧
      (∑ i,e i)=1 ∧ (∀ i, f d*e i=f (a i)) := by
  let e : I→S := fun i => f (a i)*z
  refine ⟨e,?_,?_,?_,?_⟩
  · intro i
    have hh := congrArg f (hsq i)
    simp only [map_mul] at hh
    change (f (a i)*z)*(f (a i)*z)=f (a i)*z
    calc
      _=(f (a i)*f (a i))*z*z := by ring
      _=f d*f (a i)*z*z := by rw [hh]
      _=(f d*z)*(f (a i)*z) := by ring
      _=_ := by rw [hz,one_mul]
  · intro i j h
    have hh := congrArg f (horth i j h)
    simp only [map_mul,map_zero] at hh
    change (f (a i)*z)*(f (a j)*z)=0
    calc
      _=(f (a i)*f (a j))*z*z := by ring
      _=_ := by rw [hh,zero_mul,zero_mul]
  · change (∑ i,f (a i)*z)=1
    rw [← Finset.sum_mul,← map_sum,← hsum,hz]
  · intro i
    change f d*(f (a i)*z)=f (a i)
    calc
      _=(f d*z)*f (a i) := by ring
      _=_ := by rw [hz,one_mul]

theorem bank_over_base_open (f : R →+* S) (g : A →+* S)
    (d b : R) (c : A) (a : I → R)
    (hcross : f (d*b)=g c) (w : S) (hw : g c*w=1)
    (hsum : d=∑ i,a i) (horth : ∀ i j,i≠j→a i*a j=0)
    (hsq : ∀ i,a i*a i=d*a i) :
    ∃ e : I→S, (∀ i,e i*e i=e i) ∧ (∀ i j,i≠j→e i*e j=0) ∧
      (∑ i,e i)=1 ∧ (∀ i,f d*e i=f (a i)) := by
  apply bank_of_inverse f d a hsum horth hsq (f b*w)
  rw [← mul_assoc,← map_mul,hcross,hw]

/-- In the genuine principal open of the separator, every prime lies on
one and only one actual reduced irreducible component. -/
theorem unique_branch_away
    (P : I → Ideal R) (Q : Ideal R) [Q.IsPrime] (a : I→R) (d : R)
    (hsum : d=∑ i,a i) (horth : ∀ i j,i≠j→a i*a j=0)
    (hann : ∀ i x,x∈P i ↔ a i*x=0) (hd : d∉Q) : ∃! i,P i≤Q := by
  classical
  have hex : ∃ i,a i∉Q := by
    by_contra! h
    apply hd
    rw [hsum]
    exact Submodule.sum_mem Q (fun i _ => h i)
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_,?_⟩
  · intro x hx
    exact ((show Q.IsPrime from inferInstance).mem_or_mem_of_mul_eq_zero ((hann i x).mp hx)).resolve_left hi
  · intro j hj
    by_contra hji
    have hjx : a i∈P j := (hann j (a i)).mpr (horth j i hji)
    exact hi (hj hjx)

variable (A R) [IsDomain A] [Algebra A R]
    [IsReduced R] [IsNoetherianRing R] [Algebra.IsIntegral A R]

theorem actual_base_open_partition :
    letI : Fintype (GSTNativeReducedBranchClassifier.Branch R) :=
      (minimalPrimes.finite_of_isNoetherianRing R).fintype
    ∃ c : A, c≠0 ∧ ∀ Q : Ideal R, Q.IsPrime → algebraMap A R c∉Q →
      ∃! i : GSTNativeReducedBranchClassifier.Branch R, (i : Ideal R)≤Q := by
  classical
  letI : Fintype (GSTNativeReducedBranchClassifier.Branch R) :=
      (minimalPrimes.finite_of_isNoetherianRing R).fintype
  obtain ⟨a,d,hsum,hd,hreg,horth,hsq,hann,hsat⟩ :=
    GSTNativeReducedBranchClassifier.actual_minimal_prime_bank R
  obtain ⟨c,b,hc,hrel⟩ := GSTNativeIntegralBaseDenominator.integral_nonzerodivisor_base (A:=A) d hreg (Algebra.IsIntegral.isIntegral d)
  refine ⟨c,hc,?_⟩
  intro Q hQ hnot
  letI : Q.IsPrime := hQ
  apply unique_branch_away (fun i : GSTNativeReducedBranchClassifier.Branch R => (i : Ideal R)) Q a d hsum horth hann
  intro h
  exact hnot (hrel ▸ Q.mul_mem_right b h)

#print axioms bank_of_inverse
#print axioms bank_over_base_open
#print axioms unique_branch_away
#print axioms actual_base_open_partition
end GSTNativeBaseOpenBranchBank
