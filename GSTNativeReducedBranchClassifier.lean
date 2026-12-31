import GSTNativePrimeJetBank
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeReducedBranchClassifier
open scoped BigOperators
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem finite_reduced_bank (P : I → Ideal R)
    (hp : ∀ i, (P i).IsPrime)
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (hsep : ∀ x : R, (∀ i, x ∈ P i) → x = 0) :
    ∃ a : I → R, ∃ d : R,
      d = (∑ i, a i) ∧
      (∀ i, d ∉ P i) ∧
      (∀ x : R, d*x=0 → x=0) ∧
      (∀ i j, i ≠ j → a i*a j=0) ∧
      (∀ i, a i*a i=d*a i) ∧
      (∀ i x, x ∈ P i ↔ a i*x=0) ∧
      (∀ i x, x ∈ P i ↔ ∃ y : R, d*x=(d-a i)*y) := by
  classical
  obtain ⟨a,ha,hcross⟩ := GSTNativePrimeJetBank.finite_prime_separators P hp hincomp
  let d := ∑ i,a i
  have hres (i : I) : d-a i ∈ P i := by
    have he : d-a i = ∑ j ∈ Finset.univ.erase i, a j := by
      unfold d
      rw [← Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)]
      ring
    rw [he]
    exact Submodule.sum_mem _ fun j hj => hcross j i (Finset.mem_erase.mp hj).1
  have hd (i : I) : d ∉ P i := by
    intro h
    apply ha i
    have h' := (P i).sub_mem h (hres i)
    simpa using h'
  have hann (i : I) (x : R) : x ∈ P i ↔ a i*x=0 := by
    constructor
    · intro hx
      apply hsep
      intro j
      by_cases h : i=j
      · subst j
        exact (P i).mul_mem_left _ hx
      · exact (P j).mul_mem_right _ (hcross i j h)
    · intro hx
      exact ((hp i).mem_or_mem_of_mul_eq_zero hx).resolve_left (ha i)
  have horth (i j : I) (h : i ≠ j) : a i*a j=0 := by
    exact (hann i (a j)).mp (hcross j i h.symm)
  refine ⟨a,d,rfl,hd,?_,horth,?_,hann,?_⟩
  · intro x hx
    apply hsep
    intro i
    exact ((hp i).mem_or_mem_of_mul_eq_zero hx).resolve_left (hd i)
  · intro i
    have h := (hann i (d-a i)).mp (hres i)
    rw [mul_sub] at h
    linear_combination -h
  · intro i x
    constructor
    · intro hx
      refine ⟨x,?_⟩
      rw [sub_mul, (hann i x).mp hx, sub_zero]
    · rintro ⟨y,hy⟩
      have hz : d*x ∈ P i := by
        rw [hy]
        exact (P i).mul_mem_right _ (hres i)
      exact ((hp i).mem_or_mem hz).resolve_left (hd i)

variable (R) [IsReduced R] [IsNoetherianRing R]

abbrev Branch := ↥(minimalPrimes R)

theorem actual_minimal_prime_bank :
    letI : Fintype (Branch R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
    ∃ a : Branch R → R, ∃ d : R,
      d = (∑ i,a i) ∧ (∀ (i : Branch R),d ∉ (i : Ideal R)) ∧
      (∀ x : R,d*x=0 → x=0) ∧
      (∀ i j,i ≠ j → a i*a j=0) ∧
      (∀ i,a i*a i=d*a i) ∧
      (∀ (i : Branch R) x,x ∈ (i : Ideal R) ↔ a i*x=0) ∧
      (∀ (i : Branch R) x,x ∈ (i : Ideal R) ↔ ∃ y : R,d*x=(d-a i)*y) := by
  classical
  letI : Fintype (Branch R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  apply finite_reduced_bank (fun i : Branch R => (i : Ideal R))
  · intro i
    exact i.property.1.1
  · intro i j hij hle
    apply hij
    apply Subtype.ext
    exact le_antisymm (i.property.2 j.property.1 hle) hle
  · intro x hx
    have hm : x ∈ sInf (minimalPrimes R) := Ideal.mem_sInf.mpr fun P hP => hx ⟨P,hP⟩
    rw [show sInf (minimalPrimes R) = (⊥ : Ideal R) by
      rw [Ideal.sInf_minimalPrimes]
      change nilradical R = (⊥ : Ideal R)
      exact nilradical_eq_zero R] at hm
    exact Ideal.mem_bot.mp hm

section Away
variable {S : Type*} [CommRing S] [Algebra R S]
variable (d : R) [IsLocalization.Away d S]

theorem away_idempotent_bank (a : I → R)
    (hsum : d = ∑ i,a i)
    (horth : ∀ i j, i ≠ j → a i*a j=0)
    (hsq : ∀ i,a i*a i=d*a i) :
    ∃ e : I → S, (∀ i,e i*e i=e i) ∧
      (∀ i j,i ≠ j → e i*e j=0) ∧ (∑ i,e i)=1 := by
  let m := algebraMap R S
  let z : S := IsLocalization.Away.invSelf d
  have hz : m d * z = 1 := IsLocalization.Away.mul_invSelf d
  let e : I→S := fun i => m (a i)*z
  refine ⟨e,?_,?_,?_⟩
  · intro i
    have hh := congrArg m (hsq i)
    simp only [map_mul] at hh
    change (m (a i)*z)*(m (a i)*z)=m (a i)*z
    calc
      _ = (m (a i)*m (a i))*z*z := by ring
      _ = m d*m (a i)*z*z := by rw [hh]
      _ = (m d*z)*(m (a i)*z) := by ring
      _ = _ := by rw [hz,one_mul]
  · intro i j h
    have hh := congrArg m (horth i j h)
    simp only [map_mul,map_zero] at hh
    change (m (a i)*z)*(m (a j)*z)=0
    calc
      _ = (m (a i)*m (a j))*z*z := by ring
      _ = _ := by rw [hh,zero_mul,zero_mul]
  · change (∑ i,m (a i)*z)=1
    rw [← Finset.sum_mul, ← map_sum, ← hsum, hz]
end Away
#print axioms finite_reduced_bank
#print axioms actual_minimal_prime_bank
#print axioms away_idempotent_bank
end GSTNativeReducedBranchClassifier
