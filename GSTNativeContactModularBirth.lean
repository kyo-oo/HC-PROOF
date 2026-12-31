import GSTNativeContactParityBirth
import Mathlib.Data.Nat.Prime.Infinite

/-! Signed contact detection is complete over varying prime moduli. Unlike
unsigned parity it never requires the chosen q or denominator to be odd.
Actual independent global contact calibration is still required. -/
noncomputable section
namespace GSTNativeContactModularBirth
open GSTNativeContactParityBirth
open scoped BigOperators
variable {B C : Type*} [DecidableEq B]

def modularSigned (m : ℕ) (T : Finset C) (label : C → B)
    (w sign : C → ℤ) (b : B) : ZMod m :=
  ∑ c ∈ T.filter (fun c => label c = b), (w c : ZMod m) * (sign c : ZMod m)

theorem signed_cast_eq_modular (m : ℕ) (T : Finset C) (label : C → B)
    (w sign : C → ℤ) (b : B) :
    (signed T label w sign b : ZMod m) = modularSigned m T label w sign b := by
  unfold signed modularSigned
  simp only [Int.cast_sum, Int.cast_mul]

theorem exists_prime_detecting_integer (z : ℤ) (hz : z ≠ 0) :
    ∃ m : ℕ, Nat.Prime m ∧ z.natAbs < m ∧ (z : ZMod m) ≠ 0 := by
  obtain ⟨m, hm, hp⟩ := Nat.exists_infinite_primes (z.natAbs + 1)
  refine ⟨m, hp, by omega, ?_⟩
  intro hzero
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd z m).mp hzero
  have hle : m ≤ z.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero hdiv hz
  omega

section Read
variable {A : Type*} [AddCommMonoid A]
variable {q : A →+ ℚ} {atom : B → A}

theorem ContactReceipt.hit_of_modular (R : ContactReceipt (C:=C) q atom)
    (b : B) (m : ℕ)
    (hmod : modularSigned m R.contacts R.label R.weight R.orientation b ≠ 0) :
    q (atom b) ≠ 0 := by
  intro hq
  have hz : (signed R.contacts R.label R.weight R.orientation b : ℚ) = 0 := by
    rw [R.calibrated, hq, mul_zero]
  have hz' : signed R.contacts R.label R.weight R.orientation b = 0 := by exact_mod_cast hz
  apply hmod
  rw [← signed_cast_eq_modular, hz', Int.cast_zero]

theorem ContactReceipt.hit_iff_prime_modular
    (R : ContactReceipt (C:=C) q atom) (b : B) :
    q (atom b) ≠ 0 ↔ ∃ m : ℕ, Nat.Prime m ∧
      modularSigned m R.contacts R.label R.weight R.orientation b ≠ 0 := by
  constructor
  · intro hq
    have hD : (R.denominator : ℚ) ≠ 0 := by exact_mod_cast R.denominator_pos.ne'
    have hzq : (signed R.contacts R.label R.weight R.orientation b : ℚ) ≠ 0 := by
      rw [R.calibrated]
      exact mul_ne_zero hD hq
    have hz : signed R.contacts R.label R.weight R.orientation b ≠ 0 := by
      intro hz
      exact hzq (by rw [hz, Int.cast_zero])
    obtain ⟨m, hp, _, hm⟩ := exists_prime_detecting_integer _ hz
    exact ⟨m, hp, by rw [← signed_cast_eq_modular]; exact hm⟩
  · rintro ⟨m, _, hm⟩
    exact ContactReceipt.hit_of_modular R b m hm

theorem ContactReceipt.parity_zero_of_even_signed
    (R : ContactReceipt (C:=C) q atom) (b : B)
    (heven : (2 : ℤ) ∣ signed R.contacts R.label R.weight R.orientation b) :
    parity R.contacts R.label R.weight b = 0 := by
  rw [← signed_cast_eq_parity _ _ _ _ R.orientation_unit]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr heven
private theorem natAbs_sum_le {ι : Type*} (T : Finset ι) (a : ι → ℤ) :
    (∑ c ∈ T, a c).natAbs ≤ ∑ c ∈ T, (a c).natAbs := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem signed_natAbs_le_weight (R : ContactReceipt (C:=C) q atom) (b : B) :
    (signed R.contacts R.label R.weight R.orientation b).natAbs ≤
      ∑ c ∈ R.contacts, (R.weight c).natAbs := by
  unfold signed
  calc
    _ ≤ ∑ c ∈ R.contacts.filter (fun c => R.label c = b),
        (R.weight c * R.orientation c).natAbs := natAbs_sum_le _ _
    _ = ∑ c ∈ R.contacts.filter (fun c => R.label c = b), (R.weight c).natAbs := by
      apply Finset.sum_congr rfl
      intro c hc
      rcases R.orientation_unit c (Finset.mem_filter.mp hc).1 with h | h <;> simp [h]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- One prime chosen from unsigned total chain mass suffices for all
calibrated branches, independent of the individual signed reads. -/
theorem ContactReceipt.uniform_prime_complete
    (R : ContactReceipt (C:=C) q atom) :
    ∃ m : ℕ, Nat.Prime m ∧
      (∑ c ∈ R.contacts, (R.weight c).natAbs) < m ∧
      ∀ b : B, q (atom b) ≠ 0 ↔
        modularSigned m R.contacts R.label R.weight R.orientation b ≠ 0 := by
  obtain ⟨m,hm,hp⟩ := Nat.exists_infinite_primes
    ((∑ c ∈ R.contacts, (R.weight c).natAbs) + 1)
  refine ⟨m,hp,by omega,?_⟩
  intro b
  constructor
  · intro hq hzmod
    have hzq : (signed R.contacts R.label R.weight R.orientation b : ℚ) ≠ 0 := by
      rw [R.calibrated]
      exact mul_ne_zero (by exact_mod_cast R.denominator_pos.ne') hq
    have hz : signed R.contacts R.label R.weight R.orientation b ≠ 0 := by
      intro hz
      exact hzq (by rw [hz, Int.cast_zero])
    rw [← signed_cast_eq_modular] at hzmod
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hzmod
    have hle : m ≤ (signed R.contacts R.label R.weight R.orientation b).natAbs := by
      simpa using Int.natAbs_le_of_dvd_ne_zero hdiv hz
    have hb := signed_natAbs_le_weight R b
    omega
  · exact ContactReceipt.hit_of_modular R b m

end Read

section SchemePlacement
open AlgebraicGeometry
universe u
variable {X : Scheme.{u}} [DecidableEq X] (S : Finset X)
variable {p : ℕ} {q : AlgebraicCycle X ℚ →+ ℚ}

/-- One modulus is complete for all actual branch reads, on a genuine
calibrated same-X bank. It does not require an odd detector normalization. -/
theorem BranchContactReceipt.actual_uniform_modular
    (R : BranchContactReceipt (C:=C) S p q) :
    ∃ m : ℕ, Nat.Prime m ∧
      ∀ b : S, q (Function.locallyFinsuppWithin.single (b : X) (1 : ℚ)) ≠ 0 ↔
        modularSigned m R.receipt.contacts R.receipt.label R.receipt.weight R.receipt.orientation b ≠ 0 := by
  obtain ⟨m,hp,_,h⟩ := ContactReceipt.uniform_prime_complete R.receipt
  exact ⟨m,hp,h⟩

theorem BranchContactReceipt.actual_atom_hit_modular
    (R : BranchContactReceipt (C:=C) S p q) (m : ℕ)
    (hit : ∃ b : S, modularSigned m R.receipt.contacts R.receipt.label R.receipt.weight R.receipt.orientation b ≠ 0) :
    ∃ x ∈ S, Order.coheight x = p ∧
      q (Function.locallyFinsuppWithin.single x (1 : ℚ)) ≠ 0 := by
  obtain ⟨b,hb⟩ := hit
  exact ⟨b,b.property,R.grade b,ContactReceipt.hit_of_modular R.receipt b m hb⟩
end SchemePlacement

#print axioms BranchContactReceipt.actual_atom_hit_modular
#print axioms BranchContactReceipt.actual_uniform_modular
#print axioms ContactReceipt.uniform_prime_complete
#print axioms signed_cast_eq_modular
#print axioms exists_prime_detecting_integer
#print axioms ContactReceipt.hit_of_modular
#print axioms ContactReceipt.hit_iff_prime_modular
#print axioms ContactReceipt.parity_zero_of_even_signed
end GSTNativeContactModularBirth
