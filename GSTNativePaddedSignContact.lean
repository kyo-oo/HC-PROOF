import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Exact padded Boolean sign-world geometry index calculation.
The genuine geometric theorem supplies the minority-distance contact rule.
This file proves the predicted contact matrix and rank without importing
a class-existence or Hodge assertion.
-/
namespace GSTNativePaddedSignContact
open scoped BigOperators
noncomputable section

abbrev Coord (r p : ℕ) := Fin r ⊕ (Fin p ⊕ Fin (p+1))

def sourceSign {r p : ℕ} (u : Fin r → Bool) : Coord r p → Bool :=
  Sum.elim u (fun _ => false)

def testSign {r p : ℕ} (v : Fin r → Bool) : Coord r p → Bool :=
  Sum.elim v (Sum.elim (fun _ => true) (fun _ => false))

def hamming {I : Type*} [Fintype I] (u v : I → Bool) : ℕ :=
  ∑ i, if u i = v i then 0 else 1

theorem hamming_le {I : Type*} [Fintype I] (u v : I → Bool) :
    hamming u v ≤ Fintype.card I := by
  classical
  unfold hamming
  calc
    _ ≤ ∑ i : I, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split <;> omega
    _ = _ := by simp

theorem hamming_zero_iff {I : Type*} [Fintype I] (u v : I → Bool) :
    hamming u v = 0 ↔ u = v := by
  classical
  unfold hamming
  constructor
  · intro h
    funext i
    by_contra hi
    have hb := Finset.single_le_sum (f := fun j : I => if u j = v j then 0 else 1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [if_neg hi, h] at hb
    omega
  · rintro rfl
    simp

theorem padded_hamming {r p : ℕ} (u v : Fin r → Bool) :
    hamming (sourceSign (p:=p) u) (testSign v) = p + hamming u v := by
  classical
  unfold hamming sourceSign testSign Coord
  simp [Fintype.sum_sum_type, add_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : u i = v i <;> simp [h]

def minorDistance {r p : ℕ} (u v : Fin r → Bool) : ℕ :=
  let d := hamming (sourceSign (p:=p) u) (testSign v)
  min d ((r + 2*p + 1)-d)

theorem padded_minor_eq_iff {r p : ℕ} (u v : Fin r → Bool) :
    minorDistance (p:=p) u v = p ↔ u = v := by
  classical
  unfold minorDistance
  rw [padded_hamming]
  dsimp
  have hle := hamming_le u v
  have hn : hamming u v ≤ r := by simpa using hle
  constructor
  · intro he
    have hh : hamming u v = 0 := by omega
    exact (hamming_zero_iff u v).mp hh
  · rintro rfl
    rw [(hamming_zero_iff u u).mpr rfl]
    omega

theorem padded_minor_gt {r p : ℕ} {u v : Fin r → Bool} (hne : u ≠ v) :
    p < minorDistance (p:=p) u v := by
  classical
  unfold minorDistance
  rw [padded_hamming]
  dsimp
  have hle := hamming_le u v
  have hn : hamming u v ≤ r := by simpa using hle
  have hnon : hamming u v ≠ 0 := fun h => hne ((hamming_zero_iff u v).mp h)
  omega

def contactKernel {r : ℕ} (p : ℕ) (u v : Fin r → Bool) : ℚ :=
  if minorDistance (p:=p) u v = p then 1 else 0

theorem contact_eq_delta {r : ℕ} (p : ℕ) (u v : Fin r → Bool) :
    contactKernel p u v = if u=v then 1 else 0 := by
  classical
  simp [contactKernel,padded_minor_eq_iff]

theorem contact_read {r : ℕ} (p : ℕ) (c : (Fin r → Bool) → ℚ) (v : Fin r → Bool) :
    ∑ u : Fin r → Bool, contactKernel p u v * c u = c v := by
  classical
  simp [contact_eq_delta]

/-- Any independently authenticated true contact family with these exact
reads gives a linearly independent class bank. No such bank is assumed
for arbitrary X. -/
theorem actual_contact_bank_independent {r : ℕ} (p : ℕ)
    {H : Type*} [AddCommGroup H] [Module ℚ H]
    (C : (Fin r → Bool) → H) (T : (Fin r → Bool) → H →ₗ[ℚ] ℚ)
    (h : ∀ u v, T v (C u) = contactKernel p u v) :
    LinearIndependent ℚ C := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  have e := congrArg (T v) hc
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at e
  calc
    c v = ∑ u : Fin r → Bool, contactKernel p u v * c u := (contact_read p c v).symm
    _ = 0 := by simpa only [h,mul_comm] using e

/-- Independent signed creation/survival packets relative to any reference word. -/
theorem actual_contact_contrasts_independent {r : ℕ} (p : ℕ)
    {H : Type*} [AddCommGroup H] [Module ℚ H]
    (C : (Fin r → Bool) → H) (T : (Fin r → Bool) → H →ₗ[ℚ] ℚ)
    (h : ∀ u v, T v (C u) = contactKernel p u v) (ref : Fin r → Bool) :
    LinearIndependent ℚ (fun u : {u : Fin r → Bool // u ≠ ref} => C u.val - C ref) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  have e := congrArg (T v.val) hc
  simp only [map_sum,map_smul,map_sub,map_zero,smul_eq_mul,h,contact_eq_delta] at e
  have hn : ref ≠ v.val := Ne.symm v.property
  simp only [hn,if_false,sub_zero] at e
  calc
    c v = ∑ i : {u : Fin r → Bool // u ≠ ref}, c i * (if i.val = v.val then 1 else 0) := by
      simp [Subtype.val_injective.eq_iff]
    _ = 0 := e

#print axioms padded_hamming
#print axioms padded_minor_eq_iff
#print axioms padded_minor_gt
#print axioms actual_contact_bank_independent
#print axioms actual_contact_contrasts_independent
end
end GSTNativePaddedSignContact
