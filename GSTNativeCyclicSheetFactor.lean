import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Operations
namespace GSTNativeCyclicSheetFactor
variable {R : Type*} [CommRing R]
def diffFactor (w c : R) : ℕ → R
| 0 => 0
| n+1 => w^n + c*diffFactor w c n
theorem diff_identity (w c:R) (n:ℕ) :
    (w-c)*diffFactor w c n = w^n-c^n := by
  induction n with
  | zero => simp [diffFactor]
  | succ n ih =>
    calc
      _ = (w-c)*w^n+c*((w-c)*diffFactor w c n) := by rw [diffFactor]; ring
      _ = _ := by rw [ih,pow_succ,pow_succ]; ring
theorem diagonal_factor (c:R) (n:ℕ) :
    diffFactor c c (n+1) = ((n: R)+1)*c^n := by
  induction n with
  | zero => simp [diffFactor]
  | succ n ih =>
    change c^(n+1)+c*diffFactor c c (n+1)=((n.succ:R)+1)*c^n.succ
    rw [ih,Nat.cast_succ,pow_succ]
    ring
theorem local_sheet (J : Ideal R) (w c : R) (n:ℕ)
    (hu : IsUnit (diffFactor w c n)) (h : w^n-c^n ∈ J) : w-c ∈ J := by
  apply (Ideal.unit_mul_mem_iff_mem J hu).mp
  rw [mul_comm,diff_identity]
  exact h
theorem distinct_sheet_conflict (J : Ideal R) (w c r s : R)
    (hu : IsUnit ((r-s)*c)) (hr : w-r*c ∈ J) (hs : w-s*c ∈ J) : J = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hh : (r-s)*c ∈ J := by
    convert J.sub_mem hs hr using 1 <;> ring
  exact (Ideal.unit_mul_mem_iff_mem J hu).mp (by simpa using hh : (r-s)*c*1 ∈ J)
#print axioms diff_identity
#print axioms diagonal_factor
#print axioms local_sheet
#print axioms distinct_sheet_conflict
end GSTNativeCyclicSheetFactor
