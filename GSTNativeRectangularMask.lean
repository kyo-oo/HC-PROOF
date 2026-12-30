import Mathlib
open scoped BigOperators
/-! Arithmetic receipts for actual rectangular rank strata and first-good
closed-support carrier masks. Geometric dimension bounds and individual
carrier reads are separate obligations. Research draft, uncompiled. -/
namespace GSTNativeRectangularMask

theorem rank_codim_gap (m t : ℕ) :
    (t+1)*(m+t)-t = m+t*(m+t) := by
  have h : (t+1)*(m+t) = m+t*(m+t)+t := by ring
  omega

theorem deeper_rank_positive (m t : ℕ) (ht : 0 < t) :
    m < (t+1)*(m+t)-t := by
  rw [rank_codim_gap]
  have hp : 0 < t*(m+t) := Nat.mul_pos ht (by omega)
  omega

theorem deep_codim_bound (m t : ℕ) (ht : 1 ≤ t) :
    2*(m+1) ≤ (t+1)*(m+t) := by
  exact Nat.mul_le_mul (by omega) (by omega)

theorem lower_block_deep_gap (a q t : ℕ) (ht : 0 < t) :
    a+q < (t+1)*(q+t)+(a-t) := by
  have h : (t+1)*(q+t)=q+t*(q+t)+t := by ring
  have hp : 0 < t*(q+t) := Nat.mul_pos ht (by omega)
  omega

def maskCount (n m : ℕ) : ℕ := (n-m)/(m+2)+1

theorem maskCount_bound (n m : ℕ) : n-m < maskCount n m * (m+2) := by
  unfold maskCount
  have hr := Nat.mod_lt (n-m) (show 0 < m+2 by omega)
  calc
    n-m = (n-m)%(m+2)+(m+2)*((n-m)/(m+2)) := (Nat.mod_add_div _ _).symm
    _ < (m+2)+(m+2)*((n-m)/(m+2)) := Nat.add_lt_add_right hr _
    _ = ((n-m)/(m+2)+1)*(m+2) := by ring

theorem dim_iterate (n m : ℕ) (h : ℕ → ℕ) (h0 : h 0 ≤ n)
    (hstep : ∀ i, h (i+1) ≤ h i - (m+2)) (i : ℕ) :
    h i ≤ n - i*(m+2) := by
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have he : (i+1)*(m+2)=i*(m+2)+(m+2) := by ring
    calc
      h (i+1) ≤ h i - (m+2) := hstep i
      _ ≤ (n-i*(m+2))-(m+2) := by omega
      _ = n-(i+1)*(m+2) := by rw [he]; omega

theorem mask_terminates (n m : ℕ) (hm : 0 < m)
    (h : ℕ → ℕ) (h0 : h 0 ≤ n)
    (hstep : ∀ i, h (i+1) ≤ h i - (m+2)) :
    h (maskCount n m) < m := by
  have hb := dim_iterate n m h h0 hstep (maskCount n m)
  have hc := maskCount_bound n m
  omega

section Read
variable {G : Type*} [AddCommGroup G]

theorem sum_read_differences (a : ℕ → G) (L : ℕ) :
    (∑ i ∈ Finset.range L, (a i-a (i+1))) = a 0-a L := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; abel

theorem first_good_mask (M : ℕ → Prop) [DecidablePred M]
    (v : ℕ → G) (target : G) (L : ℕ)
    (hstart : M 0) (hstop : ¬ M L)
    (hnest : ∀ i < L, M (i+1) → M i)
    (hgood : ∀ i < L, M i → ¬ M (i+1) → v i = target) :
    (∑ i ∈ Finset.range L,
      ((if M i then v i else 0) - (if M (i+1) then v i else 0))) = target := by
  have ht : ∀ i < L,
      ((if M i then v i else 0) - (if M (i+1) then v i else 0)) =
      ((if M i then target else 0) - (if M (i+1) then target else 0)) := by
    intro i hiL
    by_cases hn : M (i+1)
    · have hi := hnest i hiL hn
      simp [hi, hn]
    · by_cases hi : M i
      · simp [hi, hn, hgood i hiL hi hn]
      · simp [hi, hn]
  calc
    _ = ∑ i ∈ Finset.range L,
      ((if M i then target else 0) - (if M (i+1) then target else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ht i (Finset.mem_range.mp hi)
    _ = (if M 0 then target else 0) - (if M L then target else 0) :=
      sum_read_differences (fun i => if M i then target else 0) L
    _ = target := by simp [hstart, hstop]
end Read
end GSTNativeRectangularMask
