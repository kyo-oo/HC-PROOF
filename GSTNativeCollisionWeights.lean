import Mathlib
open scoped BigOperators
/-! Actual finite carriers and collision weights are independently
authenticated geometry receipts; this module records exact point-weight
arithmetic and a signed restriction fallback. Research draft, uncompiled. -/
namespace GSTNativeCollisionWeights

def layer (w k : ℕ) : ℕ := if k < w then 1 else 0

theorem layer_sum (w N : ℕ) :
    (∑ k ∈ Finset.range N, layer w k) = min N w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : N < w
    · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left (Nat.succ_le_of_lt h)]
      simp [layer,h]
    · have hw : w ≤ N := by omega
      rw [Nat.min_eq_right hw, Nat.min_eq_right (by omega : w ≤ N+1)]
      simp [layer,h]

theorem layer_sum_bounded (w N : ℕ) (h : w ≤ N) :
    (∑ k ∈ Finset.range N, layer w k) = w := by
  rw [layer_sum, Nat.min_eq_right h]

theorem weighted_layers {P : Type*} (s : Finset P) (w : P → ℕ)
    (r : P → ℚ) (D : ℕ) (h : ∀ x ∈ s, w x ≤ D) :
    (∑ k ∈ Finset.range D, ∑ x ∈ s, (if k < w x then r x else 0)) =
      ∑ x ∈ s, (w x : ℚ) * r x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hc : (∑ k ∈ Finset.range D, (layer (w x) k : ℚ)) = (w x : ℚ) := by
    have h' := congrArg (fun n : ℕ => (n : ℚ)) (layer_sum_bounded (w x) D (h x hx))
    simpa only [Nat.cast_sum] using h'
  calc
    _ = ∑ k ∈ Finset.range D, (layer (w x) k : ℚ) * r x := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkw : k < w x <;> simp [layer,hkw]
    _ = (∑ k ∈ Finset.range D, (layer (w x) k : ℚ)) * r x := by
      rw [Finset.sum_mul]
    _ = _ := by rw [hc]

section Tuples
variable {P : Type*} [DecidableEq P] {D : ℕ}

def tupleWeight (t : Fin D → P) (x : P) : ℕ :=
  ∑ i : Fin D, if t i = x then 1 else 0

theorem tupleWeight_le (t : Fin D → P) (x : P) : tupleWeight t x ≤ D := by
  calc
    _ ≤ ∑ _i : Fin D, (1 : ℕ) := by
      unfold tupleWeight
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : t i = x <;> simp [h]
    _ = D := by simp

theorem tuple_total (t : Fin D → P) (s : Finset P)
    (ht : ∀ i, t i ∈ s) : (∑ x ∈ s, tupleWeight t x) = D := by
  unfold tupleWeight
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i : Fin D, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single (t i)]
      · simp
      · intro b hb hne
        simp [hne.symm]
      · intro h
        exact (h (ht i)).elim
    _ = D := by simp
end Tuples

def mask (B : ℕ → Bool) (v : ℕ → ℚ) (i : ℕ) : ℚ :=
  (if B i then v i else 0) - (if B (i+1) then v i else 0)

theorem first_exit_mask (B : ℕ → Bool) (v : ℕ → ℚ) (N j : ℕ)
    (hj : j < N) (hbefore : ∀ i ≤ j, B i = true)
    (hafter : ∀ i, j < i → B i = false) :
    (∑ i ∈ Finset.range N, mask B v i) = v j := by
  rw [Finset.sum_eq_single j]
  · simp [mask, hbefore j le_rfl, hafter (j+1) (by omega : j < j+1)]
  · intro i hi hne
    by_cases hlt : i < j
    · simp [mask,hbefore i (by omega : i ≤ j),hbefore (i+1) (by omega : i+1 ≤ j)]
    · have hgt : j < i := by omega
      simp [mask,hafter i hgt,hafter (i+1) (by omega : j < i+1)]
  · intro hj'
    exact (hj' (Finset.mem_range.mpr hj)).elim

end GSTNativeCollisionWeights
