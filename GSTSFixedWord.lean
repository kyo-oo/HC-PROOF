module
public import GSTSConstructionField

/-!
The S fixed-word construction uses the horizontal four-power as the
address radix and a vertical three-power as the signed charge radix.
Each list starts with its least significant coordinate.
-/
public section
namespace GSTSConstructionField.FixedWord

def fold (r : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::w => a + r * fold r w

theorem last_carry (r a b : ℤ) (hr : 0 < r)
    (lo : -r < a) (hi : a < r) (h : a + r*b = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_cases hn : b < 0
    · have H := Int.mul_le_mul_of_nonneg_left (show b ≤ -1 by omega)
        (show 0 ≤ r by omega)
      rw [Int.mul_neg,Int.mul_one] at H
      omega
    by_cases hp : 0 < b
    · have H := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega)
        (show 0 ≤ r by omega)
      rw [Int.mul_one] at H
      omega
    omega
  rw [hb, Int.mul_zero, Int.add_zero] at h
  exact ⟨h,hb⟩

theorem address_injective (r : ℤ) (hr : 0 < r) (u v : List ℤ)
    (hlen : u.length = v.length)
    (hu : ∀ a ∈ u, 0 ≤ a ∧ a < r) (hv : ∀ a ∈ v, 0 ≤ a ∧ a < r)
    (he : fold r u = fold r v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have ha := hu a (by simp)
      have hb := hv b (by simp)
      simp only [fold] at he
      have h : (a-b)+r*(fold r u-fold r v) = 0 := by
        rw [Int.mul_sub]
        omega
      have c := last_carry r (a-b) _ hr (by omega) (by omega) h
      have eq := ih v (by simpa using hlen)
        (fun i hi => hu i (by simp [hi])) (fun i hi => hv i (by simp [hi]))
        (by omega)
      rw [eq, show a = b by omega]

theorem charge_zero_iff (r : ℤ) (hr : 0 < r) (u : List ℤ)
    (hu : ∀ a ∈ u, -r < a ∧ a < r) :
    fold r u = 0 ↔ ∀ a ∈ u, a = 0 := by
  induction u with
  | nil => simp [fold]
  | cons a u ih =>
    have ha := hu a (by simp)
    have hv := ih (fun i hi => hu i (by simp [hi]))
    constructor
    · intro h
      rw [fold] at h
      obtain ⟨h0,h1⟩ := last_carry _ _ _ hr ha.1 ha.2 h
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · exact e.trans h0
      · exact hv.mp h1 i e
    · intro h
      rw [fold, h a (by simp), hv.mpr (fun i hi => h i (by simp [hi]))]
      simp

theorem no_spurious_cancellation (m : ℕ) (u : List ℤ)
    (hu : ∀ a ∈ u, -(3:ℤ)^m < a ∧ a < (3:ℤ)^m)
    (live : ∃ a ∈ u, a ≠ 0) : fold ((3:ℤ)^m) u ≠ 0 := by
  obtain ⟨a,ha,ne⟩ := live
  intro h
  have hp : ∀ k : ℕ, 0 < (3:ℤ)^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      exact Int.mul_pos ih (by decide)
  exact ne ((charge_zero_iff _ (hp m) u hu).mp h a ha)

end GSTSConstructionField.FixedWord
#print axioms GSTSConstructionField.FixedWord.address_injective
#print axioms GSTSConstructionField.FixedWord.charge_zero_iff
#print axioms GSTSConstructionField.FixedWord.no_spurious_cancellation
