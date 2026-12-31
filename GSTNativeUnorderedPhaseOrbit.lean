import GSTNativeCorrelatedPhaseTrace
import Mathlib.Tactic
namespace GSTNativeUnorderedPhaseOrbit
theorem repeated_bit {n : ℕ} (hn : 2 < n) (w : Fin n → Bool) :
    ∃ i j, i ≠ j ∧ w i = w j := by
  by_contra h
  push_neg at h
  have hi : Function.Injective w := by
    intro i j hij
    by_contra hn'
    exact h i j hn' hij
  have hc := Fintype.card_le_of_injective w hi
  simp at hc
  omega
theorem alternating_word_zero {n : ℕ} (hn : 2 < n)
    (f : (Fin n → Bool) → ℚ)
    (hf : ∀ w i j, i ≠ j → f (fun k => w (Equiv.swap i j k)) = -f w)
    (w : Fin n → Bool) : f w = 0 := by
  obtain ⟨i,j,hij,he⟩ := repeated_bit hn w
  have hfix : (fun k => w (Equiv.swap i j k)) = w := by
    funext k
    by_cases hk : k=i
    · subst k; simp [he]
    · by_cases hk' : k=j
      · subst k; simp [he]
      · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  have hneg := hf w i j hij
  rw [hfix] at hneg
  linarith
theorem two_orbit_fixed {V : Type*} [AddCommGroup V]
    (T : V →+ V) (a : V) (h : T (T a) = a) :
    T (a + T a) = a + T a := by
  rw [map_add,h,add_comm]
theorem two_matching_square_nonzero (s : ℕ) (hs : 2 ≤ s) :
    2 * (-2 : ℤ)^s - 4 ≠ 0 := by
  let k := s-2
  have hk : s=2+k := by dsimp [k]; omega
  rw [hk,pow_add]
  norm_num
  omega
end GSTNativeUnorderedPhaseOrbit
