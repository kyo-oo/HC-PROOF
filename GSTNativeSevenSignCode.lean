import Mathlib.Tactic
namespace GSTNativeSevenSignCode
def bitDot (u : Fin 8) (i : Fin 7) : Bool :=
  Bool.xor (Bool.xor (u.val.testBit 0 && (i.val+1).testBit 0)
    (u.val.testBit 1 && (i.val+1).testBit 1))
    (u.val.testBit 2 && (i.val+1).testBit 2)
theorem free_shift_gate : ∀ u : Fin 8, u ≠ 0 →
    ∃ i : Fin 7, bitDot u i = false ∧ bitDot u (i+1) = true := by decide
theorem every_slot_active : ∀ i : Fin 7, ∃ u : Fin 8, bitDot u i = true := by decide
theorem distinct_slots_separated : ∀ i j : Fin 7, i ≠ j →
    ∃ u : Fin 8, bitDot u i ≠ bitDot u j := by decide
theorem four_slot_invariant : ∀ u : Fin 8,
    Bool.xor (Bool.xor (bitDot u 0) (bitDot u 1))
      (Bool.xor (bitDot u 3) (bitDot u 6)) = false := by decide
end GSTNativeSevenSignCode
