import Mathlib.Tactic
namespace GSTNativeCommonCurveGram
open scoped BigOperators
def cup {h : ℕ} (i j : Fin h) (u v : Bool) : ℤ :=
  if i=j then (if u=v then 0 else if u then -1 else 1) else 0
def mixedGram {h : ℕ} (i j : Fin h) : ℤ :=
  -(cup i j false false * cup i j true true) +
  cup i j false true * cup i j true false +
  cup i j true false * cup i j false true -
  cup i j true true * cup i j false false
theorem exact_mixed_gram {h : ℕ} (i j : Fin h) :
    mixedGram i j = if i=j then -2 else 0 := by
  by_cases hij : i=j <;> simp [mixedGram,cup,hij]
theorem full_cross_square (h : ℕ) :
    (∑ i : Fin h, ∑ j : Fin h, mixedGram i j) = -2*(h:ℤ) := by
  simp_rw [exact_mixed_gram]
  simp <;> ring
theorem degree_scaled_square (h d e : ℕ) :
    (d:ℤ)*(e:ℤ)*(∑ i : Fin h, ∑ j : Fin h, mixedGram i j) = -2*(h:ℤ)*(d:ℤ)*(e:ℤ) := by
  rw [full_cross_square]
  ring
end GSTNativeCommonCurveGram
