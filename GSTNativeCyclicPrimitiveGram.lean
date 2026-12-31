import GSTNativeCyclicSheetContacts
import Mathlib.Tactic
namespace GSTNativeCyclicPrimitiveGram
open scoped BigOperators
variable {n : ℕ}
def gramRead (a : Fin n → ℚ) (i : Fin n) := a i + ∑ j,a j

theorem gram_injective : Function.Injective (gramRead (n:=n)) := by
  intro a b h
  obtain ⟨w,hw,huniq⟩ := GSTNativeCyclicSheetContacts.solve_difference_reads (gramRead b)
  have ha : ∀ j,a j+∑ i,a i = gramRead b j := by
    intro j
    exact congrFun h j
  exact (huniq a ha).trans (huniq b (fun _=>rfl)).symm

/-- Exact nondegeneracy of the two-family primitive sheet pairing
once the independently measured self coefficient c is distinct from ±1. -/
theorem double_sheet_non_degenerate (c : ℚ) (hc : c^2 ≠ 1)
    (a b : Fin n → ℚ)
    (hA : ∀ i,c*gramRead a i+gramRead b i=0)
    (hB : ∀ i,gramRead a i+c*gramRead b i=0) :
    a=0 ∧ b=0 := by
  have ha (i : Fin n) : gramRead a i = 0 := by
    have he : (c^2-1)*gramRead a i=0 := by linear_combination c*hA i-hB i
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hc)
  have hb (i : Fin n) : gramRead b i = 0 := by simpa [ha i] using hA i
  refine ⟨gram_injective ?_,gram_injective ?_⟩ <;> funext i
  · simpa [gramRead] using ha i
  · simpa [gramRead] using hb i
#print axioms gram_injective
#print axioms double_sheet_non_degenerate
end GSTNativeCyclicPrimitiveGram
