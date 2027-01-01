import GSTNativeSharedSectionGram
import Mathlib.Tactic
namespace GSTNativeMultiPhaseCoverGram
open scoped BigOperators
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def shiftedGram (a : ℚ) (i j : I) : ℚ := a * (if i=j then 1 else 0) + 1
theorem shifted_kernel_zero (a : ℚ) (ha : a ≠ 0)
    (hb : a + (Fintype.card I : ℚ) ≠ 0) (c : I → ℚ)
    (h : ∀ i, ∑ j, shiftedGram a i j * c j = 0) : ∀ i, c i = 0 := by
  classical
  have hrow (i : I) : a*c i + ∑ j,c j = 0 := by
    have hi := h i
    have hs : (∑ j : I, (if i=j then (1:ℚ) else 0)*c j) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have he : (∑ j : I, shiftedGram a i j*c j) = a*c i + ∑ j,c j := by
      calc
        _ = ∑ j : I, (a*((if i=j then 1 else 0)*c j)+c j) := by
          apply Finset.sum_congr rfl
          intro j _
          unfold shiftedGram
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    rwa [he] at hi
  have hsum : a*(∑ i,c i) + (Fintype.card I : ℚ)*(∑ i,c i) = 0 := by
    have ht : (∑ i : I, (a*c i + ∑ j,c j)) = 0 := by simp [hrow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    simpa using ht
  have hf : (a+(Fintype.card I : ℚ))*(∑ i,c i) = 0 := by rw [add_mul,hsum]
  have hz := (mul_eq_zero.mp hf).resolve_left hb
  intro i
  have hi : a*c i=0 := by simpa [hz] using hrow i
  exact (mul_eq_zero.mp hi).resolve_left ha

theorem tensor_kernel_zero (a b : ℚ) (ha : a ≠ 0) (hab : a + (Fintype.card I : ℚ) ≠ 0)
    (hb : b ≠ 0) (c : I → J → ℚ)
    (h : ∀ i k, ∑ j, ∑ l, shiftedGram a i j * GSTNativeSharedSectionGram.gram b k l * c j l = 0) :
    ∀ i k, c i k = 0 := by
  classical
  have hd (k : J) : ∀ j, ∑ l, GSTNativeSharedSectionGram.gram b k l * c j l = 0 := by
    let d : I → ℚ := fun j => ∑ l, GSTNativeSharedSectionGram.gram b k l * c j l
    have hh : ∀ i, ∑ j, shiftedGram a i j * d j=0 := by
      intro i
      calc
        _ = ∑ j, ∑ l, shiftedGram a i j * GSTNativeSharedSectionGram.gram b k l * c j l := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [d]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
        _ = 0 := h i k
    exact shifted_kernel_zero a ha hab d hh
  intro i
  exact GSTNativeSharedSectionGram.gram_kernel_zero b hb (c i) (fun k => hd k i)
end GSTNativeMultiPhaseCoverGram
