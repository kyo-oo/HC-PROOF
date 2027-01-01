import Mathlib.Tactic
namespace GSTNativeSharedSectionGram
open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℚ V]
def gram (a : ℚ) (i j : I) : ℚ := a * ((if i=j then 1 else 0)+1)
theorem gram_kernel_zero (a : ℚ) (ha : a≠0) (c : I → ℚ)
    (h : ∀ i, ∑ j, gram a i j*c j=0) : ∀ i, c i=0 := by
  classical
  have hrow (i : I) : c i + ∑ j, c j = 0 := by
    have hi := h i
    unfold gram at hi
    have hsingle : (∑ j : I, (if i=j then (1:ℚ) else 0)*c j) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have h2 : a*(c i + ∑ j,c j) = 0 := by
      have he : (∑ j : I, a * ((if i=j then 1 else 0)+1) * c j) = a*(c i + ∑ j,c j) := by
        calc
          _ = ∑ j : I, a * ((if i=j then 1 else 0)*c j + c j) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hsingle]
      rwa [he] at hi
    exact (mul_eq_zero.mp h2).resolve_left ha
  have hsum : (∑ i, c i) + (Fintype.card I : ℚ)*(∑ i,c i)=0 := by
    have ht : (∑ i : I, (c i + ∑ j,c j))=0 := by simp [hrow]
    simpa [Finset.sum_add_distrib] using ht
  have hfac : (1+(Fintype.card I : ℚ))*(∑ i,c i)=0 := by linarith
  have hz := (mul_eq_zero.mp hfac).resolve_left (by positivity)
  intro i
  simpa [hz] using hrow i
theorem contrast_gram (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (S : Option I → V) (a b : ℚ)
    (h : ∀ i j, B (S i) (S j) = if i=j then a else b) (i j : I) :
    B (S (some i)-S none) (S (some j)-S none) = gram (a-b) i j := by
  simp only [map_sub, LinearMap.sub_apply, h]
  by_cases hij : i=j <;> simp [hij,gram] <;> ring
end GSTNativeSharedSectionGram
