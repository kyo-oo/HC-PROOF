import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
noncomputable section
namespace GSTNativeFiniteLinearFormGrid
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
theorem finite_scalar_avoid (S : Finset K) (d : ℕ) (h : S.card ≤ d) :
    ∃ t : ℕ, t ≤ d ∧ (t:K) ∉ S := by
  classical
  let candidates := (Finset.range (d+1)).image (fun i : ℕ => (i:K))
  have hc : candidates.card = d+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  by_contra! hn
  have hsub : candidates ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hn i (by have hi2 := Finset.mem_range.mp hi; omega)
  have := Finset.card_le_card hsub
  omega
theorem finite_grid_witness {I : Type*} [DecidableEq I] (s : Finset I) (d r : ℕ)
    (hd : s.card ≤ d) (v : I → Fin r → K) (hv : ∀ i ∈ s, ∃ j, v i j ≠ 0) :
    ∃ a : Fin r → ℕ, (∀ j, a j ≤ d) ∧
       ∀ i ∈ s, (∑ j, (a j:K) * v i j) ≠ 0 := by
  classical
  induction r generalizing s with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro i hi
    obtain ⟨j,_⟩ := hv i hi
    exact Fin.elim0 j
  | succ r ih =>
    let z := s.filter (fun i => v i (Fin.last r)=0)
    have hzcard : z.card ≤ d := (Finset.card_filter_le _ _).trans hd
    have hz : ∀ i ∈ z, ∃ j : Fin r, v i j.castSucc ≠ 0 := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      obtain ⟨j,hj⟩ := hv i hi'.1
      refine Fin.lastCases ?_ ?_ j hj
      · intro h; exact False.elim (h hi'.2)
      · intro j h; exact ⟨j,h⟩
    obtain ⟨a,ha,hcert⟩ := ih z hzcard (fun i j => v i j.castSucc) hz
    let b := (s.filter (fun i => v i (Fin.last r)≠0)).image
      (fun i => -(∑ j, (a j:K)*v i j.castSucc) / v i (Fin.last r))
    have hb : b.card ≤ d := (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hd
    obtain ⟨t,ht,havoid⟩ := finite_scalar_avoid b d hb
    refine ⟨Fin.snoc a t, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using ht
      · intro j; simpa using ha j
    · intro i hi
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hzero : v i (Fin.last r)=0
      · simp only [hzero, mul_zero, add_zero]
        exact hcert i (Finset.mem_filter.mpr ⟨hi,hzero⟩)
      · intro heq
        apply havoid
        apply Finset.mem_image.mpr
        refine ⟨i,Finset.mem_filter.mpr ⟨hi,hzero⟩, ?_⟩
        apply (div_eq_iff hzero).2
        linear_combination -heq
end GSTNativeFiniteLinearFormGrid
