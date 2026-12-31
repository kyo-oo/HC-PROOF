import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Set.Image

/-! Exact normal-coordinate depth bound for the native finite-box comparison:
each generated axis is killed by its own prescribed positive power. The
sum of the retained degrees plus one is a uniform vanishing depth. This is
an ideal containment in the actual ring, not just coefficient arithmetic. -/
namespace GSTNativeBoxNilpotence
open scoped BigOperators

variable {R ι : Type*} [CommSemiring R]

/-- Sharpen the usual sum-of-powers depth by one. -/
theorem sup_pow_succ_sum_le (I K : Ideal R) (a b : ℕ) :
    (I ⊔ K) ^ (a + b + 1) ≤ I ^ (a + 1) ⊔ K ^ (b + 1) := by
  rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  by_cases hn : a + 1 ≤ i
  · exact Ideal.mul_le_right.trans (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right hn).trans le_sup_left))
  · refine Ideal.mul_le_right.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right ?_).trans le_sup_right))
    omega

/-- Local finite-jet depth for any finite family of generators and any ideal
containing their individual axis powers. -/
theorem generated_axis_depth_on (s : Finset ι) (x : ι → R) (a : ι → ℕ)
    (J : Ideal R) (h : ∀ i ∈ s, x i ^ (a i + 1) ∈ J) :
    (Ideal.span (x '' (s : Set ι))) ^ ((∑ i ∈ s, a i) + 1) ≤ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert,
        Finset.sum_insert hi]
      have hx : (Ideal.span ({x i} : Set R)) ^ (a i + 1) ≤ J := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
        exact h i (Finset.mem_insert_self i s)
      have hs : (Ideal.span (x '' (s : Set ι))) ^ ((∑ j ∈ s, a j) + 1) ≤ J :=
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      exact (sup_pow_succ_sum_le _ _ _ _).trans (sup_le hx hs)

/-- Exact bound (N = 1 + Σ_i (w_i - 1)) for positive widths. -/
theorem generated_axis_depth [Fintype ι] (x : ι → R) (w : ι → ℕ)
    (J : Ideal R) (hw : ∀ i, 0 < w i) (h : ∀ i, x i ^ w i ∈ J) :
    (Ideal.span (Set.range x)) ^ (1 + ∑ i, (w i - 1)) ≤ J := by
  classical
  have hk : ∀ i ∈ (Finset.univ : Finset ι), x i ^ ((w i - 1) + 1) ∈ J := by
    intro i _
    rw [Nat.sub_add_cancel (hw i)]
    exact h i
  simpa [add_comm] using
    (generated_axis_depth_on Finset.univ x (fun i => w i - 1) J hk)

theorem generated_axis_depth_for_power_ideal [Fintype ι]
    (x : ι → R) (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    (Ideal.span (Set.range x)) ^ (1 + ∑ i, (w i - 1)) ≤
      Ideal.span (Set.range fun i => x i ^ w i) := by
  apply generated_axis_depth x w _ hw
  intro i
  exact Ideal.subset_span ⟨i, rfl⟩

/-- If a width is zero, its nominal power is one and the ideal is
automatically the whole ring; thus the depth formula also covers zero
widths. -/
theorem generated_axis_depth_any [Fintype ι] (x : ι → R) (w : ι → ℕ)
    (J : Ideal R) (h : ∀ i, x i ^ w i ∈ J) :
    (Ideal.span (Set.range x)) ^ (1 + ∑ i, (w i - 1)) ≤ J := by
  classical
  by_cases hw : ∀ i, 0 < w i
  · exact generated_axis_depth x w J hw h
  · push_neg at hw
    obtain ⟨i, hi⟩ := hw
    have hz : w i = 0 := by omega
    have h1 : (1 : R) ∈ J := by simpa [hz] using h i
    rw [(Ideal.eq_top_iff_one J).mpr h1]
    exact le_top

end GSTNativeBoxNilpotence
