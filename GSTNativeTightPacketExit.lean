import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeTightPacketExit
open scoped BigOperators
variable {I : Type*} [Fintype I]
theorem packet_deficit_exit (S : Finset I) (read deficit : I → ℝ)
    (η N L ε : ℝ) (hη : 0 < η) (hN : 0 < N) (hL : 0 < L) (hε : 0 ≤ ε)
    (hgross : η*N ≤ ∑ i ∈ S, read i)
    (hread : ∀ i ∈ S, read i ≤ L)
    (hnonneg : ∀ i, 0 ≤ deficit i)
    (hbudget : ∑ i, deficit i ≤ ε*N) :
    ∃ i ∈ S, η*deficit i ≤ L*ε := by
  classical
  have hcard : η*N ≤ (S.card:ℝ)*L := calc
    η*N ≤ ∑ i ∈ S, read i := hgross
    _ ≤ ∑ _i ∈ S, L := Finset.sum_le_sum hread
    _ = _ := by simp
  have hs : S.Nonempty := by
    by_contra h
    have h0 : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul] at hcard
    exact (not_le_of_gt (mul_pos hη hN)) hcard
  have hsub : (∑ i ∈ S, deficit i) ≤ ε*N :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => hnonneg i)).trans hbudget
  by_contra! h
  obtain ⟨i,hi⟩ := hs
  have hstrict : (∑ _j ∈ S, L*ε) < ∑ j ∈ S, η*deficit j :=
    Finset.sum_lt_sum (fun j hj => (h j hj).le) ⟨i,hi,h i hi⟩
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hstrict
  have hlow := mul_le_mul_of_nonneg_right hcard hε
  have hupper := mul_le_mul_of_nonneg_left hsub hη.le
  nlinarith only [hstrict,hlow,hupper]
end GSTNativeTightPacketExit
