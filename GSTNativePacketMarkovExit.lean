import GSTNativeTightPacketExit
import GSTNativeAveragedMonodromyDiscard
import Mathlib.Tactic
namespace GSTNativePacketMarkovExit
open scoped BigOperators
variable {I : Type*} [Fintype I]
theorem repaired_bank_exit (S : Finset I) (read defect : I → ℝ)
    (η N Q ε : ℝ) (hη : 0 < η) (hN : 0 < N) (hQ : 0 < Q) (hε : 0 ≤ ε)
    (hread : η*N ≤ ∑ i ∈ S,read i)
    (hQb : ∀ i ∈ S, read i ≤ Q)
    (hd : ∀ i, 0 ≤ defect i)
    (hdef : ∑ i,defect i ≤ ε*N) :
    ∃ i ∈ S, read i ≥ η*N/(2*Fintype.card I) ∧
      (η/2)*defect i ≤ Q*ε := by
  classical
  have hI : 0 < (Fintype.card I : ℝ) := by
    by_contra! hn
    have hc : Fintype.card I=0 := by exact_mod_cast le_antisymm hn (by positivity : (0:ℝ) ≤ Fintype.card I)
    have hS : S=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa [hc] using Finset.card_le_univ S))
    simp [hS] at hread
    exact (not_le_of_gt (mul_pos hη hN)) hread
  let t := η*N/(2*Fintype.card I)
  have ht : 0 ≤ t := by positivity
  let U := S.filter (fun i => t ≤ read i)
  have hsmall : ∑ i ∈ S \ U,read i ≤ (Fintype.card I : ℝ)*t := by
    calc
      _ ≤ ∑ _i ∈ S \ U,t := by
        apply Finset.sum_le_sum
        intro i hi
        have hmem := Finset.mem_sdiff.mp hi
        exact le_of_lt (lt_of_not_ge (fun hge => hmem.2 (Finset.mem_filter.mpr ⟨hmem.1,hge⟩)))
      _ = ((S\U).card : ℝ)*t := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (S\U)) ht
  have hEq : (∑ i ∈ S\U,read i)+(∑ i∈U, read i)=∑ i∈S,read i :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have he : (Fintype.card I : ℝ)*t=η*N/2 := by
    dsimp [t]
    field_simp
    all_goals ring
  have hU : (η/2)*N ≤ ∑ i∈U,read i := by linarith
  obtain ⟨i,hi,hdi⟩ := GSTNativeTightPacketExit.packet_deficit_exit U read defect (η/2) N Q ε
    (by positivity) hN hQ hε hU (fun j hj => hQb j (Finset.mem_filter.mp hj).1) hd hdef
  exact ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,hdi⟩
end GSTNativePacketMarkovExit
