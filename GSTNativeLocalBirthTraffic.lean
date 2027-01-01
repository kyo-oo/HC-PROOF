import GSTNativeTightPacketExit
namespace GSTNativeLocalBirthTraffic
open scoped BigOperators
variable {I : Type*} [Fintype I]
theorem macro_exit (read rad traffic deficit : I → ℝ) (C R B η Q τ ε N : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hτ : 0 ≤ τ) (hQ : 0 < Q)
    (hε : 0 ≤ ε) (hN : 0 < N) (hg : 0 < η-C*R*B-τ)
    (hcount : (Fintype.card I : ℝ) ≤ N)
    (hb : ∀ i, 0 ≤ traffic i) (hd : ∀ i, 0 ≤ deficit i)
    (hlocal : ∀ i, rad i ≤ R → read i ≤ C*R*traffic i)
    (hcap : ∀ i, read i ≤ Q)
    (hread : η*N ≤ ∑ i, read i) (htraffic : ∑ i, traffic i ≤ B*N)
    (hdef : ∑ i, deficit i ≤ ε*N) :
    ∃ i, R < rad i ∧ τ < read i ∧ (η-C*R*B-τ)*deficit i ≤ Q*ε := by
  classical
  let p : I → Prop := fun i => R < rad i ∧ τ < read i
  let S := (Finset.univ : Finset I).filter p
  let T := (Finset.univ : Finset I).filter (fun i => ¬p i)
  have hs : ∀ i ∈ T, read i ≤ C*R*traffic i+τ := by
    intro i hi
    have hn : ¬(R < rad i ∧ τ < read i) := (Finset.mem_filter.mp hi).2
    by_cases hr : R < rad i
    · have hh : read i ≤ τ := le_of_not_gt (fun h => hn ⟨hr,h⟩)
      linarith [mul_nonneg (mul_nonneg hC hR) (hb i)]
    · linarith [hlocal i (le_of_not_gt hr)]
  have hsub : (∑ i ∈ T, traffic i) ≤ B*N :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => hb i)).trans htraffic
  have hcard0 : T.card ≤ Fintype.card I := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have hcard : (T.card : ℝ) ≤ N := (by exact_mod_cast hcard0 : (T.card : ℝ) ≤ Fintype.card I).trans hcount
  have ht : (∑ i ∈ T, read i) ≤ C*R*(B*N)+N*τ := calc
    _ ≤ ∑ i ∈ T, (C*R*traffic i+τ) := Finset.sum_le_sum hs
    _ = C*R*(∑ i ∈ T, traffic i)+T.card*τ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsub (mul_nonneg hC hR)) (mul_le_mul_of_nonneg_right hcard hτ)
  have hsplit : (∑ i ∈ S, read i)+(∑ i ∈ T, read i)=∑ i, read i := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ p read
  have hlarge : (η-C*R*B-τ)*N ≤ ∑ i ∈ S, read i := by nlinarith [hread,ht,hsplit]
  obtain ⟨i,hi,hgood⟩ := GSTNativeTightPacketExit.packet_deficit_exit S read deficit (η-C*R*B-τ) N Q ε hg hN hQ hε hlarge (fun i _ => hcap i) hd hdef
  have hp : R < rad i ∧ τ < read i := (Finset.mem_filter.mp hi).2
  exact ⟨i,hp.1,hp.2,hgood⟩
end GSTNativeLocalBirthTraffic
