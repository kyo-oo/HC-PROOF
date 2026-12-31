import GSTNativeBoxNilpotence
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Literal Chinese-remainder interpolation by finite products of ideal
separators. The native box depth inequality makes arbitrary specified
powers comaximal. -/
namespace GSTNativePoweredCRT
open scoped BigOperators
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem powers_comaximal (A B : Ideal R) (h : A ⊔ B = ⊤) (d e : ℕ) :
    A^d ⊔ B^e = ⊤ := by
  cases d with
  | zero => simp
  | succ d =>
    cases e with
    | zero => simp
    | succ e =>
      have hh := GSTNativeBoxNilpotence.sup_pow_succ_sum_le A B d e
      rw [h, Ideal.top_pow] at hh
      exact le_antisymm le_top hh

theorem quotient_separators (J : I → Ideal R)
    (h : ∀ i j, i ≠ j → J i ⊔ J j = ⊤) :
    ∃ E : I → R, ∀ i k,
      Ideal.Quotient.mk (J k) (E i) = if i=k then 1 else 0 := by
  classical
  have hex : ∀ i j, ∃ u : R, (i ≠ j → u ∈ J j) ∧ u-1 ∈ J i := by
    intro i j
    by_cases he : i=j
    · exact ⟨1,fun hn => (hn he).elim,by simp⟩
    · have h1 : (1:R) ∈ J i ⊔ J j := by rw [h i j he]; simp
      obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp h1
      refine ⟨b,fun _ => hb,?_⟩
      have hsub : b-1 = -a := by rw [← hab]; ring
      rw [hsub]
      exact (J i).neg_mem ha
  choose u hu using hex
  let E : I → R := fun i => ∏ j ∈ Finset.univ.erase i, u i j
  refine ⟨E,?_⟩
  intro i k
  change Ideal.Quotient.mk (J k) (∏ j ∈ Finset.univ.erase i, u i j) =
    if i=k then 1 else 0
  rw [map_prod]
  by_cases hk : i=k
  · subst k
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro j hj
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (hu i j).2
    rw [map_sub,map_one] at hz
    exact sub_eq_zero.mp hz
  · rw [if_neg hk]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk,Finset.mem_univ k⟩)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hu i k).1 hk)

theorem powered_crt (J : I → Ideal R)
    (h : ∀ i j, i ≠ j → J i ⊔ J j = ⊤)
    (d : I → ℕ) (f : I → R) :
    ∃ F : R, ∀ i, F-f i ∈ (J i)^(d i) := by
  classical
  obtain ⟨E,hE⟩ := quotient_separators (fun i => (J i)^(d i))
    (fun i j hne => powers_comaximal (J i) (J j) (h i j hne) (d i) (d j))
  refine ⟨∑ j, E j*f j,?_⟩
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_sum]
  simp only [map_mul,hE]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [hne]
  · simp

end GSTNativePoweredCRT
