import GSTOwnerWorldtraceSubgroupFusion

/-!
# Cardinal odd-tensor majority bound

Distinct eigenvalue labels cannot both satisfy the same product
receipt with a common tail. The recursion counts all label words,
with multiplicity, without requiring independent distinct spectra.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerOddTensorMajority

variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G] [DecidableEq G]

def wordCount (eig : I → G) : ℕ → G → ℕ
  | 0, t => if t = 1 then 1 else 0
  | n+1, t => ∑ i : I, wordCount eig n ((eig i)⁻¹ * t)

theorem wordCount_pair_bound (eig : I → G) (n : ℕ) :
    ∀ (s t : G), s≠t → wordCount eig n s + wordCount eig n t ≤ Fintype.card I ^ n := by
  classical
  induction n with
  | zero =>
    intro s t h
    by_cases hs : s=1 <;> by_cases ht : t=1 <;> simp [wordCount,hs,ht] at *
  | succ n ih =>
    intro s t h
    simp only [wordCount, ← Finset.sum_add_distrib, pow_succ]
    calc
      (∑ i : I, (wordCount eig n ((eig i)⁻¹*s) + wordCount eig n ((eig i)⁻¹*t))) ≤
          ∑ _i : I, Fintype.card I ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        exact ih _ _ (fun he => h (mul_left_cancel he))
      _ = Fintype.card I ^ n * Fintype.card I := by simp [Nat.mul_comm]

/-- A two-address cancellation yields at most half of the marked words.
The only exception consists of words using neither of the chosen
letters, whose count is exactly (d-2)^n. -/
theorem wordCount_majority_bound (eig : I → G) (a b : I) (hab : eig a ≠ eig b)
    (n : ℕ) : ∀ t : G,
    2 * wordCount eig n t ≤ Fintype.card I ^ n + (Fintype.card I-2)^n := by
  classical
  have hane : a≠b := fun h => hab (congrArg eig h)
  have hcard : 2≤Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr
    (nontrivial_of_ne a b hane)
  induction n with
  | zero => intro t; by_cases ht : t=1 <;> simp [wordCount,ht]
  | succ n ih =>
    intro t
    let S := ((Finset.univ : Finset I).erase a).erase b
    have hb : b ∈ (Finset.univ : Finset I).erase a := by simp [hane.symm]
    have hc : S.card = Fintype.card I - 2 := by
      unfold S
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ]
      omega
    have hdiff : (eig a)⁻¹*t ≠ (eig b)⁻¹*t := by
      intro h
      exact hab (inv_injective (mul_right_cancel h))
    have hp := wordCount_pair_bound eig n _ _ hdiff
    have hdecomp :
        wordCount eig (n+1) t =
          wordCount eig n ((eig a)⁻¹*t) + wordCount eig n ((eig b)⁻¹*t) +
            ∑ i ∈ S, wordCount eig n ((eig i)⁻¹*t) := by
      rw [wordCount]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ hb]
      unfold S
      omega
    have hrest :
        2*(∑ i ∈ S, wordCount eig n ((eig i)⁻¹*t)) ≤
          (Fintype.card I-2)*(Fintype.card I^n+(Fintype.card I-2)^n) := by
      rw [Finset.mul_sum]
      calc
        (∑ i ∈ S, 2*wordCount eig n ((eig i)⁻¹*t)) ≤
            ∑ _i ∈ S, (Fintype.card I^n+(Fintype.card I-2)^n) :=
          Finset.sum_le_sum fun i _ => ih _
        _ = _ := by simp [hc]
    rw [hdecomp, pow_succ, pow_succ]
    have hfactor : Fintype.card I = (Fintype.card I-2)+2 := by omega
    calc
      2 * (wordCount eig n ((eig a)⁻¹*t) + wordCount eig n ((eig b)⁻¹*t) +
        ∑ i ∈ S, wordCount eig n ((eig i)⁻¹*t)) ≤
          2 * Fintype.card I^n +
            (Fintype.card I-2)*(Fintype.card I^n+(Fintype.card I-2)^n) := by omega
      _ = Fintype.card I^n*Fintype.card I +
          (Fintype.card I-2)^n*(Fintype.card I-2) := by
        have hh : Fintype.card I^n * Fintype.card I =
            Fintype.card I^n * ((Fintype.card I-2)+2) := congrArg (fun x => Fintype.card I^n*x) hfactor
        rw [hh]
        ring

section ExactWordCount

variable {J K : Type*} [Fintype J] [DecidableEq J] [CommGroup K] [DecidableEq K]

/-- The recursive cardinal wave is exactly the count of tensor basis
words carrying the specified eigenvalue. -/
theorem wordCount_eq_actual_words (eig : J → K) (n : ℕ) (t : K) :
    wordCount eig n t = ∑ w : Fin n → J, if (∏ j, eig (w j)) = t then 1 else 0 := by
  classical
  induction n generalizing t with
  | zero =>
    simp [wordCount, eq_comm]
  | succ n ih =>
    rw [wordCount]
    simp_rw [ih]
    calc
      _ = ∑ x : J × (Fin n → J),
        if (∏ j, eig (x.2 j)) = (eig x.1)⁻¹ * t then (1:ℕ) else 0 :=
          (Fintype.sum_prod_type (fun x : J × (Fin n → J) =>
            if (∏ j, eig (x.2 j)) = (eig x.1)⁻¹*t then (1:ℕ) else 0)).symm
      _ = _ := by
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => J))
        intro x
        rcases x with ⟨a,w⟩
        change (if (∏ j, eig (w j)) = (eig a)⁻¹ * t then (1:ℕ) else 0) =
          if (∏ j, eig (Fin.cons (α := fun _ : Fin (n+1) => J) a w j)) = t then 1 else 0
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        by_cases h : (∏ j, eig (w j)) = (eig a)⁻¹*t
        · have ht := eq_inv_mul_iff_mul_eq.mp h
          simp [h,ht]
        · have ht : eig a * (∏ j, eig (w j)) ≠ t :=
            fun he => h (eq_inv_mul_iff_mul_eq.mpr he)
          simp [h,ht]

theorem actual_word_card_majority (eig : J → K) (a b : J) (hab : eig a ≠ eig b)
    (n : ℕ) (t : K) :
    2 * Fintype.card {w : Fin n → J // (∏ j, eig (w j)) = t} ≤
      Fintype.card J ^ n + (Fintype.card J-2)^n := by
  rw [Fintype.card_subtype, Finset.card_filter, ← wordCount_eq_actual_words]
  exact wordCount_majority_bound eig a b hab n t

end ExactWordCount

section AmbientReduction
variable {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]

/-- A bound on the TOTAL algebraic rank gap of the ambient Hodge
space forces a large PURE tensor source subspace by intersection.
No algebraic Künneth projector, or targeted source, is assumed. -/
theorem pure_majority_from_ambient_defect
    (A U : Submodule ℚ H) (d k : ℕ)
    (hU : Module.finrank ℚ U = d^k)
    (hgap : 2 * (Module.finrank ℚ H - Module.finrank ℚ A) + (d-2)^k < d^k) :
    d^k+(d-2)^k < 2*Module.finrank ℚ ↥(A ⊓ U) := by
  have h := A.finrank_sup_add_finrank_inf_eq U
  have hsup : Module.finrank ℚ ↥(A ⊔ U) ≤ Module.finrank ℚ H :=
    Submodule.finrank_le _
  have hA : Module.finrank ℚ A ≤ Module.finrank ℚ H := Submodule.finrank_le _
  omega

end AmbientReduction

#print axioms wordCount_pair_bound
#print axioms wordCount_majority_bound
#print axioms wordCount_eq_actual_words
#print axioms actual_word_card_majority
#print axioms pure_majority_from_ambient_defect

end GSTOwnerOddTensorMajority
