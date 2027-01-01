import Mathlib.Tactic
import Mathlib.LinearAlgebra.Span.Basic

/-! Weighted actual tangent-Chern source bank: convolution inverse coefficients
generate exactly the same graded word span. The geometric kernel incidence
and positivity of the source degrees are independent geometric receipts. -/
namespace GSTNativeTangentChernWordBank

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def words (a : ℕ → R) (n : ℕ) : Set R :=
  {x | ∃ l : List ℕ, l.sum = n ∧ (∀ i ∈ l, 0 < i) ∧ x = (l.map a).prod}

noncomputable def bank (a : ℕ → R) (n : ℕ) : Submodule ℚ R :=
  Submodule.span ℚ (words a n)

theorem word_mem (a : ℕ → R) (l : List ℕ) (h : ∀ i ∈ l, 0 < i) :
    (l.map a).prod ∈ bank a l.sum := by
  apply Submodule.subset_span
  exact ⟨l,rfl,h,rfl⟩

theorem coeff_mem (a : ℕ → R) (n : ℕ) (hn : 0 < n) : a n ∈ bank a n := by
  apply Submodule.subset_span
  exact ⟨[n],by simp,by simpa,by simp⟩

theorem bank_mul_mem (a : ℕ → R) (m n : ℕ) {x y : R}
    (hx : x ∈ bank a m) (hy : y ∈ bank a n) :
    x*y ∈ bank a (m+n) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hx with ⟨l,hl,hlp,rfl⟩
      rcases hy with ⟨k,hk,hkp,rfl⟩
      apply Submodule.subset_span
      refine ⟨l++k,by simp [hl,hk],?_,by simp⟩
      intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact hlp i h
      · exact hkp i h
    | zero => simp
    | add y z hy hz ihy ihz =>
      rw [mul_add]; exact (bank a (m+n)).add_mem ihy ihz
    | smul q y hy ih =>
      rw [mul_smul_comm]; exact (bank a (m+n)).smul_mem q ih
  | zero => simp
  | add x z hx hz ihx ihz =>
    rw [add_mul]; exact (bank a (m+n)).add_mem ihx ihz
  | smul q x hx ih =>
    rw [smul_mul_assoc]; exact (bank a (m+n)).smul_mem q ih

theorem coeff_inverse_mem (c s : ℕ → R)
    (hrec : ∀ n, c (n+1) = -s (n+1) -
      ∑ i ∈ Finset.range n, c (i+1) * s (n-i)) (n : ℕ) (hn : 0 < n) :
    c n ∈ bank s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hrec k]
    apply (bank s (k+1)).sub_mem
    exact (bank s (k+1)).neg_mem (coeff_mem s _ (by omega))
    apply Submodule.sum_mem
    intro i hi
    have hlt := Finset.mem_range.mp hi
    have h := bank_mul_mem s (i+1) (k-i)
      (ih (i+1) (by omega) (by omega)) (coeff_mem s (k-i) (by omega))
    have he : i+1+(k-i) = k+1 := by omega
    rw [he] at h
    exact h

theorem word_bank_le (c s : ℕ → R)
    (hc : ∀ n, 0 < n → c n ∈ bank s n) (n : ℕ) :
    bank c n ≤ bank s n := by
  apply Submodule.span_le.mpr
  rintro x ⟨l,hl,hp,rfl⟩
  subst n
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.sum_nil]
    exact word_mem s [] (by simp)
  | cons i l ih =>
    rw [List.sum_cons,List.map_cons,List.prod_cons]
    exact bank_mul_mem s i l.sum (hc i (hp i (by simp)))
      (ih (fun j hj => hp j (by simp [hj])))

/-- Positive weighted-degree Chern and inverse-Chern words span precisely the
same sector, independently of whether the coefficient read has a kernel. -/
theorem inverse_word_bank_eq (c s : ℕ → R)
    (hc : ∀ n, c (n+1) = -s (n+1) -
      ∑ i ∈ Finset.range n, c (i+1) * s (n-i))
    (hs : ∀ n, s (n+1) = -c (n+1) -
      ∑ i ∈ Finset.range n, s (i+1) * c (n-i)) (n : ℕ) :
    bank c n = bank s n := by
  exact le_antisymm
    (word_bank_le c s (fun k hk => coeff_inverse_mem c s hc k hk) n)
    (word_bank_le s c (fun k hk => coeff_inverse_mem s c hs k hk) n)
end GSTNativeTangentChernWordBank

#print axioms GSTNativeTangentChernWordBank.coeff_mem
#print axioms GSTNativeTangentChernWordBank.bank_mul_mem
#print axioms GSTNativeTangentChernWordBank.coeff_inverse_mem
#print axioms GSTNativeTangentChernWordBank.word_bank_le
#print axioms GSTNativeTangentChernWordBank.inverse_word_bank_eq
