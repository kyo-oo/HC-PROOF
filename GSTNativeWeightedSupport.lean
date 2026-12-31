import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-! Native weighted common-slice normal algebra.
Actual local ideals and normal-parameter valuations require separate genuine
geometry receipts. Research draft, uncompiled. -/
namespace GSTNativeWeightedSupport
variable {R : Type*} [CommRing R]

def localIdeal (t : R) (a : ℕ) : Ideal R := Ideal.span ({t^a} : Set R)

theorem power_dvd_of_le (t : R) {a b : ℕ} (h : a ≤ b) : t^a ∣ t^b := by
  exact ⟨t^(b-a), by rw [← pow_add, Nat.add_sub_of_le h]⟩

theorem localIdeal_anti (t : R) {a b : ℕ} (h : a ≤ b) :
    localIdeal t b ≤ localIdeal t a := by
  intro x hx
  simp only [localIdeal, Ideal.mem_span_singleton] at hx ⊢
  exact dvd_trans (power_dvd_of_le t h) hx

theorem local_sum (t : R) (a b : ℕ) :
    localIdeal t a ⊔ localIdeal t b = localIdeal t (min a b) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, sup_eq_left.mpr (localIdeal_anti t h)]
  · have h' : b ≤ a := by omega
    rw [min_eq_right h', sup_eq_right.mpr (localIdeal_anti t h')]

theorem local_intersection (t : R) (a b : ℕ) :
    localIdeal t a ⊓ localIdeal t b = localIdeal t (max a b) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, inf_eq_right.mpr (localIdeal_anti t h)]
  · have h' : b ≤ a := by omega
    rw [max_eq_left h', inf_eq_left.mpr (localIdeal_anti t h')]

def localProducts (t : R) (a b : ℕ) : Ideal R :=
  Ideal.span {z | ∃ x ∈ localIdeal t a, ∃ y ∈ localIdeal t b, z = x*y}

theorem local_product (t : R) (a b : ℕ) :
    localProducts t a b = localIdeal t (a+b) := by
  apply le_antisymm
  · change Ideal.span {z | ∃ x ∈ localIdeal t a, ∃ y ∈ localIdeal t b, z = x*y} ≤ localIdeal t (a+b)
    apply Ideal.span_le.mpr
    rintro z ⟨x,hx,y,hy,rfl⟩
    simp only [localIdeal, Ideal.mem_span_singleton] at hx hy
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    change (t^a*u)*(t^b*v) ∈ Ideal.span ({t^(a+b)} : Set R)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨u*v, ?_⟩
    rw [pow_add]
    ac_rfl
  · change Ideal.span ({t^(a+b)} : Set R) ≤ localProducts t a b
    apply Ideal.span_le.mpr
    intro z hz
    have h : z = t^(a+b) := Set.mem_singleton_iff.mp hz
    subst z
    unfold localProducts
    apply Ideal.subset_span
    exact ⟨t^a, by simp [localIdeal, Ideal.mem_span_singleton],
      t^b, by simp [localIdeal, Ideal.mem_span_singleton], pow_add t a b⟩

section Domain
variable [IsDomain R]

theorem power_colon_dvd (t x : R) (ht : t ≠ 0) (a b : ℕ) :
    t^a ∣ t^b*x ↔ t^(a-b) ∣ x := by
  by_cases hab : a ≤ b
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]
    constructor
    · intro _; exact one_dvd x
    · intro _
      obtain ⟨y,hy⟩ := power_dvd_of_le t hab
      exact ⟨y*x, by rw [hy, mul_assoc]⟩
  · have hba : b ≤ a := by omega
    have hp : t^a = t^b*t^(a-b) := by
      rw [← pow_add, Nat.add_sub_of_le hba]
    rw [hp]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero b ht)
      simpa only [mul_assoc] using hy
    · rintro ⟨y,rfl⟩
      exact ⟨y, by rw [mul_assoc]⟩

def localColon (t : R) (a b : ℕ) : Set R :=
  {x | ∀ y ∈ localIdeal t b, x*y ∈ localIdeal t a}

theorem local_colon (t : R) (ht : t ≠ 0) (a b : ℕ) :
    localColon t a b = (localIdeal t (a-b) : Set R) := by
  ext x
  change (∀ y, y ∈ localIdeal t b → x*y ∈ localIdeal t a) ↔
    x ∈ localIdeal t (a-b)
  simp only [localIdeal, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hd := h (t^b) (dvd_refl _)
    exact (power_colon_dvd t x ht a b).mp (by simpa only [mul_comm] using hd)
  · intro hx y hy
    obtain ⟨z,rfl⟩ := hy
    obtain ⟨w,hw⟩ := (power_colon_dvd t x ht a b).mpr hx
    refine ⟨w*z, ?_⟩
    calc
      x*(t^b*z) = (t^b*x)*z := by ac_rfl
      _ = (t^a*w)*z := by rw [hw]
      _ = t^a*(w*z) := by rw [mul_assoc]
end Domain

theorem symmetric_difference_exponent (a b : ℕ) :
    (a-b)+(b-a) = max a b - min a b := by omega


/-- The explicit section-degree budget for a finite weighted normal bank
is bounded by twice its weighted geometric degree plus one. -/
theorem weighted_degree_cap {ι : Type*} (s : Finset ι) (w δ : ι → ℕ)
    (hw : ∀ i ∈ s, 1 ≤ w i) :
    1 + ∑ i ∈ s, (w i + 1) * δ i ≤
      1 + 2 * (∑ i ∈ s, w i * δ i) := by
  apply Nat.add_le_add_left
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by have h := hw i hi; omega)

end GSTNativeWeightedSupport
