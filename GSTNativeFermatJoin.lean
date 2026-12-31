import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Field.Basic
open scoped BigOperators

/-!
# Native GST coordinate join
Independent coordinate equations extending GSTMaximalLinearHypersurfacePrimitive
(602–632 at 9f4db26). These are the polynomial and character-splitting leaves
of the same-original-X join construction, not an assertion of geometry,
cycle-class naturality, or universal GST source existence.
Research draft; local Lean compiler unavailable at publication.
-/

namespace GSTNativeFermatJoin

theorem sum_pow_scale {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    (d : ℕ) (z : K) (y : ι → K) :
    (∑ i, (z * y i) ^ d) = z ^ d * (∑ i, y i ^ d) := by
  calc
    _ = ∑ i, z ^ d * y i ^ d := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_pow z (y i) d
    _ = _ := by rw [Finset.mul_sum]

/-- The actual bihomogeneous join coordinates satisfy the target equation. -/
theorem join_equation {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    (d : ℕ) (x₁ x₂ t s phase : K) (y : ι → K)
    (hx : x₁ ^ d + x₂ ^ d = t ^ d)
    (hy : (∑ i, y i ^ d) = s ^ d)
    (hphase : phase ^ d = -1) :
    (s * x₁) ^ d + (s * x₂) ^ d + ∑ i, ((phase * t) * y i) ^ d = 0 := by
  rw [sum_pow_scale, mul_pow s x₁, mul_pow s x₂, mul_pow phase t, hy, hphase]
  linear_combination (s ^ d) * hx

/-- The canceled chart t=r, s=r*v is valid even at r=0. -/
theorem join_chart_t {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    (d : ℕ) (x₁ x₂ r v phase : K) (y : ι → K)
    (hx : x₁ ^ d + x₂ ^ d = r ^ d)
    (hy : (∑ i, y i ^ d) = (r * v) ^ d)
    (hphase : phase ^ d = -1) :
    (v * x₁) ^ d + (v * x₂) ^ d + ∑ i, (phase * y i) ^ d = 0 := by
  rw [sum_pow_scale, mul_pow v x₁, mul_pow v x₂, hy, hphase, mul_pow r v]
  linear_combination (v ^ d) * hx

/-- The canceled chart t=r*u, s=r is valid even at r=0. -/
theorem join_chart_s {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    (d : ℕ) (x₁ x₂ r u phase : K) (y : ι → K)
    (hx : x₁ ^ d + x₂ ^ d = (r * u) ^ d)
    (hy : (∑ i, y i ^ d) = r ^ d)
    (hphase : phase ^ d = -1) :
    x₁ ^ d + x₂ ^ d + ∑ i, ((phase * u) * y i) ^ d = 0 := by
  rw [sum_pow_scale, mul_pow phase u, hy, hphase, hx, mul_pow r u]
  ring

/-- Nonvanishing of the first canceled chart on its genuine coordinate patch. -/
theorem join_chart_t_nonzero {K : Type*} [Field K] {ι : Type*}
    (phase : K) (y : ι → K) (hphase : phase ≠ 0) (hy : ∃ i, y i ≠ 0) :
    ∃ i, phase * y i ≠ 0 := by
  obtain ⟨i, hi⟩ := hy
  exact ⟨i, mul_ne_zero hphase hi⟩

/-- Noncomplementary pair admits a nonzero glue residue; character sums add d. -/
theorem split_residue (d a b R : ℕ)
    (ha : 0 < a) (hb : 0 < b) (had : a < d) (hbd : b < d)
    (hneq : a + b ≠ d) :
    ∃ c : ℕ, 0 < c ∧ c < d ∧
      ((a + b < d ∧ c = a + b ∧ a + b + (d - c) = d) ∨
        (d < a + b ∧ c = a + b - d ∧ a + b + (d - c) = d + d)) ∧
      a + b + R + d = (a + b + (d - c)) + (R + c) := by
  by_cases h : a + b < d
  · refine ⟨a + b, by omega, h, Or.inl ⟨h, rfl, by omega⟩, by omega⟩
  · refine ⟨a + b - d, by omega, by omega,
      Or.inr ⟨by omega, rfl, by omega⟩, by omega⟩

/-- If all pairs are complementary, every residue is the midpoint (degree 6). -/
theorem all_complementary_pairs_midpoint {ι : Type*} (a : ι → ℕ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ u v : ι, u ≠ v → a u + a v = 6) :
    ∀ u, a u = 3 := by
  have h₁ := h i j hij
  have h₂ := h i k hik
  have h₃ := h j k hjk
  have hi : a i = 3 := by omega
  intro u
  by_cases hu : u = i
  · rw [hu]; exact hi
  · have h₄ := h u i hu
    omega


theorem join_chart_overlap {K : Type*} [CommRing K] {ι : Type*}
    (u v x₁ x₂ phase : K) (y : ι → K) (huv : u*v=1) :
    u*(v*x₁)=x₁ ∧ u*(v*x₂)=x₂ ∧
    (∀ i, u*(phase*y i)=(phase*u)*y i) := by
  refine ⟨?_,?_,?_⟩
  · rw [← mul_assoc, huv, one_mul]
  · rw [← mul_assoc, huv, one_mul]
  · intro i
    ring

theorem all_complementary_pairs_double {ι : Type*} (d : ℕ) (a : ι → ℕ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ u v : ι, u ≠ v → a u + a v = d) : ∀ u, 2*a u=d := by
  have h₁ := h i j hij
  have h₂ := h i k hik
  have h₃ := h j k hjk
  have hi : 2*a i=d := by omega
  intro u
  by_cases hu : u=i
  · rw [hu]; exact hi
  · have h₄ := h u i hu
    omega

theorem odd_degree_has_split {ι : Type*} (d : ℕ) (a : ι → ℕ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hd : d%2=1) : ∃ u v : ι, u ≠ v ∧ a u+a v≠d := by
  classical
  by_contra hn
  have h : ∀ u v : ι, u ≠ v → a u+a v=d := by
    intro u v huv
    by_contra hne
    exact hn ⟨u,v,huv,hne⟩
  have hi := all_complementary_pairs_double d a i j k hij hik hjk h i
  omega

end GSTNativeFermatJoin
