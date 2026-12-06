import Mathlib

/-!
# GST H02 × H08: positive Gram trace for actual source frames

This formalizes the rational linear-algebra part of the relative Gram
construction in research/proof-assembly/gst-relative-gram-source-specialization.md.
The geometric relative Hilbert scheme, multisection, and cycle-class
compatibility are not constructed here. Source classes must be the given
actual images independently of this computation.
-/

open scoped BigOperators

namespace GSTRelativeGramTrace

theorem sum_squares_positive {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (h : ∃ i, a i ≠ 0) :
    0 < ∑ i, (a i)^2 := by
  classical
  obtain ⟨i, hi⟩ := h
  have hp : 0 < (a i)^2 := sq_pos_of_ne_zero hi
  have hle : (a i)^2 ≤ ∑ j, (a j)^2 :=
    Finset.single_le_sum (f := fun j => (a j)^2)
      (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hp hle

theorem weighted_source_readout {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (z : ι → V) :
    f (∑ i, f (z i) • z i) = ∑ i, (f (z i))^2 := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, pow_two]

theorem weighted_source_positive {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (z : ι → V) (h : ∃ i, f (z i) ≠ 0) :
    0 < f (∑ i, f (z i) • z i) := by
  rw [weighted_source_readout]
  exact sum_squares_positive (fun i => f (z i)) h

/-- Gram contraction kills a functional exactly when all native
source periods vanish. Signed source periods cannot cancel here. -/
theorem gram_kernel_iff {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (z : ι → V) :
    (∑ i, f (z i) • z i) = 0 ↔ ∀ i, f (z i) = 0 := by
  classical
  constructor
  · intro h i
    by_contra hn
    have hp := weighted_source_positive f z ⟨i, hn⟩
    rw [h, map_zero] at hp
    exact (lt_irrefl (0 : ℚ)) hp
  · intro h
    simp [h]

/-- Weighted trace is the image of an actual rational native source
combination, not merely a cohomological vector manufactured after
taking periods. -/
theorem native_weighted_source {ι N V : Type*} [Fintype ι]
    [AddCommGroup N] [Module ℚ N] [AddCommGroup V] [Module ℚ V]
    (cl : N →ₗ[ℚ] V) (f : V →ₗ[ℚ] ℚ) (Z : ι → N)
    (h : ∃ i, f (cl (Z i)) ≠ 0) :
    ∃ Z' : N, 0 < f (cl Z') := by
  classical
  refine ⟨∑ i, f (cl (Z i)) • Z i, ?_⟩
  have heq : cl (∑ i, f (cl (Z i)) • Z i) =
      ∑ i, f (cl (Z i)) • cl (Z i) := by
    simp only [map_sum, map_smul]
  rw [heq]
  exact weighted_source_positive f (fun i => cl (Z i)) h

#print axioms sum_squares_positive
#print axioms weighted_source_readout
#print axioms weighted_source_positive
#print axioms gram_kernel_iff
#print axioms native_weighted_source

end GSTRelativeGramTrace
