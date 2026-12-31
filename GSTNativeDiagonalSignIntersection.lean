import GSTNativeFiniteRootNavigation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
open Finset Polynomial
open scoped BigOperators
noncomputable section
namespace GSTNativeDiagonalSignIntersection
variable {F : Type*} [Field F] [CharZero F] {I : Type*} [DecidableEq I]
variable (s : Finset I) (a : I → F) (c : I → F)

theorem square_root_bank [IsAlgClosed F] (w : I → F) :
    ∃ b : I → F, ∀ i, b i ^ 2 = w i := by
  classical
  choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (w i) (n:=2) (by decide)
  exact ⟨b,hb⟩

/-- Parameter coincidence on the majority of a genuine signed bank
forces equality of the original evaluation polynomials. -/
theorem equal_on_majority (h : Set.InjOn a s)
    (t : Finset I) (ht : t ⊆ s) (g f : F[X]) (p : ℕ)
    (hg : g.natDegree ≤ p) (hf : f.natDegree ≤ p) (hm : p < t.card)
    (he : ∀ i ∈ t, g.eval (a i) = f.eval (a i)) : g = f := by
  have hdg : g.degree < (t.card : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (hg.trans_lt hm))
  have hdf : f.degree < (t.card : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (hf.trans_lt hm))
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq t (h.mono ht) hdg hdf he

/-- Exact affine intersection for two actual signed polynomial planes:
on agreeing positions alone, a majority forces f=g, and each differing
position is an actual root of the common polynomial. -/
theorem sign_plane_intersection (h : Set.InjOn a s)
    (hc : ∀ i ∈ s, c i ≠ 0) (ε η : I → F)
    (hε : ∀ i ∈ s, ε i ^ 2 = 1) (hη : ∀ i ∈ s, η i ^ 2 = 1)
    (t : Finset I) (ht : t ⊆ s) (hsame : ∀ i ∈ t, ε i = η i)
    (hopp : ∀ i ∈ s, i ∉ t → ε i = -η i)
    (f g : F[X]) (p : ℕ) (hf : f.natDegree ≤ p) (hg : g.natDegree ≤ p)
    (hm : p < t.card) :
    (∀ i ∈ s, ε i * c i * f.eval (a i) = η i * c i * g.eval (a i)) ↔
      f = g ∧ (∀ i ∈ s, i ∉ t → f.eval (a i) = 0) := by
  have hne : ∀ i ∈ s, η i ≠ 0 := by
    intro i hi hn
    have hzero := hη i hi
    rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)] at hzero
    exact one_ne_zero hzero.symm
  constructor
  · intro he
    have hfg : f = g := by
      apply equal_on_majority s a h t ht f g p hf hg hm
      intro i hi
      have H := he i (ht hi)
      rw [hsame i hi] at H
      exact mul_left_cancel₀ (mul_ne_zero (hne i (ht hi)) (hc i (ht hi))) H
    refine ⟨hfg,?_⟩
    intro i hi hit
    have H := he i hi
    rw [hopp i hi hit, hfg, neg_mul, neg_mul] at H
    have hz : η i * c i * g.eval (a i) = 0 := by linear_combination -1/2 * H
    rw [hfg]
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (hne i hi) (hc i hi))
  · rintro ⟨rfl,hroot⟩ i hi
    by_cases hit:i∈t
    · rw [hsame i hit]
    · simp [hroot i hi hit]

end GSTNativeDiagonalSignIntersection
#print axioms GSTNativeDiagonalSignIntersection.square_root_bank
#print axioms GSTNativeDiagonalSignIntersection.sign_plane_intersection
