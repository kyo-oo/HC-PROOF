import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
noncomputable section
namespace GSTNativeAntiGraphDfold
open Polynomial
open scoped BigOperators ComplexConjugate Matrix
def poleEquation (m : ℕ) (t u v : ℂ) : Prop :=
  v * (conj u)^m = t
theorem central_axes (m : ℕ) (hm : 0 < m) (u v : ℂ) :
    poleEquation m 0 u v ↔ v = 0 ∨ u = 0 := by
  unfold poleEquation
  rw [mul_eq_zero]
  constructor
  · rintro (hv | hu)
    · exact Or.inl hv
    · right
      have h : conj u = 0 := (pow_eq_zero_iff hm.ne').mp hu
      exact (map_eq_zero _).mp h
  · rintro (hv | hu)
    · exact Or.inl hv
    · right
      rw [hu, map_zero, zero_pow hm.ne']
theorem live_axes_nonzero (m : ℕ) (hm : 0 < m) (t u v : ℂ) (ht : t ≠ 0)
    (h : poleEquation m t u v) : u ≠ 0 ∧ v ≠ 0 := by
  unfold poleEquation at h
  constructor
  · intro hu
    apply ht
    simpa [poleEquation, hu, zero_pow hm.ne'] using h.symm
  · intro hv
    apply ht
    simpa [poleEquation, hv] using h.symm
def poleRootBank (m : ℕ) (t v : ℂ) : Finset ℂ :=
  (Polynomial.nthRoots m (conj (t / v))).toFinset
theorem mem_poleRootBank (m : ℕ) (hm : 0 < m) (t u v : ℂ) (hv : v ≠ 0) :
    u ∈ poleRootBank m t v ↔ poleEquation m t u v := by
  unfold poleRootBank poleEquation
  rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hm]
  constructor
  · intro h
    have h' : (conj u)^m = t/v := by
      have he := congrArg (conj : ℂ → ℂ) h
      simpa only [map_pow, starRingEnd_apply, star_star] using he
    rw [h', mul_comm, div_mul_cancel₀ _ hv]
  · intro h
    have h' : (conj u)^m = t/v := (eq_div_iff hv).mpr (by rw [mul_comm]; exact h)
    have he := congrArg (conj : ℂ → ℂ) h'
    simpa only [map_pow, starRingEnd_apply, star_star] using he
theorem poleRootBank_card (m : ℕ) (hm : 0 < m) (t v : ℂ) (ht : t ≠ 0)
    (hv : v ≠ 0) : (poleRootBank m t v).card = m := by
  have ha : conj (t/v) ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero ht hv)
  have hs : Separable ((X : ℂ[X])^m - C (conj (t/v))) :=
    separable_X_pow_sub_C _ (by exact_mod_cast hm.ne') ha
  unfold poleRootBank Polynomial.nthRoots
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
theorem pole_radius_identity (m : ℕ) (t u v : ℂ)
    (h : poleEquation m t u v) :
    Complex.normSq v * (Complex.normSq u)^m = Complex.normSq t := by
  unfold poleEquation at h
  have h' := congrArg Complex.normSq h
  simpa only [poleEquation, map_mul, map_pow, Complex.normSq_conj] using h'
theorem pole_radius_small (m : ℕ) (t u v : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (_hv : v ≠ 0) (h : poleEquation m t u v)
    (hsmall : Complex.normSq t < Complex.normSq v * δ^m) :
    Complex.normSq u < δ := by
  by_contra hn
  have hle : δ ≤ Complex.normSq u := le_of_not_gt hn
  have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hle m)
    (Complex.normSq_nonneg v)
  rw [pole_radius_identity m t u v h] at hk
  exact (not_le_of_gt hsmall) hk
def antiMatrix (a : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a.re, a.im; a.im, -a.re]
theorem antiMatrix_det (a : ℂ) :
    (antiMatrix a).det = -Complex.normSq a := by
  unfold antiMatrix
  rw [Matrix.det_fin_two_of, Complex.normSq_apply]
  ring
theorem antiMatrix_coordinates (a z : ℂ) :
    (a * conj z).re = a.re*z.re + a.im*z.im ∧
    (a * conj z).im = a.im*z.re - a.re*z.im := by
  simp [Complex.mul_re, Complex.mul_im]
  <;> ring
theorem antiMatrix_det_neg (a : ℂ) (ha : a ≠ 0) : (antiMatrix a).det < 0 := by
  rw [antiMatrix_det]
  exact neg_neg_of_pos (Complex.normSq_pos.mpr ha)
theorem vertical_weight (m : ℕ) (hm : 0 < m) (t v : ℂ)
    (ht : t ≠ 0) (hv : v ≠ 0) :
    ∑ _u ∈ poleRootBank m t v, (-1 : ℚ) = -(m : ℚ) := by
  rw [Finset.sum_const, poleRootBank_card m hm t v ht hv]
  simp
theorem folded_vertical_weight
    {ι : Type*} [Fintype ι] (m : ι → ℕ) (t v : ι → ℂ)
    (hm : ∀ i, 0 < m i) (ht : ∀ i, t i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    ∏ i, (∑ _u ∈ poleRootBank (m i) (t i) (v i), (-1 : ℚ)) =
      ∏ i, -(m i : ℚ) := by
  apply Finset.prod_congr rfl
  intro i _
  exact vertical_weight (m i) (hm i) (t i) (v i) (ht i) (hv i)
theorem folded_horizontal_vertical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (H V : ι → ℚ) :
    ∏ i, (H i - (m i : ℚ)*V i) =
      ∑ s : Finset ι, (∏ i ∈ s, H i) * ∏ i ∈ sᶜ, (-(m i : ℚ)*V i) := by
  classical
  simpa [sub_eq_add_neg, neg_mul] using
    (Fintype.prod_add H (fun i => -(m i : ℚ)*V i))
#print axioms central_axes
#print axioms live_axes_nonzero
#print axioms mem_poleRootBank
#print axioms poleRootBank_card
#print axioms pole_radius_identity
#print axioms pole_radius_small
#print axioms antiMatrix_det
#print axioms antiMatrix_coordinates
#print axioms antiMatrix_det_neg
#print axioms vertical_weight
#print axioms folded_vertical_weight
#print axioms folded_horizontal_vertical
end GSTNativeAntiGraphDfold
