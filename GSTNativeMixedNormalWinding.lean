import GSTNativeAntiGraphDfold
import Mathlib.Tactic
noncomputable section
open scoped ComplexConjugate Matrix
namespace GSTNativeMixedNormalWinding
def mixed (a b : ℕ) (z : ℂ) : ℂ := z^a * (conj z)^b
theorem mul_conj_norm (z : ℂ) : z * conj z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
theorem norm_identity (a b : ℕ) (z : ℂ) :
    Complex.normSq (mixed a b z) = (Complex.normSq z)^(a+b) := by
  simp only [mixed, map_mul, map_pow, Complex.normSq_conj, pow_add]
theorem positive_factor (m b : ℕ) (z : ℂ) :
    mixed (m+b) b z = z^m * ((Complex.normSq z : ℝ) : ℂ)^b := by
  unfold mixed
  rw [pow_add, mul_assoc, ← mul_pow, mul_conj_norm]
theorem negative_factor (a m : ℕ) (z : ℂ) :
    mixed a (m+a) z = (conj z)^m * ((Complex.normSq z : ℝ) : ℂ)^a := by
  calc
    mixed a (m+a) z = (conj z)^m * (z*conj z)^a := by
      simp only [mixed,pow_add,mul_pow]; ring
    _ = _ := by rw [mul_conj_norm]
theorem zero_degree_ray (a : ℕ) (z A : ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ A * mixed a a z = A * (r : ℂ) := by
  refine ⟨(Complex.normSq z)^a, pow_nonneg (Complex.normSq_nonneg _) _, ?_⟩
  simp only [mixed, ← mul_pow, mul_conj_norm, Complex.ofReal_pow]
def mixedMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a.re+b.re, -a.im+b.im; a.im+b.im, a.re-b.re]
theorem mixedMatrix_det (a b : ℂ) :
    (mixedMatrix a b).det = Complex.normSq a - Complex.normSq b := by
  unfold mixedMatrix
  rw [Matrix.det_fin_two_of, Complex.normSq_apply, Complex.normSq_apply]
  ring
theorem normal_det (a b : ℕ) (r : ℝ) (A B : ℂ)
    (hA : Complex.normSq A = (a:ℝ)^2*r)
    (hB : Complex.normSq B = (b:ℝ)^2*r) :
    (mixedMatrix A B).det = ((a:ℝ)^2-(b:ℝ)^2)*r := by
  rw [mixedMatrix_det,hA,hB]; ring
theorem positive_orientation (a b : ℕ) (r : ℝ) (A B : ℂ)
    (hab : b<a) (hr : 0<r)
    (hA : Complex.normSq A = (a:ℝ)^2*r)
    (hB : Complex.normSq B = (b:ℝ)^2*r) : 0 < (mixedMatrix A B).det := by
  rw [normal_det a b r A B hA hB]
  have h : (b:ℝ)<(a:ℝ) := by exact_mod_cast hab
  have hn : 0 ≤ (b:ℝ) := by positivity
  exact mul_pos (by nlinarith) hr
theorem negative_orientation (a b : ℕ) (r : ℝ) (A B : ℂ)
    (hab : a<b) (hr : 0<r)
    (hA : Complex.normSq A = (a:ℝ)^2*r)
    (hB : Complex.normSq B = (b:ℝ)^2*r) : (mixedMatrix A B).det < 0 := by
  rw [normal_det a b r A B hA hB]
  have h : (a:ℝ)<(b:ℝ) := by exact_mod_cast hab
  have hn : 0 ≤ (a:ℝ) := by positivity
  exact mul_neg_of_neg_of_pos (by nlinarith) hr
open Polynomial
def positiveBank (m b : ℕ) (c : ℂ) (ρ : ℝ) : Finset ℂ :=
  (Polynomial.nthRoots m (c/(ρ:ℂ)^b)).toFinset
theorem positiveBank_card (m b : ℕ) (c : ℂ) (ρ : ℝ) (hm:0<m) (hc:c≠0) (hρ:0<ρ) :
    (positiveBank m b c ρ).card=m := by
  have hn : (ρ:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hρ)
  have ha : c/(ρ:ℂ)^b ≠ 0 := div_ne_zero hc (pow_ne_zero _ hn)
  have hs : Separable ((X : ℂ[X])^m - C (c/(ρ:ℂ)^b)) :=
    separable_X_pow_sub_C _ (by exact_mod_cast hm.ne') ha
  unfold positiveBank Polynomial.nthRoots
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
theorem positiveBank_mem_of_radius (m b : ℕ) (c z : ℂ) (ρ : ℝ) (hm:0<m) (hρ:0<ρ) (hz:Complex.normSq z=ρ) :
    z∈positiveBank m b c ρ ↔ mixed (m+b) b z=c := by
  have hn : (ρ:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hρ)
  simp only [positiveBank,Multiset.mem_toFinset,Polynomial.mem_nthRoots hm]
  rw [positive_factor,hz]
  exact eq_div_iff (pow_ne_zero _ hn)
end GSTNativeMixedNormalWinding
