import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational

namespace GSTNativeIrrationalLeafDegree

/-- A nonzero Gaussian lattice point has norm at least one. -/
theorem lattice_norm_gap (a : GaussianInt) (ha : a ≠ 0) : 1 ≤ ‖(a : ℂ)‖ := by
  have hp : (0:ℤ) < a.norm := GaussianInt.norm_pos.mpr ha
  have hi : (1:ℤ) ≤ a.norm := by omega
  have hr : (1:ℝ) ≤ (a.norm : ℝ) := by exact_mod_cast hi
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at hr
  nlinarith [norm_nonneg (a:ℂ)]

/-- The real component of a Gaussian quotient is genuinely rational;
    this follows from its conjugate numerator and lattice denominator. -/
theorem quotient_real_rational (a b : GaussianInt) :
    ∃ t : ℚ, ((a:ℂ)/(b:ℂ)).re = (t:ℝ) := by
  refine ⟨((a.re:ℚ)*b.re + (a.im:ℚ)*b.im)/(b.norm:ℚ), ?_⟩
  rw [Complex.div_re, ← GaussianInt.intCast_real_norm]
  simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  push_cast
  rw [add_div]

theorem gaussian_sqrt_two_gap (a b : GaussianInt) (hb : b ≠ 0) :
    1 ≤ ‖(a:ℂ)^2 - 2*(b:ℂ)^2‖ := by
  have hb' : (b:ℂ) ≠ 0 := by simpa
  have hs : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hneq : (a:ℂ)^2 - 2*(b:ℂ)^2 ≠ 0 := by
    intro hz
    have hh : ((a:ℂ)/(b:ℂ))^2 = 2 := by
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 2 hb')).mpr
      exact sub_eq_zero.mp hz
    obtain ⟨t,ht⟩ := quotient_real_rational a b
    have hf : ((a:ℂ)/(b:ℂ) - (Real.sqrt 2:ℝ)) *
        ((a:ℂ)/(b:ℂ) + (Real.sqrt 2:ℝ)) = 0 := by
      calc
        _ = ((a:ℂ)/(b:ℂ))^2 - ((Real.sqrt 2:ℝ):ℂ)^2 := by ring
        _ = 0 := by rw [hh,hs,sub_self]
    rcases mul_eq_zero.mp hf with h | h
    · have hq := congrArg Complex.re (sub_eq_zero.mp h)
      simp only [ht, Complex.ofReal_re] at hq
      exact irrational_sqrt_two ⟨t, hq⟩
    · have hq := congrArg Complex.re (eq_neg_of_add_eq_zero_left h)
      simp only [Complex.neg_re, Complex.ofReal_re, ht] at hq
      exact irrational_sqrt_two ⟨-t, by push_cast; linarith⟩
  let c : GaussianInt := a^2 - 2*b^2
  have hc : (c:ℂ) = (a:ℂ)^2 - 2*(b:ℂ)^2 := by
    change GaussianInt.toComplex (a^2-(1+1)*b^2) = _
    simp only [map_sub,map_pow,map_mul,map_add,map_one]
    ring
  have hc' : c ≠ 0 := by
    intro h
    apply hneq
    rw [← hc, h, GaussianInt.toComplex_zero]
  simpa only [hc] using lattice_norm_gap c hc'

/-- The genuine flat-leaf degree must diverge when Gaussian phase
    directions converge to an irrational real slope. -/
theorem degree_lower_bound (a b : GaussianInt) (hb : b ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hclose : ‖(a:ℂ)/(b:ℂ) - (Real.sqrt 2:ℝ)‖ ≤ ε) :
    1 / ((2*Real.sqrt 2+1)*ε) ≤ ‖(a:ℂ)‖^2 + ‖(b:ℂ)‖^2 := by
  have hb' : (b:ℂ) ≠ 0 := by simpa
  have hsq : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let q : ℂ := (a:ℂ)/(b:ℂ)
  let s : ℂ := (Real.sqrt 2:ℝ)
  have hs : ‖s‖ = Real.sqrt 2 := Complex.norm_of_nonneg (Real.sqrt_nonneg 2)
  have ht : ‖q+s‖ ≤ 2*Real.sqrt 2+1 := by
    have hrewrite : q+s = (q-s)+(s+s) := by ring
    rw [hrewrite]
    calc
      _ ≤ ‖q-s‖ + ‖s+s‖ := norm_add_le _ _
      _ ≤ ε + (‖s‖+‖s‖) := add_le_add hclose (norm_add_le _ _)
      _ ≤ _ := by rw [hs]; linarith
  have hf : (a:ℂ)^2 - 2*(b:ℂ)^2 = (b:ℂ)^2 * ((q-s)*(q+s)) := by
    dsimp [q,s]
    rw [← hsq]
    field_simp
    <;> ring
  have hg := gaussian_sqrt_two_gap a b hb
  rw [hf, norm_mul, norm_pow, norm_mul] at hg
  have hmul : ‖q-s‖ * ‖q+s‖ ≤ ε*(2*Real.sqrt 2+1) :=
    mul_le_mul hclose ht (norm_nonneg _) hε.le
  have hbound := hg.trans (mul_le_mul_of_nonneg_left hmul (sq_nonneg _))
  have hpos : 0 < (2*Real.sqrt 2+1)*ε := by positivity
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ ‖(b:ℂ)‖^2 * (ε*(2*Real.sqrt 2+1)) := hbound
    _ = ‖(b:ℂ)‖^2 * ((2*Real.sqrt 2+1)*ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖(a:ℂ)‖]) hpos.le

/-- Normalized signed primitive read of both opposite slope leaves
    (the geometric degree and read receipts are independent). -/
theorem paired_normalized_read (a b : GaussianInt) (hb : b ≠ 0) :
    (2*(‖(a:ℂ)‖^2-‖(b:ℂ)‖^2))/‖(b:ℂ)‖^2 =
      2*(‖(a:ℂ)/(b:ℂ)‖^2-1) := by
  have hb' : (b:ℂ) ≠ 0 := by simpa
  have hn : ‖(b:ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hb'
  rw [norm_div]
  field_simp

/-- The actual normalized read approaches the nonzero irrational-leaf
    detector while the unnormalized genuine degree diverges. -/
theorem paired_read_error (a b : GaussianInt) (hb : b ≠ 0)
    (ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hclose : ‖(a:ℂ)/(b:ℂ) - (Real.sqrt 2:ℝ)‖ ≤ ε) :
    |(2*(‖(a:ℂ)‖^2-‖(b:ℂ)‖^2))/‖(b:ℂ)‖^2 - 2|
      ≤ 2*ε*(2*Real.sqrt 2+1) := by
  rw [paired_normalized_read a b hb]
  let q : ℂ := (a:ℂ)/(b:ℂ)
  let s : ℝ := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 ≤ s := Real.sqrt_nonneg _
  have hnorm : ‖(s:ℂ)‖ = s := Complex.norm_of_nonneg hspos
  have hdiff : |‖q‖-s| ≤ ε := by
    have h := abs_norm_sub_norm_le q (s:ℂ)
    rw [hnorm] at h
    exact h.trans hclose
  have hsumpos : 0 ≤ ‖q‖+s := add_nonneg (norm_nonneg _) hspos
  have hsum : ‖q‖+s ≤ 2*s+1 := by have h := (abs_le.mp hdiff).2; linarith
  change |2*(‖q‖^2-1)-2| ≤ 2*ε*(2*s+1)
  have hf : 2*(‖q‖^2-1)-2 = 2*((‖q‖-s)*(‖q‖+s)) := by nlinarith [hs]
  rw [hf, abs_mul, abs_mul, abs_of_nonneg hsumpos]
  norm_num
  have h := mul_le_mul hdiff hsum hsumpos hε
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)
  simpa only [mul_assoc] using hh

end GSTNativeIrrationalLeafDegree
#print axioms GSTNativeIrrationalLeafDegree.lattice_norm_gap
#print axioms GSTNativeIrrationalLeafDegree.quotient_real_rational
#print axioms GSTNativeIrrationalLeafDegree.gaussian_sqrt_two_gap
#print axioms GSTNativeIrrationalLeafDegree.degree_lower_bound
#print axioms GSTNativeIrrationalLeafDegree.paired_normalized_read
#print axioms GSTNativeIrrationalLeafDegree.paired_read_error
