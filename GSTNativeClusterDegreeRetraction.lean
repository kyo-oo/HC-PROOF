import Mathlib.Tactic
namespace GSTNativeClusterDegreeRetraction
theorem degree_one_if_left_inverse (d e : ℤ) (hd : 0 < d) (h : d*e=1) : d=1 := by
  have he : 0 < e := by
    by_contra! hn
    have hh : d*e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hn
    omega
  have hle : d ≤ d*e := by
    nlinarith [mul_nonneg hd.le (show 0 ≤ e-1 by omega)]
  omega
theorem nontrivial_cover_no_integral_left_inverse (d : ℤ) (hd : 1 < d) :
    ¬∃ e : ℤ, d*e=1 := by
  rintro ⟨e,he⟩
  have := degree_one_if_left_inverse d e (by omega) he
  omega
end GSTNativeClusterDegreeRetraction
