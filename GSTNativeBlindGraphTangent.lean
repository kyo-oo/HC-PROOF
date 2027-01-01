import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite menu of genuine Möbius graph normal axes detects every
nonzero real two-plane in a complex two-space. This is a countermodel
to deducing a uniform avoidance bank from Hodge purity and avoidance
of all finite banks of a chosen blind graph family. The geometric
realization, class compatibility and local stable contact are
separate native receipts; no universal GST conclusion is assumed. -/
namespace GSTNativeBlindGraphTangent

def det2 (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

def graphDet (a b c d l : ℂ) : ℝ :=
  det2 (b - l * a) (d - l * c)

def mixed00 (a b c d : ℂ) : ℝ := a.re * d.re - c.re * b.re
def mixed01 (a b c d : ℂ) : ℝ := a.re * d.im - c.re * b.im
def mixed10 (a b c d : ℂ) : ℝ := a.im * d.re - c.im * b.re
def mixed11 (a b c d : ℂ) : ℝ := a.im * d.im - c.im * b.im

theorem graphDet_formula (a b c d l : ℂ) :
    graphDet a b c d l =
      det2 b d + (l.re^2+l.im^2)*det2 a c +
      l.re*(mixed10 a b c d - mixed01 a b c d) +
      l.im*(mixed11 a b c d + mixed00 a b c d) := by
  simp only [graphDet,det2,mixed00,mixed01,mixed10,mixed11,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring

theorem mixed_minors_identity (a b c d : ℂ) :
    mixed00 a b c d * mixed11 a b c d -
      mixed01 a b c d * mixed10 a b c d = det2 a c * det2 b d := by
  unfold mixed00 mixed11 mixed01 mixed10 det2
  ring

/-- The six possible real coordinate minors of the two tangent vectors
cannot all vanish when they span a real two-plane. Testing the six
nonzero graph slopes ±1, ±2, ±I suffices. -/
theorem finite_axis_contact (a b c d : ℂ)
    (h : det2 a c ≠ 0 ∨ det2 b d ≠ 0 ∨
      mixed00 a b c d ≠ 0 ∨ mixed01 a b c d ≠ 0 ∨
      mixed10 a b c d ≠ 0 ∨ mixed11 a b c d ≠ 0) :
    graphDet a b c d 1 ≠ 0 ∨ graphDet a b c d (-1) ≠ 0 ∨
    graphDet a b c d 2 ≠ 0 ∨ graphDet a b c d (-2) ≠ 0 ∨
    graphDet a b c d Complex.I ≠ 0 ∨ graphDet a b c d (-Complex.I) ≠ 0 := by
  by_contra! he
  obtain ⟨h1, hn1, h2, hn2, hi, hni⟩ := he
  have h1' : det2 b d + det2 a c + (mixed10 a b c d - mixed01 a b c d) = 0 := by
    simpa [graphDet_formula] using h1
  have hn1' : det2 b d + det2 a c - (mixed10 a b c d - mixed01 a b c d) = 0 := by
    simpa [graphDet_formula,sub_eq_add_neg] using hn1
  have h2' : det2 b d + 4 * det2 a c + 2 * (mixed10 a b c d - mixed01 a b c d) = 0 := by
    norm_num [graphDet_formula] at h2
    exact h2
  have hn2' : det2 b d + 4 * det2 a c - 2 * (mixed10 a b c d - mixed01 a b c d) = 0 := by
    norm_num [graphDet_formula] at hn2
    linarith only [hn2]
  have hi' : det2 b d + det2 a c + (mixed11 a b c d + mixed00 a b c d) = 0 := by
    simpa [graphDet_formula] using hi
  have hni' : det2 b d + det2 a c - (mixed11 a b c d + mixed00 a b c d) = 0 := by
    simpa [graphDet_formula,sub_eq_add_neg] using hni
  have ha : det2 a c = 0 := by linarith only [h1',hn1',h2',hn2']
  have hb : det2 b d = 0 := by linarith only [h1',hn1',ha]
  have hm1 : mixed10 a b c d = mixed01 a b c d := by linarith only [h1',hn1']
  have hm2 : mixed11 a b c d = -mixed00 a b c d := by linarith only [hi',hni']
  have hpl := mixed_minors_identity a b c d
  rw [ha,hb,hm1,hm2] at hpl
  have hm00 : mixed00 a b c d = 0 := by
    nlinarith only [hpl,sq_nonneg (mixed00 a b c d),sq_nonneg (mixed01 a b c d)]
  have hm01 : mixed01 a b c d = 0 := by
    nlinarith only [hpl,sq_nonneg (mixed00 a b c d),sq_nonneg (mixed01 a b c d)]
  have hm10 : mixed10 a b c d = 0 := hm1.trans hm01
  have hm11 : mixed11 a b c d = 0 := by rw [hm2,hm00,neg_zero]
  simp [ha,hb,hm00,hm01,hm10,hm11] at h

/-- Explicit existential axis version: no search over arbitrary tangent
configurations or over all degree-one projective graphs is required. -/
theorem exists_nonzero_graph_axis (a b c d : ℂ)
    (h : det2 a c ≠ 0 ∨ det2 b d ≠ 0 ∨
      mixed00 a b c d ≠ 0 ∨ mixed01 a b c d ≠ 0 ∨
      mixed10 a b c d ≠ 0 ∨ mixed11 a b c d ≠ 0) :
    ∃ l:ℂ, l ≠ 0 ∧ graphDet a b c d l ≠ 0 := by
  rcases finite_axis_contact a b c d h with h|h|h|h|h|h
  · exact ⟨1,one_ne_zero,h⟩
  · exact ⟨-1,by norm_num,h⟩
  · exact ⟨2,by norm_num,h⟩
  · exact ⟨-2,by norm_num,h⟩
  · exact ⟨Complex.I,Complex.I_ne_zero,h⟩
  · exact ⟨-Complex.I,neg_ne_zero.mpr Complex.I_ne_zero,h⟩

#print axioms graphDet_formula
#print axioms mixed_minors_identity
#print axioms finite_axis_contact
#print axioms exists_nonzero_graph_axis
end GSTNativeBlindGraphTangent
