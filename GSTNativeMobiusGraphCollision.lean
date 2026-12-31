import Mathlib.Tactic

/-! Exact global algebra for the two-contact, no-triple graph family
used in native graph products.  The actual projective graph curves and their
global contact calibration are explained in the accompanying proof record. -/
namespace GSTNativeMobiusGraphCollision
variable {K : Type*} [Field K] [CharZero K]

def mobius (r x : K) : K := r + (x+r)⁻¹

theorem equal_iff_collision {r s x : K} (hr : x+r ≠ 0)
    (hs : x+s ≠ 0) (hrs : r ≠ s) :
    mobius r x = mobius s x ↔ (x+r)*(x+s)=1 := by
  unfold mobius
  constructor
  · intro h
    have hh : (r-s)*((x+r)*(x+s)-1)=0 := by
      field_simp at h
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hrs))
  · intro h
    field_simp
    linear_combination (r-s)*h

theorem no_triple {r s t x : K} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : x+r ≠ 0) (hs : x+s ≠ 0) (ht : x+t ≠ 0) :
    ¬ (mobius r x = mobius s x ∧ mobius r x = mobius t x) := by
  rintro ⟨h1,h2⟩
  have h1' := (equal_iff_collision hr hs hrs).mp h1
  have h2' := (equal_iff_collision hr ht hrt).mp h2
  have h : (x+r)*(s-t)=0 := by linear_combination h1'-h2'
  exact (sub_ne_zero.mpr hst) ((mul_eq_zero.mp h).resolve_left hr)

theorem collision_not_pole {r s x : K} (h : (x+r)*(x+s)=1) :
    x+r ≠ 0 ∧ x+s ≠ 0 := by
  constructor <;> intro hz <;> simp [hz] at h

/-- The two branch roots are simple for distinct real row parameters. -/
theorem real_collision_simple {r s x : ℝ} (h : (x+r)*(x+s)=1) :
    (x+r)+(x+s) ≠ 0 := by
  intro hz
  have he : x+s = -(x+r) := by linarith
  rw [he] at h
  nlinarith [sq_nonneg (x+r)]

/-- An explicit pair of distinct genuine affine contact roots. -/
theorem real_two_contacts (r s : ℝ) :
    ∃ x y : ℝ, x ≠ y ∧ (x+r)*(x+s)=1 ∧ (y+r)*(y+s)=1 := by
  let d := Real.sqrt ((r-s)^2+4)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d^2 = (r-s)^2+4 := Real.sq_sqrt (by positivity)
  refine ⟨(-(r+s)+d)/2, (-(r+s)-d)/2, ?_, ?_, ?_⟩
  · intro he
    linarith
  · nlinarith [hd2]
  · nlinarith [hd2]

/-- Completeness: any two distinct roots exhaust the affine collision. -/
theorem two_roots_complete {r s x y z : K}
    (hxy : x ≠ y) (hx : (x+r)*(x+s)=1) (hy : (y+r)*(y+s)=1)
    (hz : (z+r)*(z+s)=1) : z=x ∨ z=y := by
  have hsum : x+y+r+s = 0 := by
    have he : (x-y)*(x+y+r+s)=0 := by linear_combination hx-hy
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hxy)
  have he : (z-x)*(z-y)=0 := by
    linear_combination hz-hx+(x-z)*hsum
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

#print axioms equal_iff_collision
#print axioms no_triple
#print axioms real_collision_simple
#print axioms real_two_contacts
#print axioms two_roots_complete
end GSTNativeMobiusGraphCollision
