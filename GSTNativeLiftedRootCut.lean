import Mathlib.Tactic.LinearCombination
import GSTNativeJacobianPulse
open BigOperators

namespace GSTNativeLiftedRootCut
variable {R : Type*} [CommRing R]

def ddPow (t a : R) : ℕ → R
  | 0 => 0
  | n+1 => t * ddPow t a n + a^n

theorem pow_difference (t a : R) (n : ℕ) : t^n-a^n=(t-a)*ddPow t a n := by
  induction n with
  | zero => simp [ddPow]
  | succ n ih =>
    simp only [pow_succ, ddPow]
    calc
      t^n*t-a^n*a = t*(t^n-a^n)+(t-a)*a^n := by ring
      _ = t*((t-a)*ddPow t a n)+(t-a)*a^n := by rw [ih]
      _ = (t-a)*(t*ddPow t a n+a^n) := by ring

theorem finite_poly_difference (t a : R) (c : ℕ → R) (s : Finset ℕ) :
    (∑ i ∈ s, c i*t^i) - (∑ i ∈ s, c i*a^i) =
      (t-a)*(∑ i ∈ s, c i*ddPow t a i) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    c i*t^i-c i*a^i = c i*(t^i-a^i) := by ring
    _ = c i*((t-a)*ddPow t a i) := by rw [pow_difference]
    _ = (t-a)*(c i*ddPow t a i) := by ring

theorem lifted_root_eliminate (x q f v : R) (hF : x*q+f=0) (hv : q*v=1) : x = -f*v := by
  have h : x*q = -f := by linear_combination hF
  calc
    x = x*(q*v) := by rw [hv,mul_one]
    _ = (x*q)*v := by ring
    _ = -f*v := by rw [h]

theorem lifted_root_ideal (I : Ideal R) (x q f v : R)
    (hf : f ∈ I) (hF : x*q+f=0) (hv : q*v=1) : x ∈ I := by
  rw [lifted_root_eliminate x q f v hF hv]
  simpa [mul_comm] using I.mul_mem_left v (I.neg_mem hf)

theorem root_cut_span (S : Set R) (x q f v : R)
    (hf : f ∈ Ideal.span S) (hF : x*q+f=0) (hv : q*v=1) :
    Ideal.span (S ∪ {x}) = Ideal.span S := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz | hz
    · exact Ideal.subset_span hz
    · have hzx : z=x := by simpa using hz
      subst z
      exact lifted_root_ideal (Ideal.span S) x q f v hf hF hv
  · exact Ideal.span_mono Set.subset_union_left


/-- The unit divided difference and its actual product-rule rows give
equality of Jacobian scheme ideals, not only equality of supports. -/
theorem lifted_root_jacIdeal {I : Type*} (x q f v : R)
    (dx dq df : I → R) (hF : x*q+f=0) (hv : q*v=1)
    (hder : ∀ i, dx i*q+x*dq i+df i=0) :
    GSTNativeJacobianPulse.jacIdeal f df =
      GSTNativeJacobianPulse.jacIdeal x dx := by
  have he : f = (-q)*x := by linear_combination hF
  have hr : df = fun i => (-q)*dx i + (-dq i)*x := by
    funext i
    linear_combination hder i
  rw [he, hr]
  exact GSTNativeJacobianPulse.unit_jacIdeal x (-q) (-v) dx (fun i => -dq i)
    (by simpa using hv)

end GSTNativeLiftedRootCut
