import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

namespace GSTNativePartialCoverCollisionLength

variable {R : Type*} [CommRing R]

def pairIdeal (u v : R) : Ideal R := Ideal.span {u,v}

theorem pairIdeal_gen_left (u v : R) : u ∈ pairIdeal u v := by
  apply Ideal.subset_span
  simp

theorem pairIdeal_gen_right (u v : R) : v ∈ pairIdeal u v := by
  apply Ideal.subset_span
  simp

/-- Exact scheme intersection of two partially split covers with a unit
root gap and a unit factor in their base branch. -/
theorem partial_cover_ideal (s t a ai z w zi : R) (k d : ℕ)
    (ha : ai * a = 1) (hz : zi * (w-z) = 1) :
    pairIdeal (t^d-z*(s^k*a)) (t^d-w*(s^k*a)) = pairIdeal (s^k) (t^d) := by
  let I := pairIdeal (t^d-z*(s^k*a)) (t^d-w*(s^k*a))
  let J := pairIdeal (s^k) (t^d)
  have h1 : t^d-z*(s^k*a) ∈ I := pairIdeal_gen_left _ _
  have h2 : t^d-w*(s^k*a) ∈ I := pairIdeal_gen_right _ _
  have h3 : (w-z)*(s^k*a) ∈ I := by
    have h := I.sub_mem h1 h2
    convert h using 1 <;> ring
  have h4 : s^k ∈ I := by
    have h := I.mul_mem_left (ai*zi) h3
    convert h using 1
    calc
      s^k = (ai*a)*(zi*(w-z))*s^k := by rw [ha,hz]; simp
      _ = (ai*zi)*((w-z)*(s^k*a)) := by ring
  have h5 : t^d ∈ I := by
    have h := I.add_mem h1 (I.mul_mem_left (z*a) h4)
    convert h using 1 <;> ring
  have h6 : s^k ∈ J := pairIdeal_gen_left _ _
  have h7 : t^d ∈ J := pairIdeal_gen_right _ _
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases hx with hx | hx
    · subst x
      change _ ∈ J
      convert J.sub_mem h7 (J.mul_mem_left (z*a) h6) using 1 <;> ring
    · have hx' : x = t^d-w*(s^k*a) := hx
      subst x
      change _ ∈ J
      convert J.sub_mem h7 (J.mul_mem_left (w*a) h6) using 1 <;> ring
  · apply Ideal.span_le.mpr
    intro x hx
    rcases hx with hx | hx
    · subst x
      exact h4
    · have hx' : x = t^d := hx
      subst x
      exact h5

end GSTNativePartialCoverCollisionLength

#print axioms GSTNativePartialCoverCollisionLength.partial_cover_ideal
