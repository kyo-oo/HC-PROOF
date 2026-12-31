import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Operations
namespace GSTNativeRationalPencilCollision
variable {R : Type*} [CommRing R]

/-- A genuine double graph cut of a pair of rational pencils reduces
exactly to products of their sections, including base loci. -/
theorem graph_pair_ideal (a b l u : R) (hu : u*(l-1)=1) :
    Ideal.span ({a-b, a-l*b} : Set R) = Ideal.span ({a,b} : Set R) := by
  let I := Ideal.span ({a-b, a-l*b} : Set R)
  let J := Ideal.span ({a,b} : Set R)
  have hF : a-b ∈ I := Ideal.subset_span (by simp)
  have hG : a-l*b ∈ I := Ideal.subset_span (by simp)
  have ha : a ∈ J := Ideal.subset_span (by simp)
  have hb : b ∈ J := Ideal.subset_span (by simp)
  have hbI : b ∈ I := by
    have h := I.mul_mem_left u (I.sub_mem hF hG)
    have he : u*((a-b)-(a-l*b)) = b := by
      calc
        _ = (u*(l-1))*b := by ring
        _ = b := by rw [hu,one_mul]
    simpa only [he] using h
  have haI : a ∈ I := by
    have h := I.add_mem hF hbI
    convert h using 1 <;> ring
  change I = J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact J.sub_mem ha hb
    · exact J.sub_mem ha (J.mul_mem_left l hb)
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact haI
    · exact hbI

theorem graph_pair_prime_iff (s0 s1 t0 t1 l u : R) (hu : u*(l-1)=1)
    (P : Ideal R) (hP : P.IsPrime) :
    Ideal.span ({s0*t1-s1*t0, s0*t1-l*(s1*t0)} : Set R) ≤ P ↔
      (s0 ∈ P ∧ s1 ∈ P) ∨ (s0 ∈ P ∧ t0 ∈ P) ∨
      (t1 ∈ P ∧ s1 ∈ P) ∨ (t1 ∈ P ∧ t0 ∈ P) := by
  rw [graph_pair_ideal _ _ l u hu, Ideal.span_le]
  constructor
  · intro h
    have a : s0*t1 ∈ P := h (by simp)
    have b : s1*t0 ∈ P := h (by simp)
    have ha := hP.mem_or_mem a
    have hb := hP.mem_or_mem b
    tauto
  · intro h
    have ha : s0 ∈ P ∨ t1 ∈ P := by tauto
    have hb : s1 ∈ P ∨ t0 ∈ P := by tauto
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rcases ha with h0|h1
      · exact P.mul_mem_right _ h0
      · exact P.mul_mem_left _ h1
    · rcases hb with h0|h1
      · exact P.mul_mem_right _ h0
      · exact P.mul_mem_left _ h1
#print axioms graph_pair_ideal
#print axioms graph_pair_prime_iff
end GSTNativeRationalPencilCollision
