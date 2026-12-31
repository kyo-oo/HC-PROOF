import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Field evaluations of genuine orthogonal CRT component idempotents
assign a contact to precisely one actual branch. The geometric identification
of idempotents with global branches must be established independently. -/
namespace GSTNativeGlobalContactIdempotents
open scoped BigOperators

theorem unique_one {B A K : Type*} [Fintype B] [CommRing A] [Field K]
    (e : B → A) (φ : A →+* K) (he : ∀ b, e b * e b = e b)
    (ho : ∀ b c, b ≠ c → e b * e c = 0) (hcover : ∑ b,e b=1) :
    ∃! b, φ (e b) =1 := by
  classical
  have hi : ∀ b, φ (e b) =0 ∨ φ (e b) =1 := by
    intro b
    have hh : φ (e b) *φ (e b) =φ (e b) := by rw [←map_mul,he]
    have h0 : φ (e b) *(φ (e b) -1)=0 := by rw [mul_sub,hh,mul_one,sub_self]
    exact (mul_eq_zero.mp h0).imp id sub_eq_zero.mp
  have hs : ∃ b, φ (e b) =1 := by
    by_contra! hn
    have hz : ∑ b, φ (e b) =0 := Finset.sum_eq_zero (fun b _ => (hi b).resolve_right (hn b))
    have h1 : ∑ b, φ (e b) =1 := by rw [←map_sum,hcover,map_one]
    exact one_ne_zero (h1.symm.trans hz)
  obtain ⟨b,hb⟩ := hs
  refine ⟨b,hb,?_⟩
  intro c hc
  by_contra hcb
  have h := congrArg φ (ho c b hcb)
  rw [map_mul,hc,hb,mul_one,map_zero] at h
  exact one_ne_zero h

#print axioms unique_one
end GSTNativeGlobalContactIdempotents
