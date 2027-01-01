import Mathlib.Tactic
namespace GSTNativeFreeCyclicCode
theorem periodic_step (w : ℕ → Bool) (r : ℕ) (hp : ∀ i, w (i+r)=w i) (i k : ℕ) : w (i+k*r)=w i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
theorem cyclic_transition (r : ℕ) (hr : 0<r) (w : ℕ → Bool)
    (hp : ∀ i, w (i+r)=w i) (h0 : ∃ i, w i=false) (h1 : ∃ i, w i=true) :
    ∃ i, w i=false ∧ w (i+1)=true := by
  classical
  by_contra h
  obtain ⟨i,hi⟩ := h0
  obtain ⟨j,hj⟩ := h1
  have hs (k : ℕ) (hk : w k=false) : w (k+1)=false := by
    cases hn : w (k+1) with
    | false => rfl
    | true => exact False.elim (h ⟨k,hk,hn⟩)
  have hf : ∀ k, w (i+k)=false := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih => simpa [Nat.add_assoc] using hs (i+k) ih
  have hmul : i ≤ i*r := by
    simpa using Nat.mul_le_mul_left i (show 1 ≤ r by omega)
  have he : i+(j+i*r-i)=j+i*r := by omega
  have hz := hf (j+i*r-i)
  rw [he, periodic_step w r hp j i, hj] at hz
  contradiction
section Action
variable {A : Type*} [AddCommGroup A]
def signed (b : Bool) (x : A) : A := if b then -x else x
def bit (a : A) (b : Bool) : A := if b then a else 0
theorem signed_sum (b : Bool) (x y : A) : signed b (x+y)=signed b x+signed b y := by
  cases b <;> simp [signed,add_comm]
theorem signed_comp (b c : Bool) (x : A) : signed b (signed c x)=signed (Bool.xor b c) x := by
  cases b <;> cases c <;> simp [signed]
theorem bit_sum (a : A) (ha : a+a=0) (b c : Bool) : bit a b+bit a c=bit a (Bool.xor b c) := by
  cases b <;> cases c <;> simp [bit,ha]
theorem signed_bit (a : A) (ha : a+a=0) (b c : Bool) : signed b (bit a c)=bit a c := by
  have hn : -a=a := by
    calc -a = -a+(a+a) := by rw [ha,add_zero]
    _ = a := by abel
  cases b <;> cases c <;> simp [signed,bit,hn]
theorem affine_composition (a x : A) (ha : a+a=0) (b c u v : Bool) :
    signed b (signed c x+bit a v)+bit a u =
      signed (Bool.xor b c) x + bit a (Bool.xor u v) := by
  rw [signed_sum,signed_comp,signed_bit a ha]
  rw [add_assoc,add_comm (bit a v) (bit a u),bit_sum a ha]
theorem translated_fixed_point_impossible (a x : A) (ha : a ≠ 0) :
    signed false x+bit a true ≠ x := by
  simp [signed,bit,ha]
end Action
end GSTNativeFreeCyclicCode
