import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! The finite monodromy layer of an actual ramified root disk `t^m = u`.
The geometric identification of a local GST branch with this disk is separate. -/
namespace GSTNativeBranchMonodromyOrbit
open scoped BigOperators

variable {m : ℕ} [NeZero m]

/-- Every signed bank invariant under the branch shift is invariant under
all positive iterates of that actual shift. -/
theorem shift_nat (w : ZMod m → ℚ) (s : ZMod m)
    (h : ∀ j, w (j + s) = w j) (n : ℕ) (j : ZMod m) :
    w (j + (n : ZMod m) * s) = w j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]

/-- The deck inverse is also compatible with the signed bank. -/
theorem shift_neg (w : ZMod m → ℚ) (s : ZMod m)
    (h : ∀ j, w (j + s) = w j) (j : ZMod m) :
    w (j + -s) = w j := by
  have he := h (j + -s)
  simpa [add_assoc] using he.symm

/-- Signed bank invariance under all integer deck iterates. -/
theorem shift_int (w : ZMod m → ℚ) (s : ZMod m)
    (h : ∀ j, w (j + s) = w j) (n : ℤ) (j : ZMod m) :
    w (j + (n : ZMod m) * s) = w j := by
  cases n with
  | ofNat n => simpa using shift_nat w s h n j
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, ← mul_neg]
    simpa using shift_nat w (-s) (shift_neg w s h) (n+1) j

/-- Bézout compresses winding ℓ to its gcd with the root order m. -/
theorem gcd_shift (w : ZMod m → ℚ) (ℓ : ℕ)
    (h : ∀ j, w (j + (ℓ : ZMod m)) = w j) (j : ZMod m) :
    w (j + (Nat.gcd m ℓ : ZMod m)) = w j := by
  have he := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab m ℓ)
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_add,
    ZMod.natCast_self, zero_mul, zero_add] at he
  rw [he, mul_comm]
  exact shift_int w (ℓ : ZMod m) h (Nat.gcdB m ℓ) j

/-- Compatibility is precisely compatibility under the gcd shift. -/
theorem gcd_shift_iff (w : ZMod m → ℚ) (ℓ : ℕ) :
    (∀ j, w (j + (ℓ : ZMod m)) = w j) ↔
    (∀ j, w (j + (Nat.gcd m ℓ : ZMod m)) = w j) := by
  constructor
  · exact fun h => gcd_shift w ℓ h
  · intro h j
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_right m ℓ
    have he : (ℓ : ZMod m) = (q : ZMod m) * (Nat.gcd m ℓ : ZMod m) := by
      calc
        (ℓ : ZMod m) = ((Nat.gcd m ℓ * q : ℕ) : ZMod m) :=
          congrArg (fun z : ℕ => (z : ZMod m)) hq
        _ = _ := by rw [Nat.cast_mul, mul_comm]
    rw [he]
    exact shift_nat w _ h q j

/-- Exact signed-bank constancy along every gcd orbit. -/
theorem equal_on_gcd_orbit (w : ZMod m → ℚ) (ℓ : ℕ)
    (h : ∀ j, w (j + (ℓ : ZMod m)) = w j)
    (a b : ZMod m) (n : ℤ)
    (hb : b = a + (n : ZMod m) * (Nat.gcd m ℓ : ZMod m)) :
    w b = w a := by
  rw [hb]
  exact shift_int w _ (gcd_shift w ℓ h) n a

/-- A primitive monodromy shift forces the bank to be constant. -/
theorem primitive_const (w : ZMod m → ℚ) (ℓ : ℕ)
    (hc : Nat.gcd m ℓ = 1)
    (h : ∀ j, w (j + (ℓ : ZMod m)) = w j) (j : ZMod m) :
    w j = w 0 := by
  have hs : ∀ k : ZMod m, w (k+1) = w k := by
    intro k
    simpa [hc] using gcd_shift w ℓ h k
  simpa [ZMod.natCast_zmod_val] using shift_nat w 1 hs j.val 0

/-- The primitive orbit carries no nonzero zero-total rational contrast. -/
theorem primitive_zero (w : ZMod m → ℚ) (ℓ : ℕ)
    (hc : Nat.gcd m ℓ = 1)
    (h : ∀ j, w (j + (ℓ : ZMod m)) = w j)
    (hz : ∑ j : ZMod m, w j = 0) (j : ZMod m) : w j = 0 := by
  have he : ∑ k : ZMod m, w k = ∑ _k : ZMod m, w 0 :=
    Finset.sum_congr rfl (fun k _ => primitive_const w ℓ hc h k)
  rw [he] at hz
  have hn : (Fintype.card (ZMod m) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
  rw [primitive_const w ℓ hc h j]
  exact (mul_eq_zero.mp hz).resolve_left hn

end GSTNativeBranchMonodromyOrbit
