import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

/-!
# Native rational-root selector
Exact polynomial selector and conormal leaves for the original-X finite
projection bank (GSTNativeLocalExcessBranch:11–43 and reserve:38–86 at 59c219e).
These do not assert graph closure, target-sensitive period, or universal GST.
Research draft; not yet locally compiled.
-/
namespace GSTNativeRationalSelector
variable {R : Type*} [CommRing R]

def deltaPow (x y : R) : ℕ → R
  | 0 => 0
  | n+1 => x^n + y * deltaPow x y n

theorem selector_pow_sub (x y : R) (n : ℕ) :
    x^n-y^n = (x-y)*deltaPow x y n := by
  induction n with
  | zero => simp [deltaPow]
  | succ n ih =>
    calc
      _ = (x-y)*x^n + y*(x^n-y^n) := by simp only [pow_succ]; ring
      _ = _ := by rw [ih, deltaPow]; ring

def value (d : ℕ) (c : ℕ → R) (x : R) : R :=
  ∑ i ∈ Finset.range (d+1), c i*x^i

def difference (d : ℕ) (c : ℕ → R) (x y : R) : R :=
  ∑ i ∈ Finset.range (d+1), c i*deltaPow x y i

theorem selector_difference (d : ℕ) (c : ℕ → R) (x y : R) :
    value d c x - value d c y = (x-y)*difference d c x y := by
  unfold value difference
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = c i*(x^i-y^i) := by ring
    _ = _ := by rw [selector_pow_sub]; ring

def numerator (d : ℕ) (c : ℕ → R) (a b : R) : R :=
  ∑ i ∈ Finset.range (d+1), c i*a^i*b^(d-i)

theorem numerator_identity (d : ℕ) (c : ℕ → R) (a b invb : R)
    (hb : b*invb = 1) :
    b^d*value d c (a*invb) = numerator d c a b := by
  unfold value numerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : b^d = b^i*b^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hle]
  have hinv : b^i*invb^i = 1 := by rw [← mul_pow, hb, one_pow]
  calc
    _ = (b^i*invb^i)*(c i*a^i*b^(d-i)) := by rw [hpow, mul_pow]; ring
    _ = _ := by rw [hinv, one_mul]

theorem delta_sqzero (x e : R) (he : e*e=0) (n : ℕ) :
    e*deltaPow (x+e) x n = e*deltaPow x x n := by
  induction n with
  | zero => simp [deltaPow]
  | succ n ih =>
    have hp : e*((x+e)^n - x^n)=0 := by
      rw [selector_pow_sub]
      have h : x+e-x=e := by ring
      rw [h, ← mul_assoc, he, zero_mul]
    simp only [deltaPow]
    linear_combination hp + x*ih

theorem selector_first_order (d : ℕ) (c : ℕ → R) (x e : R)
    (he : e*e=0) :
    value d c (x+e)-value d c x = e*difference d c x x := by
  rw [selector_difference]
  have hx : x+e-x=e := by ring
  rw [hx]
  unfold difference
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = c i*(e*deltaPow (x+e) x i) := by ring
    _ = c i*(e*deltaPow x x i) := by rw [delta_sqzero x e he i]
    _ = _ := by ring

theorem numerator_first_order (d : ℕ) (c : ℕ → R) (a b invb e : R)
    (hb : b*invb=1) (he : e*e=0) :
    numerator d c (a+e) b - numerator d c a b =
      b^d*(e*invb)*difference d c (a*invb) (a*invb) := by
  have he' : (e*invb)*(e*invb)=0 := by
    calc
      _ = (e*e)*(invb*invb) := by ring
      _ = _ := by rw [he, zero_mul]
  rw [← numerator_identity d c (a+e) b invb hb,
      ← numerator_identity d c a b invb hb, ← mul_sub, add_mul,
      selector_first_order d c (a*invb) (e*invb) he']
  ring


/-- Unique first-order normal correction when the actual derivative is
a unit and the defect is square-zero. -/
theorem selector_sqzero_lift (d : ℕ) (c : ℕ → R) (x v : R)
    (hv : difference d c x x * v = 1)
    (hf : value d c x * value d c x = 0) :
    ∃! e : R, e * e = 0 ∧ value d c (x+e) = 0 := by
  let e : R := -(value d c x) * v
  have he : e*e = 0 := by
    change (-(value d c x)*v)*(-(value d c x)*v)=0
    calc
      _ = (value d c x * value d c x)*(v*v) := by ring
      _ = 0 := by rw [hf, zero_mul]
  have hed : e * difference d c x x = -(value d c x) := by
    change (-(value d c x)*v)*difference d c x x = _
    calc
      _ = -(value d c x) * (difference d c x x * v) := by ring
      _ = _ := by rw [hv, mul_one]
  have hfirst := selector_first_order d c x e he
  rw [hed] at hfirst
  have hroot : value d c (x+e)=0 := by linear_combination hfirst
  refine ⟨e, ⟨he,hroot⟩, ?_⟩
  intro y hy
  have hyfirst := selector_first_order d c x y hy.1
  rw [hy.2] at hyfirst
  have hyd : y*difference d c x x = -(value d c x) := by
    linear_combination -hyfirst
  calc
    y = (y * difference d c x x) * v := by rw [mul_assoc, hv, mul_one]
    _ = e := by rw [hyd]

section Field
variable {K : Type*} [Field K]

theorem norm_zero_iff (d : ℕ) (c : ℕ → K) (a b : K) (hb : b ≠ 0) :
    numerator d c a b = 0 ↔ value d c (a/b) = 0 := by
  rw [← numerator_identity d c a b b⁻¹ (mul_inv_cancel₀ hb), div_eq_mul_inv]
  simp [mul_eq_zero, pow_ne_zero d hb]

theorem literal_selector (d : ℕ) (c : ℕ → K) (a b z : K) (hb : b ≠ 0) :
    (b*z=a ∧ value d c z=0) ↔ (z=a/b ∧ numerator d c a b=0) := by
  constructor
  · rintro ⟨h,hp⟩
    have hz : z=a/b := (eq_div_iff hb).2 (by simpa [mul_comm] using h)
    exact ⟨hz, (norm_zero_iff d c a b hb).2 (hz ▸ hp)⟩
  · rintro ⟨rfl,h⟩
    exact ⟨by rw [mul_comm, div_mul_cancel₀ _ hb], (norm_zero_iff d c a b hb).1 h⟩
end Field
end GSTNativeRationalSelector
