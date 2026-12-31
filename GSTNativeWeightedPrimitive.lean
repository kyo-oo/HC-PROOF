import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! The finite signed owner address wave is equivariant under genuine
nonuniform rational product-polarization coefficients. -/
open scoped BigOperators
namespace GSTNativeWeightedPrimitive
variable {I : Type*} [Fintype I] [DecidableEq I]

def weight (a : I → ℚ) (s : Finset I) : ℚ := ∏ i ∈ s, a i
def wave (f : Finset I → ℚ) (s : Finset I) : ℚ := ∑ i ∈ s, f (s.erase i)
def weightedWave (a : I → ℚ) (f : Finset I → ℚ) (s : Finset I) : ℚ :=
  ∑ i ∈ s, a i * f (s.erase i)

theorem scaled_wave (a : I → ℚ) (f : Finset I → ℚ) (s : Finset I) :
    weightedWave a (fun t => weight a t * f t) s = weight a s * wave f s := by
  unfold weightedWave wave
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : weight a (s.erase i) * a i = weight a s :=
    Finset.prod_erase_mul s a hi
  calc
    _ = (weight a (s.erase i) * a i) * f (s.erase i) := by ring
    _ = _ := by rw [h]

def paired (B : Finset (Finset I)) (f g : Finset I → ℚ) : ℚ :=
    ∑ s ∈ B, f s * g sᶜ

theorem scaled_pair (B : Finset (Finset I)) (a : I → ℚ) (f g : Finset I → ℚ) :
    paired B (fun t => weight a t * f t) (fun t => weight a t * g t) =
       (∏ i, a i) * paired B f g := by
  unfold paired
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have h : weight a s * weight a sᶜ = ∏ i, a i :=
    Finset.prod_mul_prod_compl s a
  calc
    _ = (weight a s * weight a sᶜ)*(f s*g sᶜ) := by ring
    _ = _ := by rw [h]

theorem weight_ne_zero (a : I → ℚ) (ha : ∀ i, a i ≠ 0) (s : Finset I) :
    weight a s ≠ 0 := by
  unfold weight
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)

/-- Inverse weighted addresses recover every coefficient, not just
a selected primitive frame. -/
theorem weighted_wave_zero_iff (a : I → ℚ) (ha : ∀ i, a i ≠ 0)
    (f : Finset I → ℚ) (s : Finset I) :
    weightedWave a (fun t => weight a t * f t) s = 0 ↔ wave f s = 0 := by
  rw [scaled_wave, mul_eq_zero]
  simp [weight_ne_zero a ha s]

theorem weighted_inverse (a : I → ℚ) (ha : ∀ i, a i ≠ 0)
    (g : Finset I → ℚ) (s : Finset I) :
    weight a s * (g s / weight a s) = g s := by
  rw [mul_comm,div_mul_cancel₀ _ (weight_ne_zero a ha s)]

theorem signed_scaled_norm (B : Finset (Finset I)) (a : I → ℚ)
    (f : Finset I → ℚ) (sgn : ℚ) (hs : sgn * sgn = 1)
    (hc : ∀ s ∈ B, f sᶜ = sgn * f s) :
    sgn * paired B (fun t => weight a t * f t) (fun t => weight a t * f t) =
      (∏ i, a i) * ∑ s ∈ B, (f s)^2 := by
  rw [scaled_pair]
  have h : sgn * paired B f f = ∑ s ∈ B, (f s)^2 := by
    unfold paired
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hB
    rw [hc s hB]
    calc
      _ = (sgn*sgn)*(f s)^2 := by ring
      _ = _ := by rw [hs,one_mul]
  calc
    _ = (∏ i, a i)*(sgn * paired B f f) := by ring
    _ = _ := by rw [h]

#print axioms weighted_wave_zero_iff
#print axioms weighted_inverse
#print axioms signed_scaled_norm
#print axioms scaled_wave
#print axioms scaled_pair
end GSTNativeWeightedPrimitive
