import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace GSTNativeCorrelatedPhaseTrace
open scoped BigOperators
variable {G K : Type*} [Fintype G] [Field K]
theorem nontrivial_character_trace_zero (f : G → K) (e : G ≃ G) (ζ : K)
    (hζ : ζ ≠ 1) (he : ∀ g, f (e g) = ζ * f g) : (∑ g, f g) = 0 := by
  have hs : (∑ g, f g) = ζ * ∑ g, f g := by
    calc
      _ = ∑ g, f (e g) := (Equiv.sum_comp e f).symm
      _ = ∑ g, ζ * f g := by simp_rw [he]
      _ = _ := (Finset.mul_sum ..).symm
  have hz : (1-ζ)*(∑ g, f g) = 0 := by
    calc
      _ = (∑ g, f g)-ζ*(∑ g, f g) := by ring
      _ = 0 := sub_eq_zero.mpr hs
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hζ))
theorem shared_sign_mixed_trace (x y x' y' : K) (hx : x' = -x) (hy : y' = -y) :
    x*y+x'*y' = 2*x*y := by rw [hx,hy]; ring
end GSTNativeCorrelatedPhaseTrace
