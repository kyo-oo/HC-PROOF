import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic
/-! Native phase root bank: the first r-1 positive moments may vanish
identically while the r-th retains the full moving root. This is the
exact finite algebra of the antiholomorphic rotating-graph example. -/
open scoped BigOperators
namespace GSTNativeRootMomentSharpness

variable {K : Type*} [Field K] {r : ℕ}

def moment (ζ g : K) (s : ℕ) : K :=
  ∑ i : Fin r, ((ζ ^ i.val) * g) ^ s

theorem all_low_moments_zero (ζ g : K) (hζ : IsPrimitiveRoot ζ r)
    (s : ℕ) (hs : 0 < s) (hsr : s < r) :
    moment (r:=r) ζ g s = 0 := by
  have hp : (ζ ^ s) ^ r = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hne : ζ ^ s - 1 ≠ 0 :=
    sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hs.ne' hsr)
  have hg : (∑ i ∈ Finset.range r, (ζ ^ s) ^ i) = 0 := by
    have he := geom_sum_mul (ζ ^ s) r
    rw [hp, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right hne
  unfold moment
  calc
    (∑ i : Fin r, ((ζ ^ i.val) * g) ^ s) =
        (∑ i : Fin r, (ζ ^ s) ^ i.val) * g ^ s := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, ← pow_mul, Nat.mul_comm i.val s, pow_mul]
    _ = 0 := by
      rw [Fin.sum_univ_eq_sum_range, hg, zero_mul]

theorem final_moment (ζ g : K) (hζ : IsPrimitiveRoot ζ r) :
    moment (r:=r) ζ g r = (r : K) * g ^ r := by
  unfold moment
  calc
    (∑ i : Fin r, ((ζ ^ i.val) * g) ^ r) = ∑ _i : Fin r, g ^ r := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, ← pow_mul, Nat.mul_comm i.val r, pow_mul,
        hζ.pow_eq_one, one_pow, one_mul]
    _ = _ := by simp [nsmul_eq_mul]

theorem final_moment_nonzero [CharZero K] (ζ g : K)
    (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (hg : g ≠ 0) :
    moment (r:=r) ζ g r ≠ 0 := by
  rw [final_moment ζ g hζ]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ hg)

#print axioms all_low_moments_zero
#print axioms final_moment
#print axioms final_moment_nonzero
end GSTNativeRootMomentSharpness
