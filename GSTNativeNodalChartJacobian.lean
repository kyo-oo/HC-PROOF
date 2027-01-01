import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Tactic

namespace GSTNativeNodalChartJacobian

open scoped BigOperators

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- The half-gradient of a symmetric quadratic matrix, defined by an actual row sum. -/
def halfGradient (B : I → I → K) (a : I → K) (i : I) : K :=
  ∑ k, B i k * a k

/-- Quadratic charge in the chart, obtained by contraction of the matrix and vector. -/
def quadratic (B : I → I → K) (a : I → K) : K :=
  ∑ i, a i * halfGradient B a i

/-- The finite exceptional-chart gradient cannot be zero on every free coordinate.
The pivot coordinate is 1, and the quadratic matrix is injective. -/
theorem chartHalfGradient_nonzero
    (B : I → I → K)
    (hnd : Function.Injective (halfGradient B))
    (a : I → K) (j : I) (hj : a j = 1)
    (hq : quadratic B a = 0) :
    ∃ i : I, i ≠ j ∧ halfGradient B a i ≠ 0 := by
  by_contra! h
  have hsum : quadratic B a = a j * halfGradient B a j := by
    unfold quadratic
    apply Finset.sum_eq_single j
    · intro i _ hij
      rw [h i hij, mul_zero]
    · simp
  have hjg : halfGradient B a j = 0 := by
    rw [hj, one_mul] at hsum
    rw [← hsum, hq]
  have hz : halfGradient B a = halfGradient B (fun _ => 0) := by
    funext i
    have hgi : halfGradient B a i = 0 := by
      by_cases hij : i = j
      · simpa [hij] using hjg
      · exact h i hij
    rw [hgi]
    simp [halfGradient]
  have ha := congrFun (hnd hz) j
  rw [hj] at ha
  exact one_ne_zero ha

/-- When 2 is nonzero, the actual quadratic gradient inherits the same read. -/
theorem chartGradient_nonzero
    (B : I → I → K)
    (hnd : Function.Injective (halfGradient B))
    (a : I → K) (j : I) (hj : a j = 1)
    (hq : quadratic B a = 0) (h2 : (2 : K) ≠ 0) :
    ∃ i : I, i ≠ j ∧ (2 : K) * halfGradient B a i ≠ 0 := by
  obtain ⟨i, hij, hi⟩ := chartHalfGradient_nonzero B hnd a j hj hq
  exact ⟨i, hij, mul_ne_zero h2 hi⟩

/-- Saturation of a nonexceptional principal equation along the chart coordinate:
if F is not divisible by the prime u, no new support appears after removing u. -/
theorem principalSaturation {R : Type*} [CommRing R] [IsDomain R]
    (u F : R) (hu : Prime u) (hF : ¬ u ∣ F)
    (m : ℕ) (g : R) (hg : F ∣ u ^ m * g) : F ∣ g := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    obtain ⟨h, hh⟩ := hg
    have huFh : u ∣ F * h := by
      refine ⟨u^m*g, ?_⟩
      rw [← hh, pow_succ]
      ac_rfl
    rcases hu.dvd_mul.mp huFh with hbad | hhdiv
    · exact (hF hbad).elim
    · obtain ⟨t, ht⟩ := hhdiv
      apply ih
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ hu.ne_zero
      rw [ht, pow_succ] at hh
      calc
        u * (u ^ m * g) = u ^ m * u * g := by ac_rfl
        _ = F * (u * t) := hh
        _ = u * (F * t) := by ac_rfl

end GSTNativeNodalChartJacobian
