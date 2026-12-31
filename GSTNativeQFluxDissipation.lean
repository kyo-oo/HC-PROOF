import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

/-! # Prescribed native Quanta-Flux dissipation

A source is sought only for one prescribed linear detector on the original X.
Actual cycle repairs may be nonlinear in the path. A full vector telescope,
uniformly finite error tower, terminal repair, rank of the auxiliary space,
or a preselected target cycle are unnecessary. The residual flux identity
uses an independently supplied genuine placement-sensitive class read.

The strict scalar leakage budget is a new sufficient *geometric* receipt:
no assertion that it holds for all varieties is made here. In particular,
formal N-hole, local-Jacobian, or tape coefficients are not such receipts.
-/
noncomputable section
namespace GSTNativeQFluxDissipation
open scoped BigOperators
variable {A A0 Y X : Type*}
  [AddCommGroup A] [Module ℚ A]
  [AddCommGroup A0] [Module ℚ A0]
  [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup X] [Module ℚ X]

/-- A reconstruction returns actual original-X cycles along the native path.
The path and boundary may depend arbitrarily on the successive world choices.
Only the placement-sensitive scalar flux conservation is used. -/
theorem scalar_flux_identity
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (r : Y →ₗ[ℚ] X) (R : A →ₗ[ℚ] A0)
    (q : X →ₗ[ℚ] ℚ)
    (hnat : ∀ a, cl0 (R a) = r (cl a))
    (path boundary : ℕ → Y) (native : ℕ → A)
    (hstep : ∀ n, path n = cl (native n) + boundary n + path (n+1))
    (N : ℕ) :
    q (r (path 0)) - q (r (path N)) -
      (∑ i ∈ Finset.range N, q (r (boundary i))) =
      q (cl0 (∑ i ∈ Finset.range N, R (native i))) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_add]
      have h := congrArg (fun z => q (r z)) (hstep n)
      simp only [map_add] at h
      rw [← hnat] at h
      linarith

/-- The read's initial charge need only strictly exceed the final charge plus
the accumulated leakage; no individual boundary is required to vanish. -/
theorem source_of_strict_flux_budget
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (r : Y →ₗ[ℚ] X) (R : A →ₗ[ℚ] A0)
    (q : X →ₗ[ℚ] ℚ)
    (hnat : ∀ a, cl0 (R a) = r (cl a))
    (path boundary : ℕ → Y) (native : ℕ → A)
    (hstep : ∀ n, path n = cl (native n) + boundary n + path (n+1))
    (N : ℕ)
    (hlive : |q (r (path N)) + ∑ i ∈ Finset.range N, q (r (boundary i))| <
      |q (r (path 0))|) :
    ∃ n < N, q (cl0 (R (native n))) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hsum : q (cl0 (∑ i ∈ Finset.range N, R (native i))) = 0 := by
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun i hi => hn i (Finset.mem_range.mp hi)
  have h := scalar_flux_identity cl cl0 r R q hnat path boundary native hstep N
  rw [hsum] at h
  have he : q (r (path N)) + ∑ i ∈ Finset.range N, q (r (boundary i)) =
    q (r (path 0)) := by linarith
  rw [he] at hlive
  exact absurd hlive (lt_irrefl _)

/-- An exact obstruction usable even when the entire auxiliary fiber never
terminates and each boundary is nonzero. If q has no actual source on X, the
sum of the terminal and seam read is frozen at the original charge along
EVERY finite prefix. This is not a rank of an artificial copy space. -/
theorem blind_flux_conserved
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (r : Y →ₗ[ℚ] X) (R : A →ₗ[ℚ] A0)
    (q : X →ₗ[ℚ] ℚ)
    (hnat : ∀ a, cl0 (R a) = r (cl a))
    (path boundary : ℕ → Y) (native : ℕ → A)
    (hstep : ∀ n, path n = cl (native n) + boundary n + path (n+1))
    (hblind : ∀ z : A0, q (cl0 z) = 0)
    (N : ℕ) :
    q (r (path N)) + ∑ i ∈ Finset.range N, q (r (boundary i)) =
      q (r (path 0)) := by
  have h := scalar_flux_identity cl cl0 r R q hnat path boundary native hstep N
  rw [hblind] at h
  linarith

/-- Two global placements with the same *observed* seam flux and unequal
observed starting/terminal contrast force a q-sensitive native cycle.
Neither full geometric boundary equality nor exact target matching enters.
This can be used with two selected global homogeneous pulse constructions. -/
theorem two_observed_paths_source
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (r : Y →ₗ[ℚ] X) (R : A →ₗ[ℚ] A0)
    (q : X →ₗ[ℚ] ℚ)
    (hnat : ∀ a, cl0 (R a) = r (cl a))
    (path boundary : Bool → ℕ → Y) (native : Bool → ℕ → A)
    (hstep : ∀ b n, path b n = cl (native b n) + boundary b n + path b (n+1))
    (N M : ℕ)
    (hseam : ∑ i ∈ Finset.range N, q (r (boundary true i)) =
      ∑ i ∈ Finset.range M, q (r (boundary false i)))
    (hcontrast : q (r (path true 0)) - q (r (path true N)) ≠
      q (r (path false 0)) - q (r (path false M))) :
    ∃ z : A0, q (cl0 z) ≠ 0 := by
  refine ⟨(∑ i ∈ Finset.range N, R (native true i)) -
    (∑ i ∈ Finset.range M, R (native false i)), ?_⟩
  have ht := scalar_flux_identity cl cl0 r R q hnat (path true)
    (boundary true) (native true) (hstep true) N
  have hf := scalar_flux_identity cl cl0 r R q hnat (path false)
    (boundary false) (native false) (hstep false) M
  intro hz
  rw [map_sub, map_sub] at hz
  apply hcontrast
  linarith

#print axioms scalar_flux_identity
#print axioms source_of_strict_flux_budget
#print axioms blind_flux_conserved
#print axioms two_observed_paths_source
end GSTNativeQFluxDissipation
