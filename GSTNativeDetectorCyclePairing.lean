import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Actual detector chain realization: vector-space chain pairing core

The owner's cocycle/coboundary separation argument extends to arbitrary
rational detectors, not just the existence of a nonzero cochain.
This file supplies the linear chain factorization and pairing theorem
without introducing a Hodge direction or postulating a geometric cycle.
The actual singular-chain specialization must independently identify its
quotient and dual differential; this is not yet a cycle-class comparison.
-/
noncomputable section
namespace GSTNativeDetectorCyclePairing

variable {C D W H : Type*} [AddCommGroup C] [Module ℚ C]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup H] [Module ℚ H]

/-- A chain cofunctional that vanishes on cycles factors through the
actual boundary. Its extension to the preceding chain module is a
cochain primitive. -/
theorem factor_through_boundary (d : C →ₗ[ℚ] D) (φ : C →ₗ[ℚ] ℚ)
    (h : ∀ c ∈ LinearMap.ker d, φ c = 0) :
    ∃ ψ : D →ₗ[ℚ] ℚ, ψ.comp d = φ := by
  let lift := (LinearMap.ker d).liftQ φ h
  let r : LinearMap.range d →ₗ[ℚ] ℚ :=
    lift.comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend r
  refine ⟨ψ, ?_⟩
  ext c
  have he := LinearMap.congr_fun hψ ⟨d c, LinearMap.mem_range_self d c⟩
  change ψ (d c) = r ⟨d c, LinearMap.mem_range_self d c⟩ at he
  rw [LinearMap.comp_apply, he]
  simp [r, lift]
  rfl

variable (d : C →ₗ[ℚ] D) (embed : W →ₗ[ℚ] (C →ₗ[ℚ] ℚ))
    (Q : W →ₗ[ℚ] H) (hsurj : Function.Surjective Q)
    (hboundary : ∀ φ ∈ LinearMap.ker Q, ∀ z : LinearMap.ker d,
      embed φ z = 0)

/-- Evaluation at an actual chain cycle descends to the cohomology
quotient as the coboundary evaluation vanishes. -/
def detectorAt (z : LinearMap.ker d) : H →ₗ[ℚ] ℚ :=
  ((LinearMap.ker Q).liftQ
      ((Module.Dual.eval ℚ C (z : C)).comp embed)
      (fun φ hφ => hboundary φ hφ z)).comp
    (Q.quotKerEquivOfSurjective hsurj).symm.toLinearMap

@[simp]
theorem detectorAt_read (z : LinearMap.ker d) (φ : W) :
    detectorAt d embed Q hsurj hboundary z (Q φ) = embed φ z := by
  unfold detectorAt
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- The entire space of cycle reads is closed under linear combinations,
and each read is still evaluation on one actual chain cycle. -/
def detectorMap : LinearMap.ker d →ₗ[ℚ] (H →ₗ[ℚ] ℚ) where
  toFun := detectorAt d embed Q hsurj hboundary
  map_add' z w := by
    ext h
    obtain ⟨φ, rfl⟩ := hsurj h
    simp [detectorAt_read]
  map_smul' a z := by
    ext h
    obtain ⟨φ, rfl⟩ := hsurj h
    simp [detectorAt_read]

include hsurj hboundary in
/-- Once vanishing on every genuine cycle implies coboundary, any
rational detector of a finite-dimensional cohomology group is represented
by ONE chain cycle. No choice of a Hodge or algebraic representative
and no nonzero incidence with subvarieties is claimed. -/
theorem every_detector_has_cycle [FiniteDimensional ℚ H]
    (hclosed : ∀ φ : W, (∀ z : LinearMap.ker d, embed φ z = 0) → Q φ = 0)
    (q : H →ₗ[ℚ] ℚ) :
    ∃ z : LinearMap.ker d, ∀ φ : W, q (Q φ) = embed φ z := by
  let E := detectorMap d embed Q hsurj hboundary
  have hs : Submodule.span ℚ (Set.range E) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro h hh
    obtain ⟨φ, rfl⟩ := hsurj h
    by_contra hn
    apply hh
    apply hclosed
    intro z
    by_contra hz
    exact hn ⟨E z, ⟨z,rfl⟩, by simpa [E,detectorMap,detectorAt_read] using hz⟩
  have htop : LinearMap.range E = ⊤ := by
    change Submodule.span ℚ ((LinearMap.range E : Submodule ℚ (H →ₗ[ℚ] ℚ)) : Set (H →ₗ[ℚ] ℚ)) = ⊤ at hs
    simpa only [Submodule.span_eq] using hs
  obtain ⟨z,hz⟩ := LinearMap.range_eq_top.mp htop q
  refine ⟨z,?_⟩
  intro φ
  have he := congrArg (fun r : H →ₗ[ℚ] ℚ => r (Q φ)) hz
  simpa [E,detectorMap,detectorAt_read] using he.symm

#print axioms factor_through_boundary
#print axioms detectorAt_read
#print axioms every_detector_has_cycle
end GSTNativeDetectorCyclePairing
