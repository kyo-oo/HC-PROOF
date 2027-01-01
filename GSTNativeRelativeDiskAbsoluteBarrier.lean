import GSTNativeRelativeDetectorDecomposition
noncomputable section
namespace GSTNativeRelativeDiskAbsoluteBarrier
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeRelativeDetectorDecomposition
/-- A relative unit disk witness obtained purely by a read of its
actual boundary in the complement has ZERO absolute class. The
receipt is satisfied by the connecting cochain construction, not
by every normalized local class. -/
theorem boundary_disk_absolute_zero (X : TopCat) (W : Set X) (n : ℕ)
    (φ : cocycles X (n+1))
    (χ : (singularChainsOf (TopCat.of ↥Wᶜ)).X n →ₗ[ℚ] ℚ)
    (hread : ∀ c : (singularChainsOf X).X (n+1),
      ∀ u : (singularChainsOf (TopCat.of ↥Wᶜ)).X n,
      (singularChainsOf X).d (n+1) n c = complementChain X W n u →
      cochainRead X (n+1) φ c = χ u) :
    classOfCocycle X (n+1) φ = 0 := by
  apply closed_blind_is_boundary
  intro z
  have hz := z.property
  change (singularChainsOf X).d (n+1) ((ComplexShape.up ℕ).prev (n+1)) z.val = 0 at hz
  rw [CochainComplex.prev_nat_succ] at hz
  have hu : (singularChainsOf X).d (n+1) n z.val = complementChain X W n 0 := by
    rw [hz,map_zero]
  rw [hread z.val 0 hu,map_zero]
#print axioms boundary_disk_absolute_zero
end GSTNativeRelativeDiskAbsoluteBarrier
