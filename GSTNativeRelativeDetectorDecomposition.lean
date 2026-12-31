import GSTNativeFiniteChainCalibration
noncomputable section
namespace GSTNativeRelativeDetectorDecomposition
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration
open scoped BigOperators

/-- Actual rational chain inclusion of the complement of a support. -/
def complementChain (X : TopCat) (W : Set X) (n : ℕ) :
    (singularChainsOf (TopCat.of ↥Wᶜ)).X n ⟶ (singularChainsOf X).X n :=
  (((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map
    (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)).f n

/-- A genuine supported cocycle only needs calibration on a finite
collection of normal disks, not on all simplices of the detector.
The remainder is an actual complement chain and actual incoming boundary.
Construction of the oriented disks and supported class is separate. -/
theorem relative_detector_sum (X : TopCat) (W : Set X) (n : ℕ)
    (q : singularCohomologyOf X n →ₗ[ℚ] ℚ)
    (z : cycles X n)
    (hdet : ∀ ψ : cocycles X n, q (classOfCocycle X n ψ) = ψ.val.hom z)
    (φ : cocycles X n) (α : singularCohomologyOf X n)
    (hclass : classOfCocycle X n φ = α)
    (hzero : ∀ a, φ.val.hom (complementChain X W n a) = 0)
    {I : Type*} (S : Finset I) (disk : I → (singularChainsOf X).X n)
    (w : I → ℚ) (sign : I → ℤ)
    (hlocal : ∀ i∈S, φ.val.hom (disk i) = (sign i : ℚ))
    (η : (singularChainsOf (TopCat.of ↥Wᶜ)).X n)
    (b : (singularChainsOf X).X (n+1))
    (hrelative : z.val = (∑ i∈S,w i • disk i) +
        complementChain X W n η + (singularChainsOf X).d (n+1) n b) :
    q α = ∑ i∈S, w i * (sign i : ℚ) := by
  rw [← hclass,hdet,hrelative,map_add,map_add,hzero,cocycle_boundary_vanishes,add_zero,add_zero,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,hlocal i hi]
  rfl

#print axioms relative_detector_sum
end GSTNativeRelativeDetectorDecomposition
