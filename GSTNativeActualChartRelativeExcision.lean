import GSTNativeRelativeSmallChainExcisionCore
import GSTNativeActualComplementIntersection
import GSTNativeIteratedSubdivisionNaturality

/-! Actual chart chain-range specialization. The naturality receipts are
proved for the very same singular set inclusion, not an abstract substitute. -/
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualComplementIntersection GSTNativeIteratedSubdivisionNaturality
noncomputable section
namespace GSTNativeActualChartRelativeExcision

abbrev Ch (X : TopCat.{0}) (n : ℕ) := (singularChainsOf X).X n

abbrev UChain (X : TopCat.{0}) (W : Set X) (n : ℕ) :
    Submodule ℚ (Ch X n) := LinearMap.range (complementChain X W n).hom

theorem subdiv_preserves (X : TopCat.{0}) (W : Set X) (m n : ℕ)
    (c : Ch X n) (hc : c ∈ UChain X W n) :
    barycentricSubdivisionIterLinearMap ℚ X m n c ∈ UChain X W n := by
  obtain ⟨a, rfl⟩ := hc
  refine ⟨barycentricSubdivisionIterLinearMap ℚ (TopCat.of ↥Wᶜ) m n a, ?_⟩
  exact sdIter_nat ℚ (incl X Wᶜ) m n a

theorem prism_preserves (X : TopCat.{0}) (W : Set X) (m n : ℕ)
    (c : Ch X n) (hc : c ∈ UChain X W n) :
    barycentricSubdivisionIterHomotopyLinearMap ℚ X m n c ∈ UChain X W (n+1) := by
  obtain ⟨a, rfl⟩ := hc
  refine ⟨barycentricSubdivisionIterHomotopyLinearMap ℚ (TopCat.of ↥Wᶜ) m n a, ?_⟩
  exact HIter_nat ℚ (incl X Wᶜ) m n a

theorem prism_preserves_small (X : TopCat.{0}) (W T : Set X) (m n : ℕ)
    (c : Ch X n) (hc : c ∈ UChain X W n ⊔ UChain X T n) :
    barycentricSubdivisionIterHomotopyLinearMap ℚ X m n c ∈
      UChain X W (n+1) ⊔ UChain X T (n+1) := by
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hc
  let H : Ch X n →ₗ[ℚ] Ch X (n+1) := barycentricSubdivisionIterHomotopyLinearMap ℚ X m n
  change H c ∈ UChain X W (n+1) ⊔ UChain X T (n+1)
  refine Submodule.mem_sup.mpr ⟨H a,prism_preserves X W m n a ha,
    H b,prism_preserves X T m n b hb,?_⟩
  rw [←map_add,hab]

/-- For the point complement T={x}, relative chart carriers are the actual
chains in the punctured chart U\{x}. -/
theorem punctured_chart_intersection (X : TopCat.{0}) (U : Set X)
    (x : X) (n : ℕ) :
    UChain X Uᶜ n ⊓ UChain X {x} n = UChain X (Uᶜ ∪ {x}) n :=
  actual_complement_range_inf X n Uᶜ {x}

/-- No replacing the punctured chart by an arbitrary submodule is allowed. -/
theorem chart_filling_actual
    (X : TopCat.{0}) (W T : Set X) (n : ℕ)
    (b : Ch X (n+1) →ₗ[ℚ] Ch X n)
    (hW : ∀ z ∈ UChain X W (n+1), b z ∈ UChain X W n)
    (hT : ∀ z ∈ UChain X T (n+1), b z ∈ UChain X T n)
    (c : Ch X n) (hc : c ∈ UChain X W n)
    (y : Ch X (n+1)) (hy : y ∈ UChain X W (n+1) ⊔ UChain X T (n+1))
    (v : Ch X n) (hv : v ∈ UChain X T n) (he : c = b y + v) :
    ∃ t ∈ UChain X W (n+1), ∃ w ∈ UChain X (W ∪ T) n, c = b t + w := by
  have h := GSTNativeRelativeSmallChainExcisionCore.chart_filling
    b (UChain X W n) (UChain X T n) (UChain X W (n+1)) (UChain X T (n+1))
    hW hT c hc y hy v hv he
  change (∃ t ∈ UChain X W (n+1), ∃ w ∈
    LinearMap.range (complementChain X W n).hom ⊓
    LinearMap.range (complementChain X T n).hom, c = b t + w) at h
  rw [actual_complement_range_inf] at h
  exact h

#print axioms subdiv_preserves
#print axioms prism_preserves_small
#print axioms chart_filling_actual
end GSTNativeActualChartRelativeExcision
