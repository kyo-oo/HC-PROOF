import GSTNativeNormalizedDiskExistence
import GSTNativeNormalClassUniqueness

/-! A canonical actual singular class from native geometry receipts alone.
The weights are fixed before a Hodge detector is chosen. Existence and
uniqueness both concern the actual topology, not a formal class label. -/
noncomputable section
namespace GSTNativeCanonicalDiskClass
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeRelativeDetectorDecomposition
open GSTNativeNormalizedDiskExistence GSTNativeNormalClassUniqueness
open scoped BigOperators

variable {I : Type*}

/-- Real support and disk normalization are sufficient to define one
canonical absolute class, independent of the choice of cocycle. -/
theorem canonical_disk_class (X : TopCat) (W : Set X) (n : ℕ)
    (disk : I → (singularChainsOf X).X n) (wt : I → ℚ)
    (hrel : ∀ a : I →₀ ℚ,
      Finsupp.linearCombination ℚ disk a ∈
        LinearMap.range (complementChain X W n).hom ⊔
        LinearMap.range ((singularChainsOf X).d (n+1) n).hom →
        Finsupp.linearCombination ℚ wt a = 0)
    (hdecomp : ∀ z : cycles X n,
      ∃ S : Finset I, ∃ w : I → ℚ,
      ∃ η : (singularChainsOf (TopCat.of ↥Wᶜ)).X n,
      ∃ b : (singularChainsOf X).X (n+1),
        z.val = (∑ i ∈ S, w i • disk i) +
          complementChain X W n η + (singularChainsOf X).d (n+1) n b) :
    ∃ φ : cocycles X n,
      (∀ a, φ.val.hom (complementChain X W n a) = 0) ∧
      (∀ i, φ.val.hom (disk i) = wt i) ∧
      ∀ ψ : cocycles X n,
        (∀ a, ψ.val.hom (complementChain X W n a) = 0) →
        (∀ i, ψ.val.hom (disk i) = wt i) →
        classOfCocycle X n φ = classOfCocycle X n ψ := by
  obtain ⟨φ,hφ,hwt⟩ := normalized_disk_exists X W n disk wt hrel
  refine ⟨φ,hφ,hwt,?_⟩
  intro ψ hψ hwtψ
  exact normal_class_unique X W n disk φ ψ hφ hψ
    (fun i => (hwt i).trans (hwtψ i).symm) hdecomp

#print axioms canonical_disk_class
end GSTNativeCanonicalDiskClass
