import GSTNativeRelativeDetectorDecomposition
noncomputable section
namespace GSTNativeNormalClassUniqueness
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration GSTNativeRelativeDetectorDecomposition
open scoped BigOperators
variable {I : Type*}
/-- Independently fixed unit disk evaluations determine the actual class
when genuine relative-chain decompositions are available for all cycles. -/
theorem normal_class_unique (X : TopCat) (W : Set X) (n : ℕ)
    (disk : I → (singularChainsOf X).X n)
    (φ ψ : cocycles X n)
    (hφ : ∀ a, φ.val.hom (complementChain X W n a) = 0)
    (hψ : ∀ a, ψ.val.hom (complementChain X W n a) = 0)
    (hdisk : ∀ i, φ.val.hom (disk i) = ψ.val.hom (disk i))
    (hdecomp : ∀ z : cycles X n,
      ∃ S : Finset I, ∃ w : I → ℚ,
      ∃ η : (singularChainsOf (TopCat.of ↥Wᶜ)).X n,
      ∃ b : (singularChainsOf X).X (n+1),
        z.val = (∑ i ∈ S, w i • disk i) +
          complementChain X W n η + (singularChainsOf X).d (n+1) n b) :
    classOfCocycle X n φ = classOfCocycle X n ψ := by
  have hh : ∀ z : cycles X n, φ.val.hom z = ψ.val.hom z := by
    intro z
    obtain ⟨S,w,η,b,hz⟩ := hdecomp z
    change φ.val.hom z.val = ψ.val.hom z.val
    rw [hz,map_add,map_add,hφ,cocycle_boundary_vanishes,add_zero,add_zero,
       map_add,map_add,hψ,cocycle_boundary_vanishes,add_zero,add_zero,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,map_smul,hdisk]
  have he := closed_blind_is_boundary X n (φ-ψ) (fun z => by
    rw [map_sub,LinearMap.sub_apply,cochainRead_apply,cochainRead_apply,hh z,sub_self])
  rw [map_sub] at he
  exact sub_eq_zero.mp he
#print axioms normal_class_unique
end GSTNativeNormalClassUniqueness
