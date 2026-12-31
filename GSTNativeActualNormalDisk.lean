import GSTNativeActualSupportedInclusion
import GSTNativeNormalDiskChain

/-! Native relative disk cochain on real singular chains of the original
normal chart. The sphere cocycle is supplied by its genuine measured
homology, not by the desired Hodge class. -/
noncomputable section
namespace GSTNativeActualNormalDisk
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeRelativeDetectorDecomposition GSTNativeActualSupportedInclusion

theorem actual_disk_functional (X : TopCat) (W : Set X) (n : ℕ)
    (χ : Ch (TopCat.of ↥Wᶜ) n →ₗ[ℚ] ℚ)
    (hχ : ∀ c : Ch (TopCat.of ↥Wᶜ) (n+1),
      χ ((singularChainsOf (TopCat.of ↥Wᶜ)).d (n+1) n c)=0)
    (s : Ch (TopCat.of ↥Wᶜ) n) (δ : Ch X (n+1))
    (hδ : (singularChainsOf X).d (n+1) n δ = complementChain X W n s)
    (hs : χ s=1) :
    ∃ φ : Ch X (n+1) →ₗ[ℚ] ℚ,
      (∀ b : Ch X (n+2),φ ((singularChainsOf X).d (n+2) (n+1) b)=0) ∧
      (∀ c : Ch (TopCat.of ↥Wᶜ) (n+1),φ (complementChain X W (n+1) c)=0) ∧
      φ δ=1 ∧
      ∀ c : Ch X (n+1), ∀ u : Ch (TopCat.of ↥Wᶜ) n,
        (singularChainsOf X).d (n+1) n c = complementChain X W n u → φ c=χ u := by
  let i := (complementChain X W n).hom
  let j := (complementChain X W (n+1)).hom
  let d := ((singularChainsOf X).d (n+1) n).hom
  let b := ((singularChainsOf X).d (n+2) (n+1)).hom
  let t := ((singularChainsOf (TopCat.of ↥Wᶜ)).d (n+1) n).hom
  have hi := complement_injective X W n
  have hdb : d.comp b=0 := by
    ext c
    exact congrArg (fun f : Ch X (n+2) ⟶ Ch X n => f.hom c)
      ((singularChainsOf X).d_comp_d (n+2) (n+1) n)
  have hdj : d.comp j=i.comp t := by
    ext c
    exact complement_boundary X W n c
  have hχ' : χ.comp t=0 := by ext c; exact hχ c
  obtain ⟨φ,hφ,hφj,hφδ,hread⟩ := GSTNativeNormalDiskChain.disk_cocycle i j d b t hi hdb hdj χ hχ' s δ hδ hs
  exact ⟨φ,fun c => LinearMap.congr_fun hφ c,fun c => LinearMap.congr_fun hφj c,hφδ,hread⟩

/- Actual closed and supported cochains with independent sphere
normalization define a genuine singular cocycle, not a formal read. -/
set_option backward.isDefEq.respectTransparency false in
theorem actual_disk_cocycle (X : TopCat) (W : Set X) (n : ℕ)
    (χ : Ch (TopCat.of ↥Wᶜ) n →ₗ[ℚ] ℚ)
    (hχ : ∀ c : Ch (TopCat.of ↥Wᶜ) (n+1),
      χ ((singularChainsOf (TopCat.of ↥Wᶜ)).d (n+1) n c)=0)
    (s : Ch (TopCat.of ↥Wᶜ) n) (δ : Ch X (n+1))
    (hδ : (singularChainsOf X).d (n+1) n δ = complementChain X W n s)
    (hs : χ s=1) :
    ∃ φ : cocycles X (n+1),
      (∀ c : Ch (TopCat.of ↥Wᶜ) (n+1),φ.val.hom (complementChain X W (n+1) c)=0) ∧
      φ.val.hom δ=1 := by
  obtain ⟨ψ,hψ,hW,hunit,_⟩ := actual_disk_functional X W n χ hχ s δ hδ hs
  let φ := wrapCochain X (n+1) ψ
  have hc : φ ∈ cocycles X (n+1) := by
    change ModuleCat.Hom.hom ((dualShortComplex X (n+1)).g) φ=0
    change (singularCochainsOf X).d (n+1) ((ComplexShape.up ℕ).next (n+1)) φ=0
    rw [CochainComplex.next ℕ (n+1)]
    apply ModuleCat.hom_injective
    ext z
    change ModuleCat.Hom.hom ((singularCochainsOf X).d (n+1) (n+2) φ) z=0
    exact (dual_eval X (n+1) (n+2) φ z).trans (hψ z)
  exact ⟨⟨φ,hc⟩,hW,hunit⟩
#print axioms actual_disk_functional
#print axioms actual_disk_cocycle
end GSTNativeActualNormalDisk
