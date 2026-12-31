import GSTNativeRelativeDetectorDecomposition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
noncomputable section
namespace GSTNativeNormalizedDiskExistence
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration GSTNativeRelativeDetectorDecomposition GSTNativeDetectorCyclePairing
/-- Sufficient exact geometric consistency test: finite true disk relations
modulo the actual complement and boundary must preserve the independently
calibrated weights. Constructs the supported cocycle without a desired q. -/
theorem normalized_disk_exists {I : Type*}
    (X : TopCat) (W : Set X) (n : ℕ)
    (disk : I → (singularChainsOf X).X n) (wt : I → ℚ)
    (h : ∀ a : I →₀ ℚ,
      Finsupp.linearCombination ℚ disk a ∈
        LinearMap.range (complementChain X W n).hom ⊔
        LinearMap.range ((singularChainsOf X).d (n+1) n).hom →
        Finsupp.linearCombination ℚ wt a = 0) :
    ∃ φ : cocycles X n,
      (∀ c, φ.val.hom (complementChain X W n c) = 0) ∧
        ∀ i, φ.val.hom (disk i) = wt i := by
  let K := LinearMap.range (complementChain X W n).hom ⊔
      LinearMap.range ((singularChainsOf X).d (n+1) n).hom
  let L := Finsupp.linearCombination ℚ disk
  let u := Finsupp.linearCombination ℚ wt
  let D := K.mkQ.comp L
  have hd : ∀ a ∈ LinearMap.ker D, u a = 0 := by
    intro a ha
    apply h
    exact (Submodule.Quotient.mk_eq_zero K).mp ha
  obtain ⟨g,hg⟩ := factor_through_boundary D u hd
  let ψ := g.comp K.mkQ
  have hz (c : (singularChainsOf X).X n) (hc : c ∈ K) : ψ c = 0 := by
    change g (K.mkQ c) = 0
    rw [show K.mkQ c=0 from (Submodule.Quotient.mk_eq_zero K).mpr hc, map_zero]
  let φ := wrapCochain X n ψ
  have hc : φ ∈ cocycles X n := by
    change ModuleCat.Hom.hom ((dualShortComplex X n).g) φ = 0
    change (singularCochainsOf X).d n ((ComplexShape.up ℕ).next n) φ = 0
    rw [CochainComplex.next ℕ n]
    apply ModuleCat.hom_injective
    ext z
    rw [dual_eval X n (n+1)]
    apply hz
    exact Submodule.mem_sup_right (LinearMap.mem_range_self _ z)
  refine ⟨⟨φ,hc⟩, ?_, ?_⟩
  · intro c
    apply hz
    exact Submodule.mem_sup_left (LinearMap.mem_range_self _ c)
  · intro i
    have hh := LinearMap.congr_fun hg (Finsupp.single i 1)
    change ψ (L (Finsupp.single i 1)) = u (Finsupp.single i 1) at hh
    change ψ (disk i) = wt i
    simpa [L,u] using hh
/-- Conversely every genuinely normalized supported cocycle certifies
all finite actual disk relations (not just one chosen detector). -/
theorem normalized_disk_relations {I : Type*}
    (X : TopCat) (W : Set X) (n : ℕ)
    (disk : I → (singularChainsOf X).X n) (wt : I → ℚ)
    (φ : cocycles X n)
    (hcomp : ∀ c, φ.val.hom (complementChain X W n c) = 0)
    (hnorm : ∀ i, φ.val.hom (disk i) = wt i) :
    ∀ a : I →₀ ℚ,
      Finsupp.linearCombination ℚ disk a ∈
        LinearMap.range (complementChain X W n).hom ⊔
        LinearMap.range ((singularChainsOf X).d (n+1) n).hom →
        Finsupp.linearCombination ℚ wt a = 0 := by
  intro a ha
  let K := LinearMap.range (complementChain X W n).hom ⊔
      LinearMap.range ((singularChainsOf X).d (n+1) n).hom
  let L := Finsupp.linearCombination ℚ disk
  let u := Finsupp.linearCombination ℚ wt
  have hzero : K ≤ LinearMap.ker φ.val.hom := by
    apply sup_le
    · rintro _ ⟨c,rfl⟩
      exact hcomp c
    · rintro _ ⟨b,rfl⟩
      exact cocycle_boundary_vanishes X n φ b
  have he : φ.val.hom.comp L = u := by
    apply Finsupp.lhom_ext
    intro i q
    simp [L,u,hnorm]
  exact (LinearMap.congr_fun he a).symm.trans (hzero ha)
#print axioms normalized_disk_relations
#print axioms normalized_disk_exists
end GSTNativeNormalizedDiskExistence
