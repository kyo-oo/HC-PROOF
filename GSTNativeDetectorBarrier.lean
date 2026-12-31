import GSTNativeRelativeDetectorDecomposition
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Actual detector-side complement obstruction, expressed in the
owner's genuine singular chains. A supported cocycle with unit read
exists exactly when the actual detector has no complement/boundary
decomposition. No assumption on which atom sees the target. -/
noncomputable section
namespace GSTNativeDetectorBarrier
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition GSTNativeFiniteChainCalibration

abbrev Ch (X:TopCat) (n:ℕ) := (singularChainsOf X).X n
def obstructionSpace (X:TopCat) (W:Set X) (n:ℕ) : Submodule ℚ (Ch X n) :=
  LinearMap.range (complementChain X W n).hom ⊔
  LinearMap.range ((singularChainsOf X).d (n+1) n).hom

/-- Extract a unit read on one actual residual coset. -/
theorem unit_quotient_read {M:Type*} [AddCommGroup M] [Module ℚ M]
    (W:Submodule ℚ M) (x:M) (hx:x∉W) :
    ∃ l:M→ₗ[ℚ]ℚ,(∀ w∈W,l w=0) ∧ l x=1 := by
  let Q := M ⧸ W
  let z : Q := Submodule.Quotient.mk x
  have hz : z ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  let b := Module.Free.chooseBasis ℚ Q
  have hr : b.repr z ≠ 0 := fun h => hz (b.repr.injective (by simpa using h))
  have hs : (b.repr z).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
  let i := hs.choose
  have hi : (b.repr z) i ≠ 0 := Finsupp.mem_support_iff.mp hs.choose_spec
  let coord : Q →ₗ[ℚ] ℚ := (Finsupp.lapply i).comp b.repr.toLinearMap
  let q : M →ₗ[ℚ] ℚ := coord.comp (Submodule.mkQ W)
  have hqx : q x ≠ 0 := by
    change coord z ≠ 0
    simpa [coord,z,i] using hi
  refine ⟨(q x)⁻¹ • q,?_,?_⟩
  · intro w hw
    have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    have hwq : q w = 0 := by
      change coord (W.mkQ w)=0
      rw [h0,map_zero]
    simp [hwq]
  · change (q x)⁻¹ * q x = 1
    exact inv_mul_cancel₀ hqx

theorem supported_unit_read_iff (X:TopCat) (W:Set X) (n:ℕ) (z:cycles X n) :
    (∃ φ:cocycles X n,
      (∀ a,cochainRead X n φ (complementChain X W n a)=0) ∧ cochainRead X n φ z.val=1) ↔
      z.val∉obstructionSpace X W n := by
  constructor
  · rintro ⟨φ,hW,hz⟩ hb
    have hA : LinearMap.range (complementChain X W n).hom ≤ LinearMap.ker (cochainRead X n φ) := by
      rintro _ ⟨a,rfl⟩
      exact LinearMap.mem_ker.mpr (hW a)
    have hB : LinearMap.range ((singularChainsOf X).d (n+1) n).hom ≤ LinearMap.ker (cochainRead X n φ) := by
      rintro _ ⟨a,rfl⟩
      exact LinearMap.mem_ker.mpr (cocycle_boundary_vanishes X n φ a)
    have hh : obstructionSpace X W n ≤ LinearMap.ker (cochainRead X n φ) := sup_le hA hB
    exact one_ne_zero (hz.symm.trans (LinearMap.mem_ker.mp (hh hb)))
  · intro h
    obtain ⟨l,hl,hz⟩:=unit_quotient_read (obstructionSpace X W n) z.val h
    let F:=wrapCochain X n l
    have hc : F ∈ cocycles X n := by
      change ModuleCat.Hom.hom ((dualShortComplex X n).g) F=0
      change (singularCochainsOf X).d n ((ComplexShape.up ℕ).next n) F=0
      rw [CochainComplex.next ℕ n]
      apply ModuleCat.hom_injective
      ext a
      rw [dual_eval X n (n+1)]
      change l ((singularChainsOf X).d (n+1) n a)=0
      exact hl _ (show ((singularChainsOf X).d (n+1) n a)∈obstructionSpace X W n from
        (show LinearMap.range ((singularChainsOf X).d (n+1) n).hom≤obstructionSpace X W n from le_sup_right) ⟨a,rfl⟩)
    let φ:cocycles X n:=⟨F,hc⟩
    refine ⟨φ,?_,hz⟩
    intro a
    change l (complementChain X W n a)=0
    exact hl _ ((show LinearMap.range (complementChain X W n).hom≤obstructionSpace X W n from le_sup_left) ⟨a,rfl⟩)

#print axioms unit_quotient_read
#print axioms supported_unit_read_iff
end GSTNativeDetectorBarrier
