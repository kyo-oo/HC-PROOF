import GSTNativeActualCapPairing
import GSTNativeActualCapHomologyNaturality
import GSTNativeActualCapCarrierLift

/-! Define native original-space transfer from the actual cap operation
and actual homology push. The input is an independently authenticated
fundamental-chain dual equivalence, not a presumed algebraic source
or arbitrary class map. Its geometric dual-flag proof must be paid
separately for the smooth original and carrier spaces. -/
noncomputable section
namespace GSTNativeActualCapGysin
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeActualCapHomology
open GSTNativeActualCapPairing GSTNativeActualCapHomologyNaturality
open GSTNativeActualCapCarrierLift GSTNativeActualComplementIntersection
open GSTNativeActualCapPort
open scoped BigOperators

structure FundamentalDual (X:TopCat) (k r:ℕ) where
  fundamental : actualHomology X (k+r)
  dual : singularCohomologyOf X r ≃ₗ[ℚ] actualHomology X k
  actual_cap : ∀ α, dual α=actualCapPairing X k r α fundamental

/-- Geometry-independent definition once both genuine dual-cap
comparisons have been supplied. This is actual homology transport. -/
def nativeTransfer {Y X:TopCat} (f:Y⟶X) (k s r:ℕ)
    (DY:FundamentalDual Y k s) (DX:FundamentalDual X k r) :
    singularCohomologyOf Y s→ₗ[ℚ]singularCohomologyOf X r :=
  DX.dual.symm.toLinearMap.comp ((pushHomology f k).comp DY.dual.toLinearMap)

theorem transfer_dual {Y X:TopCat} (f:Y⟶X) (k s r:ℕ)
    (DY:FundamentalDual Y k s) (DX:FundamentalDual X k r)
    (β:singularCohomologyOf Y s) :
    DX.dual (nativeTransfer f k s r DY DX β)=pushHomology f k (DY.dual β) := by
  change DX.dual (DX.dual.symm (pushHomology f k (DY.dual β)))=_
  exact DX.dual.apply_symm_apply _

theorem transfer_actual_cap {Y X:TopCat} (f:Y⟶X) (k s r:ℕ)
    (DY:FundamentalDual Y k s) (DX:FundamentalDual X k r)
    (β:singularCohomologyOf Y s) :
    actualCapPairing X k r (nativeTransfer f k s r DY DX β) DX.fundamental =
      pushHomology f k (actualCapPairing Y k s β DY.fundamental) := by
  rw [←DX.actual_cap,←DY.actual_cap,transfer_dual]

theorem native_source_carrier_lift {Y X:TopCat} (f:Y⟶X) (k s r:ℕ)
    (DY:FundamentalDual Y k s) (DX:FundamentalDual X k r)
    (q:singularCohomologyOf X r→ₗ[ℚ]ℚ) (α:singularCohomologyOf X r)
    (hα:q α≠0) (c:actualHomology Y k)
    (hc:pushHomology f k c=actualCapPairing X k r α DX.fundamental) :
    ∃ β:singularCohomologyOf Y s, nativeTransfer f k s r DY DX β=α ∧
      q (nativeTransfer f k s r DY DX β)≠0 := by
  refine ⟨DY.dual.symm c,?_ ,?_⟩
  · apply DX.dual.injective
    rw [transfer_dual,DY.dual.apply_symm_apply,hc,DX.actual_cap]
  · change q (DX.dual.symm (pushHomology f k (DY.dual (DY.dual.symm c))))≠0
    rw [DY.dual.apply_symm_apply,hc,←DX.actual_cap,DX.dual.symm_apply_apply]
    exact hα

/-- Literal finite retained-prefix receipt suffices to find a lower
carrier cohomology direction with exactly the same ambient class read,
once genuinely normalized dual-cap maps have been independently built. -/
theorem native_cap_prefix_source_lift (X:TopCat.{0}) (U:Set X) (k s r:ℕ)
    (DY:FundamentalDual (TopCat.of U) k s) (DX:FundamentalDual X k r)
    (q:singularCohomologyOf X r→ₗ[ℚ]ℚ)
    (β:cocycles X r) (z:cycles X (k+r)) (a:Simplex X (k+r)→₀ℚ)
    (hfund:(boundCycles X (k+r)).mkQ z=DX.fundamental)
    (hα:q (classOfCocycle X r β)≠0)
    (ha:z.val=∑ t∈a.support,a t • simplexChain X (k+r) t)
    (hs:∀ t∈a.support, cochainRead X r β (simplexChain X r (back X k r t))≠0 →
      front X k r t∈inCarrier X k U) :
    ∃ γ:singularCohomologyOf (TopCat.of U) s,
      nativeTransfer (incl X U) k s r DY DX γ=classOfCocycle X r β ∧
      q (nativeTransfer (incl X U) k s r DY DX γ)≠0 := by
  obtain ⟨c,hc⟩:=genuine_cap_homology_carrier_lift X U k r β z a ha hs
  apply native_source_carrier_lift (incl X U) k s r DY DX q _ hα c
  rwa [actualCapPairing_of_cocycle,←hfund]

/-- Independent canonical normal class is uniquely the class of the
actual class-push if the verified cap comparison identifies its
fundamental chain. It is not assumed to equal an arbitrary owner label. -/
theorem canonical_class_from_cap {Y X:TopCat} (f:Y⟶X) (k r:ℕ)
    (DX:FundamentalDual X k r) (c:actualHomology Y k)
    (θ:cocycles X r)
    (hcap:actualCapPairing X k r (classOfCocycle X r θ) DX.fundamental =
      pushHomology f k c) :
    classOfCocycle X r θ = DX.dual.symm (pushHomology f k c) := by
  apply DX.dual.injective
  rw [DX.actual_cap,DX.dual.apply_symm_apply,hcap]

#print axioms nativeTransfer
#print axioms native_cap_prefix_source_lift
#print axioms canonical_class_from_cap
end GSTNativeActualCapGysin
