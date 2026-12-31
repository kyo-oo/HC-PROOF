import GSTNativeActualCapPairing
import GSTNativeActualCapHomologyNaturality
import GSTNativeSharedSeamRead

/-! Actual singular cohomology pullback and cap naturality on both
true quotient classes. This is a genuine topological pairing, not
a named Gysin/correspondence assumption or Hodge-type assertion. -/
noncomputable section
namespace GSTNativeActualCapClassNaturality
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeFixedActualSeamRead
open GSTNativeSharedSeamRead GSTNativeActualCapPairing GSTNativeActualCapHomologyNaturality

def pullCocycles {X Y:TopCat} (f:X⟶Y) (r:ℕ) :
    cocycles Y r→ₗ[ℚ]cocycles X r where
  toFun := pullCocycle f r
  map_add' β γ := by
    apply Subtype.ext
    apply ModuleCat.hom_injective
    ext c
    change cochainRead X r (pullCocycle f r (β+γ)) c =
      cochainRead X r (pullCocycle f r β+pullCocycle f r γ) c
    rw [map_add,LinearMap.add_apply,pull_read,pull_read,pull_read,map_add,LinearMap.add_apply]
  map_smul' q β := by
    apply Subtype.ext
    apply ModuleCat.hom_injective
    ext c
    change cochainRead X r (pullCocycle f r (q • β)) c =
      cochainRead X r (q • pullCocycle f r β) c
    rw [map_smul,LinearMap.smul_apply,pull_read,pull_read,map_smul,LinearMap.smul_apply]

theorem pull_class_zero {X Y:TopCat} (f:X⟶Y) (r:ℕ) (β:cocycles Y r)
    (h:classOfCocycle Y r β=0) :
    classOfCocycle X r (pullCocycle f r β)=0 := by
  apply closed_blind_is_boundary
  intro z
  rw [pull_read]
  exact boundary_blind Y r β h (pushCycle f r z)

def pullCohomology {X Y:TopCat} (f:X⟶Y) (r:ℕ) :
    singularCohomologyOf Y r→ₗ[ℚ]singularCohomologyOf X r :=
  ((LinearMap.ker (classOfCocycle Y r)).liftQ
    ((classOfCocycle X r).comp (pullCocycles f r))
    (fun β hβ=>pull_class_zero f r β hβ)).comp
    ((classOfCocycle Y r).quotKerEquivOfSurjective (classOfCocycle_surj Y r)).symm.toLinearMap

theorem pullCohomology_of_cocycle {X Y:TopCat} (f:X⟶Y) (r:ℕ) (β:cocycles Y r) :
    pullCohomology f r (classOfCocycle Y r β)=classOfCocycle X r (pullCocycle f r β) := by
  change ((LinearMap.ker (classOfCocycle Y r)).liftQ
      ((classOfCocycle X r).comp (pullCocycles f r)) (fun η hη => pull_class_zero f r η hη))
      (((classOfCocycle Y r).quotKerEquivOfSurjective (classOfCocycle_surj Y r)).symm (classOfCocycle Y r β))=_
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

theorem actualCapPairing_natural {X Y:TopCat} (f:X⟶Y) (k r:ℕ) (α:singularCohomologyOf Y r) :
    (actualCapPairing Y k r α).comp (pushHomology f (k+r)) =
      (pushHomology f k).comp (actualCapPairing X k r (pullCohomology f r α)) := by
  obtain ⟨β,rfl⟩:=classOfCocycle_surj Y r α
  rw [actualCapPairing_of_cocycle,pullCohomology_of_cocycle,actualCapPairing_of_cocycle]
  exact capHomology_natural f k r β

#print axioms pull_class_zero
#print axioms pullCohomology_of_cocycle
#print axioms actualCapPairing_natural
end GSTNativeActualCapClassNaturality
