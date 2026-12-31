import GSTNativeActualCapHomology
import GSTNativeSharedSeamRead
import GSTNativeActualCapNaturality

/-! Actual cap naturality on genuine homology quotient, using push of
literal singular cycles and the pullback of an actual cocycle. This is
the physical source-side transport, not an assumed Gysin map. -/
noncomputable section
namespace GSTNativeActualCapHomologyNaturality
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeActualCapPort
open GSTNativeActualCapDifferential GSTNativeActualCapCycleMap
open GSTNativeActualCapHomology GSTNativeFixedActualSeamRead GSTNativeSharedSeamRead
open GSTNativeActualCapNaturality

def pushCycles {X Y:TopCat} (f:X⟶Y) (n:ℕ) :
    cycles X n→ₗ[ℚ]cycles Y n where
  toFun:=pushCycle f n
  map_add' x y:=by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' q x:=by
    apply Subtype.ext
    exact map_smul _ _ _

theorem pushCycles_bound {X Y:TopCat} (f:X⟶Y) (n:ℕ) :
    boundCycles X n ≤ (boundCycles Y n).comap (pushCycles f n) := by
  intro z hz
  obtain ⟨w,hw⟩ := (boundCycles_iff X n z).mp hz
  apply (boundCycles_iff Y n (pushCycles f n z)).mpr
  change push f n z.val ∈ LinearMap.range ((singularChainsOf Y).d (n+1) n).hom
  rw [←hw,push_boundary]
  exact LinearMap.mem_range_self _ _

def pushHomology {X Y:TopCat} (f:X⟶Y) (n:ℕ) :
    actualHomology X n→ₗ[ℚ]actualHomology Y n :=
  (boundCycles X n).liftQ ((boundCycles Y n).mkQ.comp (pushCycles f n))
    (fun _ hz=>(Submodule.Quotient.mk_eq_zero _).mpr (pushCycles_bound f n hz))

theorem pushHomology_mk {X Y:TopCat} (f:X⟶Y) (n:ℕ) (z:cycles X n) :
    pushHomology f n ((boundCycles X n).mkQ z) =
      (boundCycles Y n).mkQ (pushCycles f n z) := rfl

theorem capCycles_natural {X Y:TopCat} (f:X⟶Y) (k r:ℕ)
    (β:cocycles Y r) (z:cycles X (k+r)) :
    capCycles Y k r β (pushCycles f (k+r) z) =
      pushCycles f k (capCycles X k r (pullCocycle f r β) z) := by
  apply Subtype.ext
  change capGen Y (k+r) k r le_rfl (cochainRead Y r β) (push f (k+r) z.val) =
    push f k (capGen X (k+r) k r le_rfl (cochainRead X r (pullCocycle f r β)) z.val)
  rw [capGen_eq_capPort,capGen_eq_capPort]
  have hread : cochainRead X r (pullCocycle f r β) =
      (cochainRead Y r β).comp (push f r).hom := by
    apply LinearMap.ext
    intro c
    exact pull_read f r β c
  rw [hread]
  exact cap_push_natural f k r (cochainRead Y r β) z.val

theorem capHomology_natural {X Y:TopCat} (f:X⟶Y) (k r:ℕ) (β:cocycles Y r) :
    (capHomology Y k r β).comp (pushHomology f (k+r)) =
      (pushHomology f k).comp (capHomology X k r (pullCocycle f r β)) := by
  apply LinearMap.ext
  intro u
  obtain ⟨z,rfl⟩ := (boundCycles X (k+r)).mkQ_surjective u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,pushHomology_mk,capHomology_mk,
    capHomology_mk,pushHomology_mk,capCycles_natural]

#print axioms pushHomology
#print axioms capCycles_natural
#print axioms capHomology_natural
end GSTNativeActualCapHomologyNaturality
