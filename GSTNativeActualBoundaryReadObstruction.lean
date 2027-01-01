import GSTNativeSharedSeamRead
import GSTNativeUniformFacePrism
import GSTNativeUniformBoundaryHit
import GSTNativeFiniteChainCalibration

/-! Literal singular-cycle proof of a boundary nonextension receipt.
The sphere unit read and actual contractible-ball filling are independent
geometric inputs. This does not rely on a global Hodge theorem. -/
noncomputable section
namespace GSTNativeActualBoundaryReadObstruction
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeActualCapNaturality GSTNativeFiniteChainCalibration
open GSTNativeFixedActualSeamRead GSTNativeSharedSeamRead

abbrev Ch (X:TopCat.{0}) (n:ℕ):=(singularChainsOf X).X n

set_option backward.isDefEq.respectTransparency false in
theorem genuine_homotopy_cycle_boundary {Y X:TopCat.{0}} (n:ℕ)
    (f g:Y⟶X) (H:ContinuousMap.Homotopy f.hom g.hom)
    (z:Ch Y (n+1)) (hz:(singularChainsOf Y).d (n+1) n z=0) :
    ∃ B:Ch X (n+2),(singularChainsOf X).d (n+2) (n+1) B =
      push f (n+1) z-push g (n+1) z := by
  let P:=SphereOddDegree.singularChainHomotopyOfHomotopyModule ℚ (ModuleCat.of ℚ ℚ)
    (f:=f) (g:=g) H
  let hlow : Ch Y n→ₗ[ℚ] Ch X (n+1) := (P.hom n (n+1)).hom
  let htop : Ch Y (n+1)→ₗ[ℚ] Ch X (n+2) := (P.hom (n+1) (n+2)).hom
  have hh:=P.comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at hh
  have he:=congrArg (fun f=>f.hom z) hh
  change push f (n+1) z = hlow ((singularChainsOf Y).d (n+1) n z) +
    (singularChainsOf X).d (n+2) (n+1) (htop z) + push g (n+1) z at he
  rw [hz,map_zero,zero_add] at he
  exact ⟨htop z,by rw [he,add_sub_cancel_right]⟩

/-- An independently nonzero actual boundary read obstructs a true
extension into a chamber where every positive-degree cycle fills. -/
theorem no_extension_of_actual_boundary_read {A B S:TopCat.{0}} (n:ℕ)
    (i:A⟶B) (f:A⟶S) (z:Ch A (n+1))
    (hz:(singularChainsOf A).d (n+1) n z=0)
    (φ:cocycles S (n+1))
    (hread:cochainRead S (n+1) φ (push f (n+1) z)≠0)
    (hfill:∀ b:Ch B (n+1),(singularChainsOf B).d (n+1) n b=0→
      ∃ w:Ch B (n+2),(singularChainsOf B).d (n+2) (n+1) w=b) :
    ∀ F:B⟶S,¬ Nonempty (ContinuousMap.Homotopy f.hom (i≫F).hom) := by
  intro F h
  obtain ⟨H⟩:=h
  have hclosed:(singularChainsOf B).d (n+1) n (push i (n+1) z)=0:=by
    rw [←push_boundary i,hz,map_zero]
  obtain ⟨w,hw⟩:=hfill _ hclosed
  obtain ⟨v,hv⟩:=genuine_homotopy_cycle_boundary n f (i≫F) H z hz
  have hF:cochainRead S (n+1) φ (push (i≫F) (n+1) z)=0:=by
    rw [push_comp,←hw, push_boundary F]
    exact cocycle_boundary_vanishes S (n+1) φ (push F (n+2) w)
  have h0:=cocycle_boundary_vanishes S (n+1) φ v
  change cochainRead S (n+1) φ ((singularChainsOf S).d (n+2) (n+1) v)=0 at h0
  rw [hv,map_sub,hF,sub_zero] at h0
  exact hread h0

#print axioms genuine_homotopy_cycle_boundary
#print axioms no_extension_of_actual_boundary_read
end GSTNativeActualBoundaryReadObstruction
