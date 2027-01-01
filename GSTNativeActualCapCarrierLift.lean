import GSTNativeActualCapHomologyNaturality
import GSTNativeActualComplementIntersection

/-! Genuine retained-leg cap transfer to an actual carrier. If the
native simplex ports pay the literal support conditions, cap is a
push of a closed chain on the carrier, not just an ambient linear
combination. The carrier's existence and grade remain independent. -/
noncomputable section
namespace GSTNativeActualCapCarrierLift
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeActualCapPort
open GSTNativeActualCapDifferential GSTNativeActualCapHomology
open GSTNativeActualCapHomologyNaturality GSTNativeActualComplementIntersection
open GSTNativeActualCapNaturality GSTNativeFixedActualSeamRead
open scoped BigOperators

theorem pushS_incl_injective (X:TopCat.{0}) (U:Set X) (n:ℕ) :
    Function.Injective (pushS (incl X U) n) := by
  intro s t h
  apply ULift.ext
  apply TopCat.Hom.ext
  ext x
  have h' := congrArg (fun a : Simplex X n => simplexHom X n a x) h
  exact h'

theorem push_incl_injective (X:TopCat.{0}) (U:Set X) (n:ℕ) :
    Function.Injective (push (incl X U) n).hom := by
  intro a b hab
  let f:=incl X U
  let Y:=TopCat.of U
  have hc := LinearMap.congr_fun (push_coords f n) (coords Y n a)
  have hd := LinearMap.congr_fun (push_coords f n) (coords Y n b)
  change coords X n (push f n ((coords Y n).symm (coords Y n a))) =
    Finsupp.mapDomain (pushS f n) (coords Y n a) at hc
  change coords X n (push f n ((coords Y n).symm (coords Y n b))) =
    Finsupp.mapDomain (pushS f n) (coords Y n b) at hd
  rw [LinearEquiv.symm_apply_apply] at hc hd
  have he : coords X n (push f n a)=coords X n (push f n b) := congrArg (coords X n) hab
  apply (coords Y n).injective
  exact (Finsupp.mapDomain_injective (pushS_incl_injective X U n)) (hc.symm.trans (he.trans hd))

theorem lift_closed_from_carrier_range (X:TopCat.{0}) (U:Set X) (k:ℕ)
    (z:cycles X k) (hz:z.val∈LinearMap.range (push (incl X U) k).hom) :
    ∃ w:cycles (TopCat.of U) k, pushCycles (incl X U) k w=z := by
  obtain ⟨w,hw⟩:=hz
  let Y:=TopCat.of U
  let f:=incl X U
  have hclosed : (singularChainsOf Y).d k ((ComplexShape.up ℕ).prev k) w=0 := by
    apply push_incl_injective X U ((ComplexShape.up ℕ).prev k)
    have h:=(((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map f).comm k ((ComplexShape.up ℕ).prev k)
    have he:=congrArg (fun m=>m.hom w) h
    change (singularChainsOf X).d k ((ComplexShape.up ℕ).prev k) (push f k w)=
      push f ((ComplexShape.up ℕ).prev k) ((singularChainsOf Y).d k ((ComplexShape.up ℕ).prev k) w) at he
    change push f ((ComplexShape.up ℕ).prev k) ((singularChainsOf Y).d k ((ComplexShape.up ℕ).prev k) w)=
      push f ((ComplexShape.up ℕ).prev k) 0
    rw [←he,hw,map_zero]
    exact z.property
  refine ⟨⟨w,hclosed⟩,?_⟩
  exact Subtype.ext hw

theorem genuine_cap_carrier_lift (X:TopCat.{0}) (U:Set X) (k r:ℕ)
    (β:cocycles X r) (z:cycles X (k+r)) (a:Simplex X (k+r)→₀ℚ)
    (ha:z.val=∑ s∈a.support,a s • simplexChain X (k+r) s)
    (h:∀ s∈a.support, cochainRead X r β (simplexChain X r (back X k r s))≠0 →
        front X k r s ∈ inCarrier X k U) :
    ∃ w:cycles (TopCat.of U) k,
      pushCycles (incl X U) k w=capCycles X k r β z := by
  apply lift_closed_from_carrier_range
  change capGen X (k+r) k r le_rfl (cochainRead X r β) z.val ∈
    LinearMap.range (push (incl X U) k).hom
  rw [capGen_eq_capPort,ha]
  apply cap_respects_front_support
  intro s hs hb
  have hmem:=h s hs hb
  rw [←range_pushS_incl] at hmem
  obtain ⟨t,ht⟩:=hmem
  refine ⟨simplexChain (TopCat.of U) k t,?_⟩
  change push (incl X U) k (simplexChain (TopCat.of U) k t)=simplexChain X k (front X k r s)
  rw [push_simplexChain,ht]

theorem genuine_cap_homology_carrier_lift (X:TopCat.{0}) (U:Set X) (k r:ℕ)
    (β:cocycles X r) (z:cycles X (k+r)) (a:Simplex X (k+r)→₀ℚ)
    (ha:z.val=∑ s∈a.support,a s • simplexChain X (k+r) s)
    (h:∀ s∈a.support, cochainRead X r β (simplexChain X r (back X k r s))≠0 →
        front X k r s ∈ inCarrier X k U) :
    ∃ w:actualHomology (TopCat.of U) k,
      pushHomology (incl X U) k w = capHomology X k r β ((boundCycles X (k+r)).mkQ z) := by
  obtain ⟨w,hw⟩:=genuine_cap_carrier_lift X U k r β z a ha h
  refine ⟨(boundCycles (TopCat.of U) k).mkQ w,?_⟩
  rw [pushHomology_mk,capHomology_mk,hw]

#print axioms push_incl_injective
#print axioms genuine_cap_carrier_lift
#print axioms genuine_cap_homology_carrier_lift
end GSTNativeActualCapCarrierLift
