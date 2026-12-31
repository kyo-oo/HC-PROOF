import GSTNativeSafeEndpointAvoidance
import GSTNativeSafeRelativePrismFill
import GSTNativeCoordinateSupport

/-! Endpoint membership is proved on the exact finite lifted support of
the actual chain. Generic safe chains are not all complement chains. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift
open GSTNativeSafeRelativePrismFill GSTNativeSafeEndpointAvoidance
open GSTNativePLSimplicialCylinder GSTNativePLInterpolation
noncomputable section
namespace GSTNativeFiniteEndpointBank
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
theorem endpoint_on_bank {C V:Set E} (h:C⊆V) (a:E) (n:ℕ)
    (B:Set ((safe V a).toFunctor _⦋n⦌))
    (hend:∀ x∈B,∀ w:Delta n, lin (read x.val) w+a∈C)
    (c:SCh V a n) (hc:c∈Submodule.span ℚ (gen (safe V a).toFunctor n '' B)) :
    ∃ l:TCh C n,(TI h n).hom l=(finishMap V a n).hom c := by
  let f: SCh V a n→ₗ[ℚ] TCh V n := (finishMap V a n).hom
  let j: TCh C n→ₗ[ℚ] TCh V n := (TI h n).hom
  have hsub : Submodule.span ℚ (gen (safe V a).toFunctor n '' B)≤(LinearMap.range j).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    let y : (contained V).toFunctor _⦋n⦌ := (finish V a).app (Opposite.op ⦋n⦌) x
    have hy : y.val∈(contained C).obj (Opposite.op ⦋n⦌) := by
      intro w
      rw [show read y.val w=lin (read x.val) w+a from finish_read V a x w]
      exact hend x hx w
    refine ⟨gen (contained C).toFunctor n ⟨y.val,hy⟩,?_⟩
    change ((rationalChains.map (Subfunctor.homOfLe (contained_mono h))).f n).hom (gen (contained C).toFunctor n ⟨y.val,hy⟩)=
      ((rationalChains.map (finish V a)).f n).hom (gen (safe V a).toFunctor n x)
    have e1 := gen_map (Subfunctor.homOfLe (contained_mono h)) n (⟨y.val,hy⟩ : (contained C).toFunctor _⦋n⦌)
    have e2 := gen_map (finish V a) n x
    rw [e1,e2]
    rfl
  exact hsub hc

#print axioms endpoint_on_bank
end GSTNativeFiniteEndpointBank
