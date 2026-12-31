import GSTNativeRestrictedRationalPrism

/-! The signed prism respects genuine inclusions of smaller safe chart
subcomplexes. This is what allows the same complement prism to pay the
boundary term of a relative chain, rather than choosing a new shift. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSimplicialPrism
noncomputable section
namespace GSTNativePrismNaturality
variable {S S' T T':SSet.{0}}
variable (K:S ⨯ Δ[1]⟶T) (K':S' ⨯ Δ[1]⟶T') (f:S⟶S') (g:T⟶T')

set_option backward.isDefEq.respectTransparency false in
theorem prism_natural (h:Limits.prod.map f (𝟙 (Δ[1]:SSet.{0})) ≫ K'=K ≫ g)
    {n:ℕ} (i:Fin (n+1)) (x:S _⦋n⦌) :
    g.app (Opposite.op ⦋n+1⦌) (prismH K i x)=prismH K' i (f.app (Opposite.op ⦋n⦌) x) := by
  let u : Δ[n+1] ⟶ S := SSet.stdSimplex.map (SimplexCategory.σ i) ≫ SSet.yonedaEquiv.symm x
  let t : Δ[n+1] ⟶ Δ[1] := SSet.yonedaEquiv.symm (SSet.stdSimplex.objMk₁ i.succ.castSucc)
  have hx : SSet.yonedaEquiv.symm (f.app (Opposite.op ⦋n⦌) x)=SSet.yonedaEquiv.symm x ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  change g.app _ (SSet.yonedaEquiv (Limits.prod.lift u t ≫ K)) =
    SSet.yonedaEquiv (Limits.prod.lift (SSet.stdSimplex.map (SimplexCategory.σ i) ≫ SSet.yonedaEquiv.symm (f.app _ x)) t ≫ K')
  rw [hx,←SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  change (Limits.prod.lift u t ≫ K) ≫ g=Limits.prod.lift (u ≫ f) t ≫ K'
  rw [Category.assoc,←h,←Category.assoc,Limits.prod.lift_map,Category.comp_id]

#print axioms prism_natural
end GSTNativePrismNaturality
