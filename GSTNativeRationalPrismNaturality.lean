import GSTNativePrismNaturality
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSimplicialPrism GSTNativePrismNaturality
open GSTNativeRestrictedRationalPrism GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
noncomputable section
namespace GSTNativeRationalPrismNaturality
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- The actual rational signed prism has the same naturality square as
the genuine restricted cylinder. In particular the boundary prism on
a smaller complement is not recomputed using a different shift. -/
theorem chart_prism_natural {V W:Set E} (h:V⊆W) (shift:E) (n:ℕ) :
    (rationalPrism V shift).hom n (n+1) ≫
        (rationalChains.map (Subfunctor.homOfLe (contained_mono h))).f (n+1) =
    (rationalChains.map (Subfunctor.homOfLe (safe_mono h shift))).f n ≫
        (rationalPrism W shift).hom n (n+1) := by
  let Q := sigmaConst.obj (ModuleCat.of ℚ ℚ)
  let f := Subfunctor.homOfLe (safe_mono h shift)
  let g := Subfunctor.homOfLe (contained_mono h)
  simp only [rationalPrism,SimplicialObject.Homotopy.toChainHomotopy,SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
  change (- (∑ k:Fin (n+1), ((-1:ℤ)^(k:ℕ)) • Q.map ((chartPrism V shift).h k))) ≫ Q.map (g.app _) =
    Q.map (f.app _) ≫ (- (∑ k:Fin (n+1), ((-1:ℤ)^(k:ℕ)) • Q.map ((chartPrism W shift).h k)))
  simp only [Preadditive.neg_comp,Preadditive.comp_neg,Preadditive.sum_comp,Preadditive.comp_sum,
    Preadditive.zsmul_comp,Preadditive.comp_zsmul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [←Functor.map_comp,←Functor.map_comp]
  apply congrArg Q.map
  apply ConcreteCategory.ext_apply
  intro x
  exact prism_natural (restricted V shift) (restricted W shift) f g (restricted_natural h shift) k x

#print axioms chart_prism_natural
end GSTNativeRationalPrismNaturality
