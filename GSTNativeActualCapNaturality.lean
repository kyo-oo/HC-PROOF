import GSTNativeActualCapPort
import GSTNativeFixedActualSeamRead

/-! The native cap port commutes with actual push-forward and pulled
cochain reads at the level of genuine singular chains. No need to
postulate transport of class labels. -/
noncomputable section
namespace GSTNativeActualCapNaturality
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration
open GSTNativeActualCapPort GSTNativeFixedActualSeamRead
open scoped BigOperators

def pushS {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) :
    Simplex X n → Simplex Y n :=
  (TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n))

theorem simplexChain_ι (X : TopCat) (n : ℕ) (s : Simplex X n) :
    simplexChain X n s =
      (Sigma.ι (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) s).hom (1:ℚ) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (Simplex X n))
    (colimit.isColimit (Discrete.functor (fun _ : Simplex X n => ModuleCat.of ℚ ℚ)))
    (Discrete.mk s)
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1:ℚ)
  exact he

theorem push_simplexChain {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) (s : Simplex X n) :
    push f n (simplexChain X n s) = simplexChain Y n (pushS f n s) := by
  rw [simplexChain_ι,simplexChain_ι]
  have h : Sigma.ι (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) s ≫ push f n =
      Sigma.ι (fun _ : Simplex Y n => ModuleCat.of ℚ ℚ) (pushS f n s) := by
    unfold push pushS
    simp [singularChainComplexFunctor,SSet.chainComplexFunctor,SimplicialObject.whiskering,Limits.sigmaConst]
    exact (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1:ℚ)

theorem front_push {X Y : TopCat} (f : X ⟶ Y) (k r : ℕ) (s : Simplex X (k+r)) :
    front Y k r (pushS f (k+r) s) = pushS f k (front X k r s) := by
  unfold front pushS
  exact (congrArg (fun h => h s) ((TopCat.toSSet.map f).naturality (frontPort k r).op)).symm

theorem back_push {X Y : TopCat} (f : X ⟶ Y) (k r : ℕ) (s : Simplex X (k+r)) :
    back Y k r (pushS f (k+r) s) = pushS f r (back X k r s) := by
  unfold back pushS
  exact (congrArg (fun h => h s) ((TopCat.toSSet.map f).naturality (backPort k r).op)).symm

theorem cap_push_natural {X Y : TopCat} (f : X ⟶ Y) (k r : ℕ)
    (β : (singularChainsOf Y).X r →ₗ[ℚ] ℚ)
    (z : (singularChainsOf X).X (k+r)) :
    capPort Y k r β (push f (k+r) z) =
      push f k (capPort X k r (β.comp (push f r).hom) z) := by
  obtain ⟨a,ha⟩ := chain_expansion X (k+r) z
  rw [ha]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [push_simplexChain,cap_simplex,cap_simplex,front_push,back_push]
  simp [LinearMap.comp_apply, ← push_simplexChain]

#print axioms simplexChain_ι
#print axioms push_simplexChain
#print axioms cap_push_natural
end GSTNativeActualCapNaturality
