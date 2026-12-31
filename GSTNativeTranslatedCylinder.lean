import GSTNativePLSimplicialCylinder
import GSTNativeSafeBallCover
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder
open scoped BigOperators
noncomputable section
namespace GSTNativeTranslatedCylinder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def mix (shift : E) {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) (t : (Δ[1] : SSet.{0}).obj a) : C(Delta a.unop.len,E) :=
  ⟨fun w => read x w + timeWeight (label t) w • (lin (read x) w+shift-read x w),
    (read x).continuous.add ((timeWeight (label t)).continuous.smul (((lin (read x)).continuous.add continuous_const).sub (read x).continuous))⟩

theorem mix_map (shift : E) {a b : SimplexCategoryᵒᵖ} (h : a⟶b) (x : (SE E).obj a) (t : (Δ[1] : SSet.{0}).obj a) :
    mix shift ((SE E).map h x) ((Δ[1] : SSet.{0}).map h t) = (mix shift x t).comp (GSTNativePLInterpolation.op h.unop.toOrderHom) := by
  have hf : read ((SE E).map h x) = (read x).comp (GSTNativePLInterpolation.op h.unop.toOrderHom) := by
    ext w
    exact TopCat.toSSetObjEquiv_naturality_apply h.unop x w
  ext w
  change read ((SE E).map h x) w + timeWeight (label ((Δ[1] : SSet.{0}).map h t)) w •
    (lin (read ((SE E).map h x)) w+shift-read ((SE E).map h x) w) =
    read x (op h.unop.toOrderHom w) + timeWeight (label t) (op h.unop.toOrderHom w) •
    (lin (read x) (op h.unop.toOrderHom w)+shift-read x (op h.unop.toOrderHom w))
  rw [hf,label_map]
  rw [timeWeight_map,lin_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
def K (shift : E) : SE E ⨯ Δ[1] ⟶ SE E where
  app a := ↾fun z => ((TopCat.of E).toSSetObjEquiv a).symm
    (mix shift ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a z)
      ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a z))
  naturality a b h := by
    apply ConcreteCategory.ext_apply
    intro z
    change ((TopCat.of E).toSSetObjEquiv b).symm
      (mix shift ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app b ((SE E ⨯ Δ[1]).map h z))
        ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app b ((SE E ⨯ Δ[1]).map h z))) =
      (SE E).map h (((TopCat.of E).toSSetObjEquiv a).symm
        (mix shift ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a z)
          ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a z)))
    rw [NatTrans.naturality_apply (Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E),
      NatTrans.naturality_apply (Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]),mix_map]
    rfl

open GSTNativeSimplicialPrism

def L (shift : E) : SE E ⟶ SE E := sect (SE E) 1 ≫ K shift

theorem mix_zero (shift : E) {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) :
    mix shift x ((GSTNativeSimplicialPrism.vtx (SE E) 0).app a x)=read x := by
  ext w
  change read x w+timeWeight (label ((GSTNativeSimplicialPrism.vtx (SE E) 0).app a x)) w • (lin (read x) w+shift-read x w)= read x w
  rw [label_vtx,timeWeight_const]
  simp

theorem mix_one (shift : E) {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) :
    mix shift x ((GSTNativeSimplicialPrism.vtx (SE E) 1).app a x)=translate shift (lin (read x)) := by
  ext w
  change read x w+timeWeight (label ((GSTNativeSimplicialPrism.vtx (SE E) 1).app a x)) w • (lin (read x) w+shift-read x w)= lin (read x) w+shift
  rw [label_vtx,timeWeight_const]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem K_zero (shift : E) : sect (SE E) 0 ≫ (K shift : SE E ⨯ Δ[1] ⟶ SE E) = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.ext_apply
  intro x
  change ((TopCat.of E).toSSetObjEquiv a).symm (mix shift
    ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a ((sect (SE E) 0).app a x))
    ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a ((sect (SE E) 0).app a x)))=x
  have hf : ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a ((sect (SE E) 0).app a x))=x := by
    change ((sect (SE E) 0 ≫ (Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E)).app a) x=x
    rw [sect,Limits.prod.lift_fst]
    rfl
  have hs : ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a ((sect (SE E) 0).app a x))=(GSTNativeSimplicialPrism.vtx (SE E) 0).app a x := by
    change ((sect (SE E) 0 ≫ (Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1])).app a) x=_
    rw [sect,Limits.prod.lift_snd]
  rw [hf,hs,mix_zero]
  exact Equiv.symm_apply_apply _ _

set_option backward.isDefEq.respectTransparency false in
theorem L_apply (shift : E) {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) :
    (L shift : SE E ⟶ SE E).app a x=((TopCat.of E).toSSetObjEquiv a).symm (translate shift (lin (read x))) := by
  change ((TopCat.of E).toSSetObjEquiv a).symm (mix shift
    ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a ((sect (SE E) 1).app a x))
    ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a ((sect (SE E) 1).app a x)))=_
  have hf : ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a ((sect (SE E) 1).app a x))=x := by
    change ((sect (SE E) 1 ≫ (Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E)).app a) x=x
    rw [sect,Limits.prod.lift_fst]
    rfl
  have hs : ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a ((sect (SE E) 1).app a x))=(GSTNativeSimplicialPrism.vtx (SE E) 1).app a x := by
    change ((sect (SE E) 1 ≫ (Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1])).app a) x=_
    rw [sect,Limits.prod.lift_snd]
  rw [hf,hs,mix_one]

/- Actual simplicial homotopy between original singular simplices and
vertex-affine interpolants in the coordinate vector space. -/
def interpolationPrism (shift : E) : SimplicialObject.Homotopy (𝟙 (SE E)) (L shift : SE E ⟶ SE E) :=
  GSTNativeSimplicialPrism.prismHomotopy (K shift) (K_zero shift) rfl
#print axioms mix_map
#print axioms K_zero
#print axioms L_apply
#print axioms interpolationPrism
end GSTNativeTranslatedCylinder
