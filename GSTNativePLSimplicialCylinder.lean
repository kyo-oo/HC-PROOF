import GSTNativePLInterpolation
import GSTNativeSimplicialPrism
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! The actual affine-vertex deformation is natural on the singular
simplicial set of a real normed coordinate chart's ambient vector space.
Its simplicial cylinder is simplex-dependent, not a claimed homotopy
between two global maps of the variety. Safe-ball restriction is separate. -/
noncomputable section
namespace GSTNativePLSimplicialCylinder
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev SE (E : Type) [TopologicalSpace E] := TopCat.toSSet.obj (TopCat.of E)

def read {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) : C(Delta a.unop.len,E) :=
  (TopCat.of E).toSSetObjEquiv a x

def label {a : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj a) : Fin (a.unop.len+1)→ℝ :=
  fun i => ((SSet.stdSimplex.objEquiv t).toOrderHom i).val

def mix {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) (t : (Δ[1] : SSet.{0}).obj a) : C(Delta a.unop.len,E) :=
  (straight (read x)).comp (ContinuousMap.prodMk (ContinuousMap.id _) (timeWeight (label t)))

theorem label_map {a b : SimplexCategoryᵒᵖ} (h : a⟶b) (t : (Δ[1] : SSet.{0}).obj a) :
    label ((Δ[1] : SSet.{0}).map h t) = label t ∘ h.unop.toOrderHom := by
  funext i
  unfold label
  rw [SSet.stdSimplex.map_apply,Equiv.apply_symm_apply]
  rfl

theorem mix_map {a b : SimplexCategoryᵒᵖ} (h : a⟶b) (x : (SE E).obj a) (t : (Δ[1] : SSet.{0}).obj a) :
    mix ((SE E).map h x) ((Δ[1] : SSet.{0}).map h t) = (mix x t).comp (GSTNativePLInterpolation.op h.unop.toOrderHom) := by
  have hf : read ((SE E).map h x) = (read x).comp (GSTNativePLInterpolation.op h.unop.toOrderHom) := by
    ext w
    exact TopCat.toSSetObjEquiv_naturality_apply h.unop x w
  unfold mix
  rw [hf,label_map]
  ext w
  change straight ((read x).comp _) (w,timeWeight (label t ∘ _) w) = straight (read x)
    (GSTNativePLInterpolation.op h.unop.toOrderHom w,timeWeight (label t) (GSTNativePLInterpolation.op h.unop.toOrderHom w))
  rw [timeWeight_map,straight_map]

set_option backward.isDefEq.respectTransparency false in
def K : SE E ⨯ Δ[1] ⟶ SE E where
  app a := ↾fun z => ((TopCat.of E).toSSetObjEquiv a).symm
    (mix ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a z)
      ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a z))
  naturality a b h := by
    apply ConcreteCategory.ext_apply
    intro z
    change ((TopCat.of E).toSSetObjEquiv b).symm
      (mix ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app b ((SE E ⨯ Δ[1]).map h z))
        ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app b ((SE E ⨯ Δ[1]).map h z))) =
      (SE E).map h (((TopCat.of E).toSSetObjEquiv a).symm
        (mix ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a z)
          ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a z)))
    rw [NatTrans.naturality_apply (Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E),
      NatTrans.naturality_apply (Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]),mix_map]
    rfl

open GSTNativeSimplicialPrism

def L : SE E ⟶ SE E := sect (SE E) 1 ≫ K

theorem label_vtx {a : SimplexCategoryᵒᵖ} (j : Fin 2) (x : (SE E).obj a) :
    label ((GSTNativeSimplicialPrism.vtx (SE E) j).app a x) = fun _ => (j.val : ℝ) := by
  funext i
  rfl

theorem timeWeight_const {n : ℕ} (s : ℝ) (w : Delta n) : timeWeight (fun _=>s) w=s := by
  change ∑ i,w i*s=s
  rw [← Finset.sum_mul,stdSimplex.sum_eq_one,one_mul]

theorem mix_zero {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) :
    mix x ((GSTNativeSimplicialPrism.vtx (SE E) 0).app a x)=read x := by
  ext w
  change read x w+timeWeight (label ((GSTNativeSimplicialPrism.vtx (SE E) 0).app a x)) w • (lin (read x) w-read x w)= read x w
  rw [label_vtx,timeWeight_const]
  simp

theorem mix_one {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) :
    mix x ((GSTNativeSimplicialPrism.vtx (SE E) 1).app a x)=lin (read x) := by
  ext w
  change read x w+timeWeight (label ((GSTNativeSimplicialPrism.vtx (SE E) 1).app a x)) w • (lin (read x) w-read x w)= lin (read x) w
  rw [label_vtx,timeWeight_const]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem K_zero : sect (SE E) 0 ≫ (K : SE E ⨯ Δ[1] ⟶ SE E) = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.ext_apply
  intro x
  change ((TopCat.of E).toSSetObjEquiv a).symm (mix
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
theorem L_apply {a : SimplexCategoryᵒᵖ} (x : (SE E).obj a) :
    (L : SE E ⟶ SE E).app a x=((TopCat.of E).toSSetObjEquiv a).symm (lin (read x)) := by
  change ((TopCat.of E).toSSetObjEquiv a).symm (mix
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
def interpolationPrism : SimplicialObject.Homotopy (𝟙 (SE E)) (L : SE E ⟶ SE E) :=
  GSTNativeSimplicialPrism.prismHomotopy K K_zero rfl
#print axioms mix_map
#print axioms K_zero
#print axioms L_apply
#print axioms interpolationPrism
end GSTNativePLSimplicialCylinder
