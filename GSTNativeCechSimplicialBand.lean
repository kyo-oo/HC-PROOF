import GSTNativeActualCechFaces
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechSimplicialBand
open GSTNativeDependentCechLabels GSTNativeDependentCechFace
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

def Surv (a:SimplexCategoryᵒᵖ) :=
  {x:X.obj a // (∃i,x∈(U i).obj a) ∧ x∉W.obj a}
def Lab {a:SimplexCategoryᵒᵖ} (x:Surv U W a) := {i:L // x.val∈(U i).obj a}
def survives {a b:SimplexCategoryᵒᵖ} (h:a⟶b) (x:Surv U W a) : Prop :=
  X.map h x.val∉W.obj b
def target {a b:SimplexCategoryᵒᵖ} (h:a⟶b) (x:Surv U W a) (hx:survives U W h x) : Surv U W b :=
  ⟨X.map h x.val,⟨by
    obtain ⟨i,hi⟩:=x.property.1
    exact ⟨i,(U i).map h hi⟩,hx⟩⟩
def labs {a b:SimplexCategoryᵒᵖ} (h:a⟶b) (x:Surv U W a) (hx:survives U W h x)
    (l:Lab U W x) : Lab U W (target U W h x hx) := ⟨l.val,(U l.val).map h l.property⟩

def opFace {a b:SimplexCategoryᵒᵖ} (h:a⟶b) : Band (@Lab X L U W a)→ₗ[ℚ] Band (@Lab X L U W b) :=
  face _ _ (survives U W h) (target U W h) (labs U W h)

def eraseLabels {a:SimplexCategoryᵒᵖ} (p:Σ x:Surv U W a,List (Lab U W x)) : X.obj a × List L :=
  (p.1.val,p.2.map Subtype.val)

theorem eraseLabels_injective {a:SimplexCategoryᵒᵖ} :
    Function.Injective (eraseLabels U W (a:=a)) := by
  rintro ⟨x,w⟩ ⟨y,z⟩ h
  have he : x=y := Subtype.ext (congrArg Prod.fst h)
  subst y
  have hw : w=z := List.map_injective_iff.mpr Subtype.val_injective (congrArg Prod.snd h)
  subst z
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem opFace_id (a:SimplexCategoryᵒᵖ) : opFace U W (𝟙 a)=LinearMap.id := by
  classical
  apply band_ext _
  rintro ⟨x,w⟩
  change opFace U W (𝟙 a) (Finsupp.single ⟨x,w⟩ 1)=Finsupp.single ⟨x,w⟩ 1
  unfold opFace
  rw [face_unit]
  have hx:survives U W (𝟙 a) x := by
    unfold survives
    simpa using x.property.2
  simp only [face0,dif_pos hx]
  congr 1
  apply eraseLabels_injective U W
  simp [eraseLabels,target,labs,List.map_map,Function.comp_def] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem opFace_comp {a b c:SimplexCategoryᵒᵖ} (f:a⟶b) (g:b⟶c) :
    opFace U W (f≫g)=(opFace U W g).comp (opFace U W f) := by
  classical
  apply band_ext _
  rintro ⟨x,w⟩
  change opFace U W (f≫g) (Finsupp.single ⟨x,w⟩ 1)=
    opFace U W g (opFace U W f (Finsupp.single ⟨x,w⟩ 1))
  unfold opFace
  rw [face_unit,face_unit]
  by_cases hf:survives U W f x
  · by_cases hg:survives U W g (target U W f x hf)
    · have hfg:survives U W (f≫g) x := by
        simpa [survives,target,Functor.map_comp,types_comp_apply] using hg
      simp only [face0,dif_pos hf,dif_pos hfg,face_unit,dif_pos hg,List.map_map]
      congr 1
      apply eraseLabels_injective U W
      simp [eraseLabels,target,labs,List.map_map,Function.comp_def,Functor.map_comp]
    · have hfg:¬survives U W (f≫g) x := by
        simpa [survives,target,Functor.map_comp,types_comp_apply] using hg
      simp [face0,hf,hg,hfg]
  · have hfg:¬survives U W (f≫g) x := by
      intro hfg
      apply hf
      intro hx
      apply hfg
      simpa [Functor.map_comp,types_comp_apply] using W.map g hx
    simp [face0,hf,hfg]

def actualBand : SimplicialObject (ModuleCat.{0} ℚ) where
  obj a := ModuleCat.of ℚ (Band (@Lab X L U W a))
  map h := ModuleCat.ofHom (opFace U W h)
  map_id a := congrArg ModuleCat.ofHom (opFace_id U W a)
  map_comp f g := congrArg ModuleCat.ofHom (opFace_comp U W f g)

#print axioms opFace_id
#print axioms opFace_comp
#print axioms actualBand
end GSTNativeCechSimplicialBand
