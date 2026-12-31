import GSTNativeActualContainedIso
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
noncomputable section
namespace GSTNativeTopologicalContained
variable (X:TopCat.{0})

/-- Genuine ambient singular simplices whose whole image lies in a
specified point-set. No normal coordinate structure is assumed. -/
def inside (V:Set X) : (TopCat.toSSet.obj X).Subcomplex where
  obj a:={σ | ∀ w,(X.toSSetObjEquiv a σ) w∈V}
  map f:=by
    intro σ hσ w
    change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map f σ) w∈V
    change X.toSSetObjEquiv _ σ (_root_.stdSimplex.map f.unop w)∈V
    exact hσ _

theorem inside_mono {U V:Set X} (h:U⊆V) : inside X U ≤ inside X V := by
  intro a σ hs w
  exact h (hs w)

def simplexEquiv (V:Set X) (a:SimplexCategoryᵒᵖ) :
    (inside X V).toFunctor.obj a ≃ (TopCat.toSSet.obj (TopCat.of V)).obj a where
  toFun x:=((TopCat.of V).toSSetObjEquiv a).symm
    ⟨fun w=>⟨X.toSSetObjEquiv a x.val w,x.property w⟩,(X.toSSetObjEquiv a x.val).continuous.subtype_mk _⟩
  invFun y:=⟨(X.toSSetObjEquiv a).symm
    ⟨fun w=>((TopCat.of V).toSSetObjEquiv a y w:X),continuous_subtype_val.comp ((TopCat.of V).toSSetObjEquiv a y).continuous⟩,by
      intro w
      exact (((TopCat.of V).toSSetObjEquiv a y) w).property⟩
  left_inv x:=by apply Subtype.ext; rfl
  right_inv y:=by apply ((TopCat.of V).toSSetObjEquiv a).injective; ext w; rfl

def actualIso (V:Set X) : (inside X V).toFunctor ≅ TopCat.toSSet.obj (TopCat.of V) :=
  NatIso.ofComponents (fun a=>(simplexEquiv X V a).toIso) (by
    intro a b f
    apply ConcreteCategory.ext_apply
    intro x
    apply ((TopCat.of V).toSSetObjEquiv b).injective
    ext w
    rfl)

def incl {U V:Set X} (h:U⊆V) : TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x=>⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

theorem actualIso_natural {U V:Set X} (h:U⊆V) :
    (Subfunctor.homOfLe (inside_mono X h)) ≫ (actualIso X V).hom =
      (actualIso X U).hom ≫ TopCat.toSSet.map (incl X h) := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.ext_apply
  intro x
  apply ((TopCat.of V).toSSetObjEquiv a).injective
  ext w
  rfl

#print axioms actualIso
#print axioms actualIso_natural
end GSTNativeTopologicalContained
