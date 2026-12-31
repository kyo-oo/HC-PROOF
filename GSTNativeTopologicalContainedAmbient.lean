import GSTNativeTopologicalChainBridge
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeTopologicalContained GSTNativeTopologicalChainBridge GSTNativeRestrictedRationalPrism
open GSTNativeChartRelativeTransfer
noncomputable section
namespace GSTNativeTopologicalContainedAmbient
variable (X:TopCat.{0})

def inclAmbient (V:Set X) : TopCat.of V⟶X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem actualIso_ambient (V:Set X) :
    (actualIso X V).hom ≫ TopCat.toSSet.map (inclAmbient X V)=(inside X V).ι := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.ext_apply
  intro σ
  apply (X.toSSetObjEquiv a).injective
  ext w
  rfl

theorem turn_ambient (V:Set X) (n:ℕ) (c:Ch X V n) :
    ((rationalChains.map (inside X V).ι).f n).hom c=
      F (inclAmbient X V) n (turn X V n c) := by
  have h := congrArg (fun f=>((rationalChains.map f).f n).hom c) (actualIso_ambient X V)
  rw [Functor.map_comp] at h
  exact h.symm

#print axioms actualIso_ambient
#print axioms turn_ambient
end GSTNativeTopologicalContainedAmbient
