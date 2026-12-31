import GSTNativeRestrictedRationalPrism
import Mathlib.Algebra.Category.ModuleCat.Colimits
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
noncomputable section
namespace GSTNativeSimplicialChainBankLift
open GSTNativeRestrictedRationalPrism
variable {X:SSet.{0}}

def gen (X:SSet.{0}) (n:ℕ) (x:X _⦋n⦌) : (rationalChains.obj X).X n :=
  (X.ιChainComplex (R:=ModuleCat.of ℚ ℚ) x).hom 1

theorem gen_map {Y:SSet.{0}} (f:X⟶Y) (n:ℕ) (x:X _⦋n⦌):
    ((rationalChains.map f).f n).hom (gen X n x)=gen Y n (f.app (Opposite.op ⦋n⦌) x) := by
  exact congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ (rationalChains.obj Y).X n => t.hom (1:ℚ))
    (SSet.ι_chainComplexMap_f (R:=ModuleCat.of ℚ ℚ) (f:=f) X Y x)

def bankSpan (B:X.Subcomplex) (n:ℕ) : Submodule ℚ ((rationalChains.obj X).X n) :=
  Submodule.span ℚ {z | ∃ x:X _⦋n⦌,x∈B.obj (Opposite.op ⦋n⦌) ∧ z=gen X n x}

theorem bank_lifts (B:X.Subcomplex) (n:ℕ) (c:(rationalChains.obj X).X n)
    (hc:c∈bankSpan B n) :
    ∃ b:(rationalChains.obj B.toFunctor).X n, ((rationalChains.map B.ι).f n).hom b=c := by
  let f := ((rationalChains.map B.ι).f n).hom
  have hsub : bankSpan B n≤LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨gen B.toFunctor n ⟨x,hx⟩,?_⟩
    exact gen_map B.ι n ⟨x,hx⟩
  exact hsub hc

#print axioms gen_map
#print axioms bank_lifts
end GSTNativeSimplicialChainBankLift
