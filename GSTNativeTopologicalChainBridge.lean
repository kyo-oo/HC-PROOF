import GSTNativeTopologicalContained
import GSTNativeChainCoordinates
import GSTNativeActualNormalChartTransfer
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeTopologicalContained GSTNativeRestrictedRationalPrism GSTNativeChainCoordinates GSTNativeChartRelativeTransfer
noncomputable section
namespace GSTNativeTopologicalChainBridge
variable (X:TopCat.{0})
abbrev Ch (V:Set X) (n:ℕ):=(rationalChains.obj (inside X V).toFunctor).X n
abbrev sc (V:Set X) (n:ℕ):=GSTNativeChartRelativeTransfer.C (TopCat.of V) n
def turn (V:Set X) (n:ℕ) : Ch X V n ≃ₗ[ℚ] sc X V n :=
  (((HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
    (rationalChains.mapIso (actualIso X V)))).toLinearEquiv

abbrev bdy (V:Set X) (n:ℕ):=((rationalChains.obj (inside X V).toFunctor).d (n+1) n).hom
abbrev subIn {U V:Set X} (h:U⊆V) (n:ℕ):=((rationalChains.map (Subfunctor.homOfLe (inside_mono X h))).f n).hom

theorem turn_boundary (V:Set X) (n:ℕ) (c:Ch X V (n+1)) :
  turn X V n (bdy X V n c)=d (TopCat.of V) n (turn X V (n+1) c) := by
  exact (congrArg (fun f=>f.hom c) ((rationalChains.map (actualIso X V).hom).comm (n+1) n)).symm

theorem turn_inclusion {U V:Set X} (h:U⊆V) (n:ℕ) (c:Ch X U n) :
    turn X V n (subIn X h n c)=F (incl X h) n (turn X U n c) := by
  have hh := congrArg (fun f=>((rationalChains.map f).f n).hom c) (actualIso_natural X h)
  rw [Functor.map_comp,Functor.map_comp] at hh
  exact hh

/-- Actual arbitrary topological subspace pair exactness transfers from
the native singular filling, preserving inclusion and boundary. -/
theorem contained_pair_fill {U V:Set X} (h:U⊆V) (n:ℕ)
    (fill:∀ c:sc X V (n+1),∀ η:sc X U n,
      d (TopCat.of V) n c=F (incl X h) n η→
      ∃ b:sc X V (n+2),∃ l:sc X U (n+1),c=d (TopCat.of V) (n+1) b+F (incl X h) (n+1) l)
    (c:Ch X V (n+1)) (η:Ch X U n) (hc:bdy X V n c=subIn X h n η) :
    ∃ b:Ch X V (n+2),∃ l:Ch X U (n+1),c=bdy X V (n+1) b+subIn X h (n+1) l := by
  have hh : d (TopCat.of V) n (turn X V (n+1) c)=F (incl X h) n (turn X U n η) := by
    rw [←turn_boundary,hc,turn_inclusion]
  obtain ⟨b,l,hb⟩:=fill _ _ hh
  refine ⟨(turn X V (n+2)).symm b,(turn X U (n+1)).symm l,?_⟩
  apply (turn X V (n+1)).injective
  rw [map_add,turn_boundary,turn_inclusion,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hb

theorem contained_pair_zero {U V:Set X} (h:U⊆V)
    (fill:∀ c:sc X V 0,∃ b:sc X V 1,∃ l:sc X U 0,c=d (TopCat.of V) 0 b+F (incl X h) 0 l)
    (c:Ch X V 0) :
    ∃ b:Ch X V 1,∃ l:Ch X U 0,c=bdy X V 0 b+subIn X h 0 l := by
  obtain ⟨b,l,hb⟩:=fill (turn X V 0 c)
  refine ⟨(turn X V 1).symm b,(turn X U 0).symm l,?_⟩
  apply (turn X V 0).injective
  rw [map_add,turn_boundary,turn_inclusion,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hb

#print axioms turn_boundary
#print axioms turn_inclusion
#print axioms contained_pair_fill
#print axioms contained_pair_zero
end GSTNativeTopologicalChainBridge
