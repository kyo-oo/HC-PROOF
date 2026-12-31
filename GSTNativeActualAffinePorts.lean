import GSTNativeActualCapDifferential
import GSTNativeActualComplementIntersection
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic

/-! Actual affine tissue simplices and literal restrictions along native
ordinal ports. Convex carrier membership is genuine pointwise support,
not a formal carrier label. This is a building block for grouped
affine cone surgery. -/
noncomputable section
namespace GSTNativeActualAffinePorts
open CategoryTheory AlgebraicTopology GSTNativeActualCapDifferential
open GSTNativeActualComplementIntersection GSTNativeFiniteChainCalibration
open scoped BigOperators
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineMapFun (n:ℕ) (v:Fin (n+1)→E) (x:stdSimplex ℝ (Fin (n+1))) : E :=
  ∑ i, x i • v i
theorem affineMapFun_continuous (n:ℕ) (v:Fin (n+1)→E) : Continuous (affineMapFun n v) := by
  apply continuous_finsetSum
  intro i hi
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

def affineSimplex (n:ℕ) (v:Fin (n+1)→E) : Simplex (TopCat.of E) n :=
  ULift.up (TopCat.ofHom ⟨fun x=>affineMapFun n v x.down,
    (affineMapFun_continuous n v).comp continuous_uliftDown⟩)

theorem affineSimplex_support (n:ℕ) (v:Fin (n+1)→E)
    (S:Set E) (hS:Convex ℝ S) (hv:∀ i,v i∈S) :
    affineSimplex n v ∈ inCarrier (TopCat.of E) n S := by
  intro x
  let t : stdSimplex ℝ (Fin (n+1)) := x.down
  change affineMapFun n v t∈S
  exact hS.sum_mem (fun i _=>t.property.1 i) t.property.2 (fun i _=>hv i)

/-- True affine-coordinate formula: the port precomposes a vertex
array by its actual monotone finite map. -/
theorem affine_port_restrict (m n:ℕ)
    (p:SimplexCategory.mk m⟶SimplexCategory.mk n) (v:Fin (n+1)→E) :
    portRead (TopCat.of E) p (affineSimplex n v) =
      affineSimplex m (fun i=>v (p.toOrderHom i)) := by
  apply ULift.ext
  apply TopCat.Hom.ext
  ext x
  let t : stdSimplex ℝ (Fin (m+1)) := x.down
  change affineMapFun n v (stdSimplex.map (S:=ℝ) p.toOrderHom t)=
    affineMapFun m (fun i=>v (p.toOrderHom i)) t
  unfold affineMapFun
  classical
  simp only [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply,Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ p.toOrderHom (fun i => t i • v (p.toOrderHom i))]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

#print axioms affineSimplex_support
#print axioms affine_port_restrict
end GSTNativeActualAffinePorts
