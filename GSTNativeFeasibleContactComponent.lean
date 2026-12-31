import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeFeasibleContactComponent
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem same_contact_component {m:ℕ} (A:Matrix (Fin (m+1)) (Fin (m+2)) ℝ)
    (b:Fin (m+1)→ℝ) (φ:(Fin (m+2)→ℝ)→L[ℝ] E) (a:E) (W:Set E)
    (himage:∀ x,A.mulVec x=b→(∀ i,0≤x i)→φ x+a∈W)
    (w u:Fin (m+2)→ℝ) (hwA:A.mulVec w=b) (hw:∀ i,0≤w i)
    (huA:A.mulVec u=b) (hu:∀ i,0≤u i) :
    connectedComponentIn W (φ w+a) = connectedComponentIn W (φ u+a) := by
  let K : Set (Fin (m+2)→ℝ) := {x | A.mulVec x=b ∧ ∀ i,0≤x i}
  have hc : Convex ℝ K := by
    intro x hx y hy s t hs ht hst
    refine ⟨?_,?_⟩
    · change A.mulVecLin (s•x+t•y)=b
      rw [map_add,map_smul,map_smul,Matrix.coe_mulVecLin,hx.1,hy.1,←add_smul,hst,one_smul]
    · intro i
      exact add_nonneg (mul_nonneg hs (hx.2 i)) (mul_nonneg ht (hy.2 i))
  let f : (Fin (m+2)→ℝ) → E := fun x=>φ x+a
  have hp : IsPreconnected (f '' K) := hc.isPreconnected.image f (φ.continuous.add continuous_const).continuousOn
  have hsub : f '' K ⊆ W := by rintro _ ⟨x,hx,rfl⟩; exact himage x hx.1 hx.2
  exact connectedComponentIn_eq (hp.subset_connectedComponentIn (Set.mem_image_of_mem f ⟨hwA,hw⟩) hsub (Set.mem_image_of_mem f ⟨huA,hu⟩))

#print axioms same_contact_component
end GSTNativeFeasibleContactComponent
