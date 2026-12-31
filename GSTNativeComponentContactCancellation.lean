import GSTNativeFeasibleContactComponent
import GSTNativeAugmentedContactBridge

/-! Signed boundary contact cancellation with a genuinely componentwise
normal-stratum read. All counted facet contact points are chosen from
actual solutions and lie in the same connected component of the normal
stratum by the convex feasible contact line. -/
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeComponentContactCancellation
open GSTNativeContactEndpointCancellation GSTNativeContactWeightedCancellation
open GSTNativeFeasibleContactComponent GSTNativeContactCofactors
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def facetRead {m:ℕ} (A:Matrix (Fin (m+1)) (Fin (m+2)) ℝ) (b:Fin (m+1)→ℝ)
    (φ:(Fin (m+2)→ℝ)→L[ℝ] E) (a:E) (W:Set E) (ω:Set E→ℚ) (k:Fin (m+2)) : ℚ := by
  classical
  exact if hk:Hit A b k then ω (connectedComponentIn W (φ (Classical.choose hk)+a)) else 0

theorem actual_component_cancel {m:ℕ} (A:Matrix (Fin (m+1)) (Fin (m+2)) ℝ) (b:Fin (m+1)→ℝ)
    (φ:(Fin (m+2)→ℝ)→L[ℝ] E) (a:E) (W:Set E) (ω:Set E→ℚ)
    (hrow:∀ j,A 0 j=1)
    (hgeneric:∀ w,A.mulVec w=b→∀ k l,w k=0→w l=0→k=l)
    (hdet:∀ k,Hit A b k→(A.submatrix id k.succAbove).det≠0)
    (himage:∀ x,A.mulVec x=b→(∀ i,0 ≤ x i)→φ x+a∈W) :
    (∑ j,(if 0<cof A j then (1:ℚ) else -1)*facetRead A b φ a W ω j)=0 := by
  classical
  have hr : ∀ k q,Hit A b k→Hit A b q→facetRead A b φ a W ω k=facetRead A b φ a W ω q := by
    intro k q hk hq
    unfold facetRead
    rw [dif_pos hk,dif_pos hq]
    apply congrArg ω
    exact same_contact_component A b φ a W himage _ _ (Classical.choose_spec hk).1
      (Classical.choose_spec hk).2.1 (Classical.choose_spec hq).1 (Classical.choose_spec hq).2.1
  have h := weighted_facets_cancel A b hrow hgeneric hdet (facetRead A b φ a W ω) hr
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:Hit A b i
  · simp [hi]
  · simp [hi,facetRead]

#print axioms actual_component_cancel
end GSTNativeComponentContactCancellation
