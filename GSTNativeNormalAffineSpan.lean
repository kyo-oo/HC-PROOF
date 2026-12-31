import GSTNativeTinyAffineAvoidance
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
noncomputable section
namespace GSTNativeNormalAffineSpan
open scoped BigOperators
/-- An actual k-simplex of normal vertices has direction span of rank ≤k.
Thus a finite bank of chains below the normal dimension can share one
arbitrarily small forbidden-contact-avoiding translation. -/
def normalDirection {k m : ℕ} (v : Fin (k+1) → Fin m → ℝ) : Submodule ℝ (Fin m→ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin k => v i.succ-v 0)

theorem normalDirection_proper {k m : ℕ} (v : Fin (k+1) → Fin m → ℝ) (hkm : k<m) :
    normalDirection v ≠ ⊤ := by
  intro h
  have hh := finrank_le_of_span_eq_top (show Submodule.span ℝ (Set.range fun i : Fin k=>v i.succ-v 0)=⊤ from h)
  simp at hh
  omega

theorem affine_interpolant_in_direction {k m : ℕ} (v : Fin (k+1) → Fin m → ℝ)
    (w : Fin (k+1)→ℝ) (hs:∑ i,w i=1) :
    (∑ i,w i • v i)-v 0 ∈ normalDirection v := by
  have hh : (∑ i,w i • v i)-v 0 = ∑ i,w i • (v i-v 0) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]
  rw [hh]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · exact Submodule.subset_span (Set.mem_range_self j)

/-- Simultaneous normal avoidance for all barycentric points of each
actual vertex simplex. The forbidden value is minus the affine hull. -/
theorem tiny_normal_translation {I : Type*} [Finite I] {k m : ℕ}
    (v : I→Fin (k+1)→Fin m→ℝ) (hkm:k<m) (ε:ℝ) (hε:0<ε) :
    ∃ t:Fin m→ℝ, ‖t‖<ε ∧ ∀ i (w:Fin (k+1)→ℝ), (∑ j,w j=1) → (∑ j,w j • v i j)+t≠0 := by
  obtain ⟨t,ht,havoid⟩ := GSTNativeTinyAffineAvoidance.tiny_affine_avoidance
    (fun i => normalDirection (v i)) (fun i=> -v i 0) (fun i=>normalDirection_proper (v i) hkm) ε hε
  refine ⟨t,ht,?_⟩
  intro i w hs hzero
  apply havoid i
  have hh := affine_interpolant_in_direction (v i) w hs
  have hneg := (normalDirection (v i)).neg_mem hh
  have he : t - (-v i 0) = -((∑ j,w j • v i j)-v i 0) := by
    rw [eq_neg_of_add_eq_zero_right hzero]
    abel
  rw [he]
  exact hneg
#print axioms normalDirection_proper
#print axioms affine_interpolant_in_direction
#print axioms tiny_normal_translation
end GSTNativeNormalAffineSpan
