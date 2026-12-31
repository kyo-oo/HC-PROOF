import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
noncomputable section
namespace GSTNativeTinyAffineAvoidance
/-- One genuinely arbitrarily tiny shared translation avoiding finitely
many affine spans of lower normal dimension. -/
theorem tiny_affine_avoidance {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I] (P : I → Submodule ℝ E) (a : I→E) (hp : ∀ i,P i ≠ ⊤) (ε:ℝ) (hε:0<ε) : ∃ x:E, ‖x‖<ε ∧ ∀ i,x-a i∉P i := by
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  let B (i:I) : Set ℝ := {t | t • v - a i ∈ P i}
  have hs (i:I) : (B i).Subsingleton := by
    intro s hS t hT
    by_contra hne
    have hd : (s-t) • v ∈ P i := by
      convert (P i).sub_mem hS hT using 1
      module
    exact hv i (((P i).smul_mem_iff (sub_ne_zero.mpr hne)).mp hd)
  have hfin : (⋃ i, B i).Finite := Set.finite_iUnion fun i => (hs i).finite
  let ρ := ε / (‖v‖+1)
  have hρ : 0 < ρ := div_pos hε (by positivity)
  obtain ⟨t,ht,htB⟩ := (Set.Ioo_infinite hρ).exists_notMem_finite hfin
  refine ⟨t • v,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (le_of_lt ht.1)]
    have ht' : t*(‖v‖+1) < ε := (lt_div_iff₀ (by positivity : 0 < ‖v‖+1)).mp ht.2
    nlinarith [norm_nonneg v, ht.1]
  · intro i hi
    exact htB (Set.mem_iUnion.mpr ⟨i,hi⟩)
open scoped BigOperators

theorem barycentric_close {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (w : I→ℝ) (v:I→E) (x:E) (ε:ℝ) (hn:∀ i,0≤w i) (hs:∑i,w i=1) (hv:∀i,‖v i-x‖≤ε) :
    ‖(∑ i,w i • v i)-x‖≤ε := by
  have h : (∑ i,w i • v i)-x = ∑ i,w i • (v i-x) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_of_nonneg (hn _)]
  calc (∑ i,w i*‖v i-x‖) ≤ ∑ i,w i*ε := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hn i)
       _ = ε := by rw [← Finset.sum_mul,hs,one_mul]

theorem straight_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y:E) (ε s:ℝ) (hε:0≤ε) (hy:‖y-x‖≤ε) (hs0:0≤s) (hs1:s≤1) :
    ‖(x+s •(y-x))-x‖≤ε := by
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs0]
  exact (mul_le_mul_of_nonneg_left hy hs0).trans (by simpa using mul_le_mul_of_nonneg_right hs1 hε)
#print axioms barycentric_close
#print axioms straight_close
#print axioms tiny_affine_avoidance
end GSTNativeTinyAffineAvoidance
