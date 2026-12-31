import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Actual metric support bound for a finite simplex vertex interpolation.
With the genuine smooth tubular retraction, sufficiently small subdivided
actual simplex images give genuine smooth face-compatible approximants. -/
namespace GSTNativeVertexInterpolationBound
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I:Type*} [Fintype I]

theorem weighted_interpolation_deviation (a:I→ℝ) (v:I→E) (z:E)
    (ha:∀ i,0≤a i) (hs:∑ i,a i=1) (δ:ℝ)
    (hv:∀ i,‖v i-z‖≤δ) :
    ‖(∑ i,a i • v i)-z‖≤δ := by
  have he : (∑ i,a i • v i)-z=∑ i,a i • (v i-z) := by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hs,one_smul]
  rw [he]
  calc
    ‖∑ i,a i • (v i-z)‖ ≤ ∑ i,‖a i • (v i-z)‖ := norm_sum_le _ _
    _ = ∑ i,a i*‖v i-z‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)]
    _ ≤ ∑ i,a i*δ := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hv i) (ha i))
    _ = δ := by rw [←Finset.sum_mul,hs,one_mul]

theorem strict_vertex_interpolation_bound [Nonempty I]
    (a:I→ℝ) (v:I→E) (z:E) (ha:∀ i,0≤a i) (hs:∑ i,a i=1)
    (δ:ℝ) (hv:∀ i,‖v i-z‖<δ) :
    ‖(∑ i,a i • v i)-z‖<δ := by
  classical
  let M:ℝ:=Finset.univ.sup' Finset.univ_nonempty (fun i=>‖v i-z‖)
  have hM:∀ i,‖v i-z‖≤M:=fun i=>Finset.le_sup' (fun j:I=>‖v j-z‖) (Finset.mem_univ i)
  have hlt:M<δ:=by
    dsimp [M]
    rw [Finset.sup'_lt_iff]
    exact fun i hi=>hv i
  exact lt_of_le_of_lt (weighted_interpolation_deviation a v z ha hs M hM) hlt

#print axioms weighted_interpolation_deviation
#print axioms strict_vertex_interpolation_bound
end GSTNativeVertexInterpolationBound
