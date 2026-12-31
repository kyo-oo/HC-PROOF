import GSTNativePLInterpolation
import Mathlib.Analysis.Normed.Module.Convex

/-! Actual open chart safe-ball cover and one finite common margin for
the genuine subdivided simplex bank. No global transversality assumed. -/
noncomputable section
namespace GSTNativeSafeBallCover
open GSTNativePLInterpolation
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem safe_ball_exists {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x (2*r) ⊆ U := by
  obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨ρ/2,by positivity,?_⟩
  convert hsub using 1 <;> ring

theorem finite_positive_margin {I : Type*} [Fintype I] (r:I→ℝ) (hr:∀ i,0<r i) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ i,ρ≤r i := by
  classical
  let s : Finset ℝ := insert 1 (Finset.univ.image r)
  have hs : s.Nonempty := ⟨1,by simp [s]⟩
  let ρ := s.min' hs
  have hm : ρ∈s := Finset.min'_mem s hs
  have hp : ∀ y∈s,0<y := by
    intro y hy
    change y∈insert 1 (Finset.univ.image r) at hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · norm_num
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hr i
  exact ⟨ρ,hp ρ hm,fun i => Finset.min'_le s (r i) (by simp [s])⟩

theorem interpolant_ball {n : ℕ} (f : C(Delta n,E)) (x:E) (r:ℝ)
    (hf : ∀ w, f w∈Metric.ball x r) (w:Delta n) : ‖lin f w-x‖≤r := by
  apply GSTNativeTinyAffineAvoidance.barycentric_close (fun i => w i)
    (fun i => f (stdSimplex.vertex (S:=ℝ) i)) x r (stdSimplex.zero_le w) (stdSimplex.sum_eq_one w)
  intro i
  exact le_of_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hf (stdSimplex.vertex (S:=ℝ) i))

theorem translated_interpolant_ball {n : ℕ} (f : C(Delta n,E)) (x a:E) (r:ℝ)
    (hf : ∀ w, f w∈Metric.ball x r) (ha:‖a‖<r) (w:Delta n) :
    lin f w+a ∈ Metric.ball x (2*r) := by
  change dist (lin f w+a) x<2*r
  rw [dist_eq_norm,show lin f w+a-x=(lin f w-x)+a by abel]
  have hh := norm_add_le (lin f w-x) a
  have hb := interpolant_ball f x r hf w
  linarith

theorem actual_safe_straight {n : ℕ} (f : C(Delta n,E)) (x a:E) (r:ℝ) (hr:0<r)
    (hf : ∀ w, f w∈Metric.ball x r) (ha:‖a‖<r) (w:Delta n) (s:ℝ) (hs0:0≤s) (hs1:s≤1) :
    f w+s•(lin f w+a-f w) ∈ Metric.ball x (2*r) := by
  have hx : f w∈Metric.ball x (2*r) := Metric.ball_subset_ball (by linarith) (hf w)
  have hy := translated_interpolant_ball f x a r hf ha w
  have he : f w+s•(lin f w+a-f w)=(1-s)•f w+s•(lin f w+a) := by
    rw [sub_smul,smul_sub,one_smul]; abel
  rw [he]
  exact convex_ball x (2*r) hx hy (by linarith) hs0 (by ring)
#print axioms finite_positive_margin
#print axioms interpolant_ball
#print axioms translated_interpolant_ball
#print axioms actual_safe_straight
end GSTNativeSafeBallCover
