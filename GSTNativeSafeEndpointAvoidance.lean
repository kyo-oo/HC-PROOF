import GSTNativeRestrictedPrism
import GSTNativeNormalAffineSpan
import GSTNativeSafeBallCover

/-! Endpoint of the true restricted prism and a common, arbitrarily
small normal shift for a finite actual simplex bank. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
open scoped BigOperators
noncomputable section
namespace GSTNativeSafeEndpointAvoidance
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open GSTNativeSimplicialPrism

theorem finish_ambient (V:Set E) (a:E) :
    finish V a ≫ (contained V).ι = (safe V a).ι ≫ GSTNativeTranslatedCylinder.L a := by
  unfold finish GSTNativeTranslatedCylinder.L
  rw [Category.assoc,restricted_ambient]
  unfold raw
  rw [←Category.assoc,sect_natural,Category.assoc]

theorem finish_read (V:Set E) (a:E) {n:ℕ} (x:(safe V a).toFunctor _⦋n⦌) (w:Delta n) :
    read ((finish V a).app (Opposite.op ⦋n⦌) x).val w=lin (read x.val) w+a := by
  have h := congrArg (fun f => f.app (Opposite.op ⦋n⦌) x) (finish_ambient V a)
  change ((finish V a).app (Opposite.op ⦋n⦌) x).val=(GSTNativeTranslatedCylinder.L a).app (Opposite.op ⦋n⦌) x.val at h
  rw [h,GSTNativeTranslatedCylinder.L_apply]
  rfl

variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
/-- A single tiny genuine normal shift avoids the lower-dimensional
normal affine hull of every simplex in a finite actual bank. -/
theorem normal_bank_avoid {I:Type} [Finite I] {n m:ℕ}
    (x:I→(SE (T×(Fin m→ℝ))) _⦋n⦌) (hn:n<m) (ρ:ℝ) (hρ:0<ρ) :
    ∃ t:Fin m→ℝ, ‖((0:T),t)‖<ρ ∧
      ∀ (i:I) (w:Delta n), (lin (read (x i)) w+(0,t)).2≠0 := by
  let v (i:I) (j:Fin (n+1)) : Fin m→ℝ := (read (x i) (stdSimplex.vertex (S:=ℝ) j)).2
  obtain ⟨t,ht,ha⟩ := GSTNativeNormalAffineSpan.tiny_normal_translation v hn ρ hρ
  refine ⟨t,by simpa [Prod.norm_def] using ht,?_⟩
  intro i w
  let A := ContinuousLinearMap.snd ℝ T (Fin m→ℝ)
  change A (lin (read (x i)) w+(0,t))≠0
  rw [map_add,normal_read_lin]
  exact ha i w (stdSimplex.sum_eq_one w)

#print axioms finish_read
#print axioms normal_bank_avoid
end GSTNativeSafeEndpointAvoidance
