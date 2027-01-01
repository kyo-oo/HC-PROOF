import GSTNativeNormalChartOverlapHomotopy
import HamSandwich.SphereOddDegree.AlgebraicTopology.SphereSuspensionTowerFromMVQ
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! The actual disk local-contact receipt, from the owner's rational
sphere suspension chain tower and normalized chart homotopies. No
Hodge detector or target-dependent algebraic source enters. -/
noncomputable section
namespace GSTNativeLocalDegreeNoExtension
open CategoryTheory SphereOddDegree GSTNativeNormalChartOverlapHomotopy

abbrev Axis (n:ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev Disk (n:ℕ) := Metric.closedBall (0:Axis n) 1
instance (n:ℕ) : ContractibleSpace (Disk n) :=
  (convex_closedBall (0:Axis n) 1).contractibleSpace ⟨0,by simp⟩

def boundary (n:ℕ) : C(Sphere n,Disk n) :=
  ⟨fun x=>⟨x.val,by
    have h:=x.property
    rw [Metric.mem_sphere] at h
    exact Metric.mem_closedBall.mpr h.le⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem sphere_identity_nonzero (n:ℕ) (hn:1≤n) :
    𝟙 ((singularHomologyQ n).obj (TopCat.of (Sphere n))) ≠ 0 := by
  let e := (sphereModelHomologyIsoQ n n).symm ≪≫
    sphereTopHomologyIso_unconditional_Q n hn
  intro h
  have hQ : 𝟙 (ModuleCat.of ℚ ℚ)=0 := by
    calc
      𝟙 (ModuleCat.of ℚ ℚ) =
          e.inv ≫ 𝟙 ((singularHomologyQ n).obj (TopCat.of (Sphere n))) ≫ e.hom := by simp
      _ = 0 := by rw [h]; simp
  have hs:=congrArg (fun f:(ModuleCat.of ℚ ℚ)⟶(ModuleCat.of ℚ ℚ)=>f (1:ℚ)) hQ
  exact one_ne_zero (by simpa using hs)

theorem sphere_homeomorph_nonzero (n:ℕ) (hn:1≤n)
    {T:Type} [TopologicalSpace T] (e:Sphere n ≃ₜ T) :
    (singularHomologyQ n).map (TopCat.ofHom e.toContinuousMap) ≠ 0 := by
  let e' : TopCat.of (Sphere n) ≅ TopCat.of T := TopCat.isoOfHomeo e
  intro h
  apply sphere_identity_nonzero n hn
  have hh : (singularHomologyQ n).map e'.hom=0 := h
  calc
    𝟙 _ = (singularHomologyQ n).map (𝟙 (TopCat.of (Sphere n))) := by rw [Functor.map_id]
    _ = (singularHomologyQ n).map (e'.hom ≫ e'.inv) := by rw [e'.hom_inv_id]
    _ = 0 := by rw [Functor.map_comp,hh,zero_comp]

/-- A genuine sphere homeomorphism has no extension through any
contractible chamber, even after a boundary homotopy. -/
theorem sphere_homeomorph_no_extension (n:ℕ) (hn:1≤n)
    {B T:Type} [TopologicalSpace B] [ContractibleSpace B] [TopologicalSpace T]
    (i:C(Sphere n,B)) (e:Sphere n ≃ₜ T) (F:C(B,T)) :
    ¬ ContinuousMap.Homotopic e.toContinuousMap (F.comp i) := by
  intro h
  apply sphere_homeomorph_nonzero n hn e
  rw [singularHomologyQ_map_eq_of_homotopic_continuousMap
    (X:=TopCat.of (Sphere n)) (Y:=TopCat.of T) h n]
  change (singularHomologyQ n).map (TopCat.ofHom i ≫ TopCat.ofHom F)=0
  rw [Functor.map_comp]
  have hz:=isZero_singularHomologyQ_of_contractibleSpace n hn B
  rw [hz.eq_of_tgt ((singularHomologyQ n).map (TopCat.ofHom i)) 0,zero_comp]

/-- The local degree receipt is paid by the actual sphere homeomorphism,
not by a hypothesis that a homology read is nonzero. -/
theorem robust_zero_of_normalized_homeomorph (n:ℕ) (hn:1≤n)
    {E B:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ContractibleSpace B]
    (i:C(Sphere n,B)) (f:C(Sphere n,E)) (hf:∀ x,f x≠0)
    (e:Sphere n ≃ₜ Metric.sphere (0:E) 1)
    (he:normalizedMap f f.continuous hf=e.toContinuousMap)
    (G:C(B,E)) (hclose:∀ x,‖G (i x)-f x‖<‖f x‖) :
    ∃ y,G y=0 := by
  by_contra! hG
  let g := G.comp i
  have hg:∀ x,g x≠0:=fun x=>hG (i x)
  let F := normalizedMap G G.continuous hG
  have hF:normalizedMap g g.continuous hg=F.comp i:=by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rfl
  have h:=close_normalized_homotopic f g f.continuous g.continuous hf hg hclose
  rw [he,hF] at h
  exact sphere_homeomorph_no_extension n hn i e F h

def sphereInclusion (n:ℕ) : C(Sphere n,Axis n) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem inclusion_ne_zero (n:ℕ) (x:Sphere n) : sphereInclusion n x≠0 := by
  have hx:=x.property
  rw [Metric.mem_sphere,dist_zero_right] at hx
  intro h
  change x.val=0 at h
  rw [h,norm_zero] at hx
  norm_num at hx

theorem normalized_inclusion_id (n:ℕ) :
    normalizedMap (sphereInclusion n) (sphereInclusion n).continuous (inclusion_ne_zero n)
      = (Homeomorph.refl (Sphere n)).toContinuousMap := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  have hx:=x.property
  rw [Metric.mem_sphere,dist_zero_right] at hx
  change (‖x.val‖⁻¹:ℝ) • x.val = x.val
  rw [hx,inv_one,one_smul]

/-- Actual closed ball crossing: a C0 perturbation of the identity on
the boundary (strictly less than its unit norm there) has a zero. -/
theorem disk_boundary_unit_hit (n:ℕ) (hn:1≤n)
    (G:C(Disk n,Axis n)) (hclose:∀ x:Sphere n, ‖G (boundary n x)-x.val‖<1) :
    ∃ y,G y=0 := by
  apply robust_zero_of_normalized_homeomorph n hn (boundary n) (sphereInclusion n)
    (inclusion_ne_zero n) (Homeomorph.refl _) (normalized_inclusion_id n) G
  intro x
  have hx:=x.property
  rw [Metric.mem_sphere,dist_zero_right] at hx
  change ‖G (boundary n x)-x.val‖<‖x.val‖
  rw [hx]
  exact hclose x


section Linear
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem spherePoint_ne_zero (x:Metric.sphere (0:E) 1) : x.val≠0 := by
  have hx:=x.property
  rw [Metric.mem_sphere,dist_zero_right] at hx
  intro h
  rw [h,norm_zero] at hx
  norm_num at hx

theorem axisLinear_ne_zero (L:E≃L[ℝ]F) (x:Metric.sphere (0:E) 1) : L x.val≠0 := by
  intro h
  apply spherePoint_ne_zero x
  apply L.injective
  rw [h,map_zero]

def axisLinearMap (L:E≃L[ℝ]F) : C(Metric.sphere (0:E) 1,F) :=
  ⟨fun x=>L x.val,L.continuous.comp continuous_subtype_val⟩

def normalizedAxisLinear (L:E≃L[ℝ]F) : C(Metric.sphere (0:E) 1,Metric.sphere (0:F) 1) :=
  normalizedMap (axisLinearMap L) (axisLinearMap L).continuous (axisLinear_ne_zero L)

theorem normalizedAxisLinear_left_inverse (L:E≃L[ℝ]F) (x:Metric.sphere (0:E) 1) :
    normalizedAxisLinear L.symm (normalizedAxisLinear L x)=x := by
  apply Subtype.ext
  have hp : 0 < (‖L x.val‖⁻¹:ℝ) := inv_pos.mpr (norm_pos_iff.mpr (axisLinear_ne_zero L x))
  have hx:=x.property
  rw [Metric.mem_sphere,dist_zero_right] at hx
  change NormedSpace.normalize (L.symm ((‖L x.val‖⁻¹:ℝ) • L x.val))=x.val
  rw [map_smul,L.symm_apply_apply,NormedSpace.normalize_smul_of_pos hp,
    NormedSpace.normalize_eq_self_of_norm_eq_one hx]

/-- Arbitrary real-linear invertible tangent germs, including negative
orientation, induce an actual sphere homeomorphism by radial rescaling. -/
def normalizedAxisHomeomorph (L:E≃L[ℝ]F) :
    Metric.sphere (0:E) 1 ≃ₜ Metric.sphere (0:F) 1 where
  toFun := normalizedAxisLinear L
  invFun := normalizedAxisLinear L.symm
  left_inv := normalizedAxisLinear_left_inverse L
  right_inv := normalizedAxisLinear_left_inverse L.symm
  continuous_toFun := (normalizedAxisLinear L).continuous
  continuous_invFun := (normalizedAxisLinear L.symm).continuous

/-- Nondegenerate real-linear local contact remains nonzero under
uniform C0 perturbations along the actual disk boundary. -/
theorem disk_boundary_linear_hit (n:ℕ) (hn:1≤n)
    (L:Axis n≃L[ℝ]F) (G:C(Disk n,F))
    (hclose:∀ x:Sphere n,‖G (boundary n x)-L x.val‖<‖L x.val‖) :
    ∃ y,G y=0 := by
  apply robust_zero_of_normalized_homeomorph n hn (boundary n) (axisLinearMap L)
    (axisLinear_ne_zero L) (normalizedAxisHomeomorph L) rfl G
  exact hclose
end Linear

#print axioms normalizedAxisLinear_left_inverse
#print axioms normalizedAxisHomeomorph
#print axioms disk_boundary_linear_hit
#print axioms sphere_identity_nonzero
#print axioms sphere_homeomorph_nonzero
#print axioms sphere_homeomorph_no_extension
#print axioms robust_zero_of_normalized_homeomorph
#print axioms disk_boundary_unit_hit
end GSTNativeLocalDegreeNoExtension
