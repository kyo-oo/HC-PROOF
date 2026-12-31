import GSTNativeTranslatedCylinder
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Subfunctor.Image

/-! Actual simplicial safe-ball restrictions. The same chart and
translation works on every face, including actual complement subchains. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder
open scoped BigOperators
noncomputable section
namespace GSTNativeSafeSimplicialSubcomplex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem read_map {a b : SimplexCategoryᵒᵖ} (h : a⟶b) (x : (SE E).obj a) :
    read ((SE E).map h x) = (read x).comp (op h.unop.toOrderHom) := by
  ext w
  exact TopCat.toSSetObjEquiv_naturality_apply h.unop x w

def contained (V : Set E) : (SE E).Subcomplex where
  obj a := {x | ∀ w, read x w ∈ V}
  map h := by
    intro x hx
    change ∀ w, read ((SE E).map h x) w ∈ V
    rw [read_map]
    intro w
    exact hx _

def safe (V : Set E) (shift:E) : (SE E).Subcomplex where
  obj a := {x | ∃ c:E, ∃ r:ℝ, ‖shift‖<r ∧ (∀ w,read x w∈Metric.ball c r) ∧ Metric.ball c (2*r)⊆V}
  map h := by
    intro x hx
    obtain ⟨c,r,hr,hx,hs⟩ := hx
    refine ⟨c,r,hr,?_,hs⟩
    rw [read_map]
    intro w
    exact hx _

theorem safe_mono {V W:Set E} (hVW:V⊆W) (shift:E) : safe V shift ≤ safe W shift := by
  intro a x hx
  obtain ⟨c,r,hr,hx,hs⟩ := hx
  exact ⟨c,r,hr,hx,hs.trans hVW⟩

theorem contained_mono {V W:Set E} (hVW:V⊆W) : contained V ≤ contained W := by
  intro a x hx w
  exact hVW (hx w)

theorem safe_le_contained (V:Set E) (shift:E) : safe V shift ≤ contained V := by
  intro a x hx w
  obtain ⟨c,r,hr,hx,hs⟩ := hx
  apply hs
  apply Metric.ball_subset_ball _ (hx w)
  linarith [norm_nonneg shift]

theorem cylinder_safe (V:Set E) (shift:E) {a:SimplexCategoryᵒᵖ} (x:(SE E).obj a) (hx:x∈(safe V shift).obj a)
    (t:(Δ[1] : SSet.{0}).obj a) (w:Delta a.unop.len) :
    GSTNativeTranslatedCylinder.mix shift x t w∈V := by
  obtain ⟨c,r,hr,hx,hs⟩ := hx
  have hlabel : ∀ i, 0 ≤ label t i ∧ label t i ≤ 1 := by
    intro i
    unfold label
    constructor
    · positivity
    · exact_mod_cast (Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv t).toOrderHom i).isLt)
  have ht := timeWeight_mem_Icc (label t) hlabel w
  apply hs
  exact GSTNativeSafeBallCover.actual_safe_straight (read x) c shift r
    (lt_of_le_of_lt (norm_nonneg _) hr) hx hr w _ ht.1 ht.2

/-- The ambient cylinder genuinely maps the safe subcomplex into the
actual open-subset singular subcomplex, preserving all simplex maps. -/
def raw (V:Set E) (shift:E) : (safe V shift).toFunctor ⨯ Δ[1] ⟶ SE E :=
  Limits.prod.map (safe V shift).ι (𝟙 _) ≫ GSTNativeTranslatedCylinder.K shift

set_option backward.isDefEq.respectTransparency false in
theorem raw_range (V:Set E) (shift:E) : Subfunctor.range (raw V shift) ≤ contained V := by
  intro a y hy
  obtain ⟨z,rfl⟩ := hy
  let x := (Limits.prod.fst : (safe V shift).toFunctor ⨯ Δ[1] ⟶ (safe V shift).toFunctor).app a z
  let t := (Limits.prod.snd : (safe V shift).toFunctor ⨯ Δ[1] ⟶ Δ[1]).app a z
  have hf : ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a
      ((Limits.prod.map (safe V shift).ι (𝟙 (Δ[1] : SSet.{0}))).app a z))=(x.val) := by
    change ((Limits.prod.map (safe V shift).ι (𝟙 _) ≫ (Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E)).app a) z=_
    rw [Limits.prod.map_fst]
    rfl
  have ht : ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a
      ((Limits.prod.map (safe V shift).ι (𝟙 (Δ[1] : SSet.{0}))).app a z))=t := by
    change ((Limits.prod.map (safe V shift).ι (𝟙 _) ≫ (Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1])).app a) z=_
    rw [Limits.prod.map_snd]
    rfl
  change ∀ w, read (((TopCat.of E).toSSetObjEquiv a).symm (GSTNativeTranslatedCylinder.mix shift
      ((Limits.prod.fst : SE E ⨯ Δ[1] ⟶ SE E).app a ((Limits.prod.map (safe V shift).ι (𝟙 _)).app a z))
      ((Limits.prod.snd : SE E ⨯ Δ[1] ⟶ Δ[1]).app a ((Limits.prod.map (safe V shift).ι (𝟙 _)).app a z)))) w∈V
  rw [hf,ht]
  intro w
  exact cylinder_safe V shift x.val x.property t w

def restricted (V:Set E) (shift:E) : (safe V shift).toFunctor ⨯ Δ[1] ⟶ (contained V).toFunctor :=
  Subfunctor.lift (raw V shift) (raw_range V shift)

theorem restricted_ambient (V:Set E) (shift:E) : restricted V shift ≫ (contained V).ι = raw V shift :=
  Subfunctor.lift_ι _ _
#print axioms safe_mono
#print axioms safe_le_contained
#print axioms cylinder_safe
#print axioms restricted_ambient
end GSTNativeSafeSimplicialSubcomplex
