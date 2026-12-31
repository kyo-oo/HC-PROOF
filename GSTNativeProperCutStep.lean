import GSTNativeOrdinaryCutGrade
import GSTNativeActualMixedBranchBank
import GSTNativeGlobalProperCutAvoidance

/-! One true proper-cut extension on the original projective scheme:
a new homogeneous row avoids all genuine previous generic components.
No Hodge detector or class independence is required. -/
noncomputable section
namespace GSTNativeProperCutStep
open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace
open GSTNativeLinearAxisChart GSTNativeHomogeneousCutGeneration
open GSTNativeOrdinaryCutGrade GSTNativeActualMixedBranchBank
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Field K] [Infinite K] [Finite σ]
variable {X : Scheme.{u}} [IsNoetherian X]
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

def supportIdeal {ι : Type*} (F : ι → MvPolynomial σ K) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨globalCut e F,globalCut_closed e F⟩

theorem supportIdeal_support {ι : Type*} (F : ι → MvPolynomial σ K) :
    ((supportIdeal e F).support : Set X) = globalCut e F := by
  ext x
  simp [supportIdeal]

theorem cut_member {ι : Type*} (F : ι → MvPolynomial σ K) (x : X) :
    x ∈ globalCut e F ↔ ∀ i,F i ∈ (e x).asHomogeneousIdeal := by
  change Set.range F ⊆ (e x).asHomogeneousIdeal ↔ _
  constructor
  · intro h i
    exact h (Set.mem_range_self i)
  · intro h z hz
    obtain ⟨i,rfl⟩ := hz
    exact h i

theorem mixed_maximal (I : X.IdealSheafData) {x y : X}
    (hx : x ∈ mixedBank I) (hy : y ∈ I.support) (hxy : x ≤ y) :
    x = y := by
  obtain ⟨v,hv,rfl⟩ := (mem_mixedBank I x).mp hx
  let w : ↥(I.support : Set X) := ⟨y,hy⟩
  have hsp : w ⤳ v := (subtype_specializes_iff w v).mpr (Scheme.le_iff_specializes.mp hxy)
  have hsub : closure ({v} : Set (I.support : Set X)) ⊆ closure ({w} : Set (I.support : Set X)) :=
    closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp)) isClosed_closure
  change Maximal IsIrreducible (closure ({v} : Set (I.support : Set X))) at hv
  have hrev := hv.2 (IsIrreducible.closure (isIrreducible_singleton : IsIrreducible ({w} : Set (I.support : Set X)))) hsub
  have hsp' : v ⤳ w := specializes_iff_mem_closure.mpr (hrev (subset_closure (Set.mem_singleton w)))
  exact inseparable_iff_eq.mp (((subtype_specializes_iff v w).mp hsp').antisymm ((subtype_specializes_iff w v).mp hsp))

theorem cut_generic_grade (f : X ⟶ Spec (.of K)) [Smooth f]
    (N r : ℕ) (F : Fin r → MvPolynomial σ K) (hF : ∀ i,(F i).IsHomogeneous N)
    (hlow : ∀ x ∈ globalCut e F, (r : ℕ∞) ≤ Order.coheight x) :
    ∀ y ∈ mixedBank (supportIdeal e F), Order.coheight y = r := by
  intro y hy
  obtain ⟨z,_,rfl⟩ := (mem_mixedBank _ y).mp hy
  have hcut : (z : X) ∈ globalCut e F := by
    rw [← supportIdeal_support]
    exact z.property
  obtain ⟨w,hw,hle,hgrade⟩ := cut_has_low_generalization e f N r F hF z hcut
  have hw' : w ∈ (supportIdeal e F).support := by
    change w ∈ ((supportIdeal e F).support : Set X)
    rwa [supportIdeal_support]
  have he : (z : X) = w := mixed_maximal _ hy hw' hle
  exact le_antisymm (he ▸ hgrade) (hlow _ hcut)

theorem strict_extension (f : X ⟶ Spec (.of K)) [Smooth f]
    (N r : ℕ) (F : Fin r → MvPolynomial σ K) (hF : ∀ i,(F i).IsHomogeneous N)
    (hlow : ∀ x ∈ globalCut e F, (r : ℕ∞) ≤ Order.coheight x)
    (H : MvPolynomial σ K)
    (havoid : ∀ y ∈ mixedBank (supportIdeal e F), H ∉ (e y).asHomogeneousIdeal) :
    ∀ x ∈ globalCut e (Fin.cons H F), (r+1 : ℕ∞) ≤ Order.coheight x := by
  intro x hx
  have hh := (cut_member e _ x).mp hx
  have hxF : x ∈ globalCut e F := (cut_member e _ _).mpr (fun i => by simpa using hh i.succ)
  have hxI : x ∈ ((supportIdeal e F).support : Set X) := by
    rwa [supportIdeal_support]
  rw [actual_support_decomposes] at hxI
  simp only [Set.mem_iUnion] at hxI
  obtain ⟨y,hy,hxy⟩ := hxI
  have hgrade : Order.coheight y = r := cut_generic_grade e f N r F hF hlow y hy
  have hle : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hxy)
  have hlt : x < y := by
    rw [lt_iff_le_not_ge]
    refine ⟨hle,?_⟩
    intro hge
    have he : x = y := inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle))
    exact havoid y hy (by simpa [he] using hh 0)
  have hfin : Order.coheight y < ⊤ := by simp [hgrade]
  have he := Order.coheight_strictAnti hlt hfin
  rw [hgrade] at he
  simpa only [ENat.coe_add,ENat.coe_one] using (ENat.add_one_le_iff (by simp : (r : ℕ∞) ≠ ⊤)).2 he

#print axioms cut_generic_grade
#print axioms strict_extension
end GSTNativeProperCutStep
