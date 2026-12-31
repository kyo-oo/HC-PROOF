import GSTNativeIncidenceBranchBank

noncomputable section
namespace GSTNativeNonproperBranchSelector
open AlgebraicGeometry TopologicalSpace GSTNativeIncidenceBranchBank
universe u
variable {X : Scheme.{u}}

/-- Actual reduced union of two closed scheme support loci. -/
def join (A B : X.IdealSheafData) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(A.support : Set X) ∪ (B.support : Set X), A.support.isClosed.union B.support.isClosed⟩

theorem support_join (A B : X.IdealSheafData) :
    ((join A B).support : Set X) = (A.support : Set X) ∪ (B.support : Set X) := by
  ext x
  simp [join]

theorem collision_join_join (A B C : X.IdealSheafData) :
    collision (join A B) (join A C) = (A.support : Set X) ∪ collision B C := by
  rw [collision, support_join, support_join]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, collision]
  tauto

/-- The true generic-point bank equals maximal generalizations
in the original scheme. -/
theorem branch_iff_maximal (I J : X.IdealSheafData) (p : ℕ) (x : X) :
    x ∈ branchSet I J p ↔ x ∈ collision I J ∧ Order.coheight x = p ∧
      ∀ y ∈ collision I J, x ≤ y → y = x := by
  constructor
  · rintro ⟨u,hu,rfl,hp⟩
    refine ⟨u.property,hp,?_⟩
    intro y hy hle
    let v : collision I J := ⟨y,hy⟩
    have hsp : v ⤳ u := (subtype_specializes_iff v u).mpr (Scheme.le_iff_specializes.mp hle)
    have hsub : closure ({u} : Set (collision I J)) ⊆ closure ({v} : Set (collision I J)) :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp)) isClosed_closure
    change Maximal IsIrreducible (closure ({u} : Set (collision I J))) at hu
    have hrev := hu.2 (IsIrreducible.closure (isIrreducible_singleton : IsIrreducible ({v} : Set (collision I J)))) hsub
    have hsp' : u ⤳ v := specializes_iff_mem_closure.mpr (hrev (subset_closure (Set.mem_singleton v)))
    exact inseparable_iff_eq.mp (((subtype_specializes_iff v u).mp hsp).antisymm ((subtype_specializes_iff u v).mp hsp'))
  · rintro ⟨hx,hp,hmax⟩
    let D := collision I J
    letI : QuasiSober D := (collision_closed I J).isClosedEmbedding_subtypeVal.quasiSober
    let u : D := ⟨x,hx⟩
    let C : irreducibleComponents D := ⟨irreducibleComponent u,irreducibleComponent_mem_irreducibleComponents u⟩
    let z : genericPoints D := genericPoints.ofComponent C
    have hsp : ((z : D) : X) ⤳ x := (subtype_specializes_iff (z : D) u).mp
      ((genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent)
    have he : ((z : D) : X) = x := hmax _ (z : D).property (Scheme.le_iff_specializes.mpr hsp)
    have he' : (z : D) = u := Subtype.ext he
    exact ⟨u,he' ▸ z.property,rfl,hp⟩

/-- If the common mask has no maximal point of grade p, the nonproper
collision selects exactly the original grade-p branches outside the mask. -/
theorem selected_branch_set (A B C : X.IdealSheafData) (p : ℕ)
    (hmask : ∀ x ∈ A.support, Order.coheight x = p → ∃ y ∈ A.support, x < y) :
    branchSet (join A B) (join A C) p = branchSet B C p \ (A.support : Set X) := by
  ext x
  simp only [Set.mem_sdiff,branch_iff_maximal,collision_join_join]
  constructor
  · rintro ⟨hx,hp,hm⟩
    have hnot : x ∉ A.support := by
      intro hA
      obtain ⟨y,hy,hlt⟩ := hmask x hA hp
      exact (ne_of_lt hlt) (hm y (Or.inl hy) hlt.le).symm
    exact ⟨⟨hx.resolve_left hnot,hp,fun y hy hle => hm y (Or.inr hy) hle⟩,hnot⟩
  · rintro ⟨⟨hx,hp,hm⟩,hnot⟩
    refine ⟨Or.inr hx,hp,?_⟩
    intro y hy hle
    rcases hy with hy | hy
    · have hs : x ∈ closure ({y} : Set X) := specializes_iff_mem_closure.mp (Scheme.le_iff_specializes.mp hle)
      exact False.elim (hnot ((closure_minimal (Set.singleton_subset_iff.mpr hy) A.support.isClosed) hs))
    · exact hm y hy hle

theorem lower_grade_mask (A : X.IdealSheafData) (p : ℕ) (S : Finset X)
    (hgrade : ∀ y ∈ S, Order.coheight y < p)
    (hcover : (A.support : Set X) ⊆ ⋃ y ∈ S, closure ({y} : Set X))
    (hinside : ∀ y ∈ S, y ∈ A.support) :
    ∀ x ∈ A.support, Order.coheight x = p → ∃ y ∈ A.support, x < y := by
  intro x hx hp
  have hc := hcover hx
  simp only [Set.mem_iUnion] at hc
  obtain ⟨y,hy,hxy⟩ := hc
  have hle : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hxy)
  refine ⟨y,hinside y hy,?_⟩
  rw [lt_iff_le_not_ge]
  refine ⟨hle,?_⟩
  intro hge
  have he : x = y := inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle))
  have hh := hgrade y hy
  rw [← he,hp] at hh
  exact (lt_irrefl _ hh)

#print axioms branch_iff_maximal
#print axioms selected_branch_set
#print axioms lower_grade_mask
end GSTNativeNonproperBranchSelector
