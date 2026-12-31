import GSTNativeAllGradeBranchSelector

/-! Actual finite generic branch bank of an arbitrary closed support,
without imposing purity or a grade filter. -/
noncomputable section
namespace GSTNativeActualMixedBranchBank
open AlgebraicGeometry TopologicalSpace GSTNativeAllGradeBranchSelector
open GSTNativeSupportIncidenceNavigation
attribute [local instance] Classical.decEq
universe u
variable {X : Scheme.{u}} [IsNoetherian X]

def mixedSet (I : X.IdealSheafData) : Set X :=
  (Subtype.val : ↥(I.support : Set X) → X) '' genericPoints (I.support : Set X)

theorem mixedFinite (I : X.IdealSheafData) : (mixedSet I).Finite := by
  let D := (I.support : Set X)
  letI : QuasiSober D := I.support.isClosed.isClosedEmbedding_subtypeVal.quasiSober
  exact (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image _

def mixedBank (I : X.IdealSheafData) : Finset X := (mixedFinite I).toFinset

theorem mem_mixedBank (I : X.IdealSheafData) (x : X) :
    x ∈ mixedBank I ↔ x ∈ mixedSet I := Set.Finite.mem_toFinset _

theorem actual_support_decomposes (I : X.IdealSheafData) :
    (I.support : Set X) = ⋃ x ∈ mixedBank I, closure ({x}:Set X) := by
  apply le_antisymm
  · intro y hy
    let D := (I.support : Set X)
    letI : QuasiSober D := I.support.isClosed.isClosedEmbedding_subtypeVal.quasiSober
    let y' : D := ⟨y,hy⟩
    let C : irreducibleComponents D :=
      ⟨irreducibleComponent y',irreducibleComponent_mem_irreducibleComponents y'⟩
    let z : genericPoints D := genericPoints.ofComponent C
    have hz : y' ∈ closure ({(z : D)} : Set D) := by
      rw [(genericPoints.isGenericPoint_ofComponent C).def]
      exact mem_irreducibleComponent
    let x : X := ((z : D) : X)
    have hbank : x ∈ mixedBank I := (mem_mixedBank I x).mpr ⟨z,z.property,rfl⟩
    have hmap : (Subtype.val : D → X) '' closure ({(z : D)} : Set D) =
        closure ({x} : Set X) := by
      rw [← I.support.isClosed.isClosedEmbedding_subtypeVal.closure_image_eq,Set.image_singleton]
    simp only [Set.mem_iUnion]
    exact ⟨x,hbank,by rw [← hmap]; exact ⟨y',hz,rfl⟩⟩
  · intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    obtain ⟨z,_,rfl⟩ := (mem_mixedBank I x).mp hx
    exact closure_minimal (Set.singleton_subset_iff.mpr z.property) I.support.isClosed hxy

theorem mixed_antichain (I : X.IdealSheafData) {x y : X}
    (hx : x ∈ mixedBank I) (hy : y ∈ mixedBank I)
    (hxy : x ∈ closure ({y}:Set X)) : x = y := by
  obtain ⟨u,hu,rfl⟩ := (mem_mixedBank I x).mp hx
  obtain ⟨v,hv,rfl⟩ := (mem_mixedBank I y).mp hy
  have hsp : v ⤳ u := (subtype_specializes_iff v u).mpr (specializes_iff_mem_closure.mpr hxy)
  have hsub : closure ({u} : Set (I.support : Set X)) ⊆ closure ({v} : Set (I.support : Set X)) :=
    closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp)) isClosed_closure
  change Maximal IsIrreducible (closure ({u} : Set (I.support : Set X))) at hu
  have hrev := hu.2 (IsIrreducible.closure (isIrreducible_singleton : IsIrreducible ({v} : Set (I.support : Set X)))) hsub
  have hsp' : u ⤳ v := specializes_iff_mem_closure.mpr (hrev (subset_closure (Set.mem_singleton v)))
  exact inseparable_iff_eq.mp (((subtype_specializes_iff u v).mp hsp').antisymm ((subtype_specializes_iff v u).mp hsp))

/-- Actual selection of any subset of the genuine mixed-grade bank. -/
theorem actual_select {X : Scheme.{0}} [IsNoetherian X] (I : X.IdealSheafData)
    (T : Finset X) (hT : T ⊆ mixedBank I) :
    ∃ A : X.IdealSheafData,
      ((destroy I A).support : Set X) = ⋃ x ∈ T, closure ({x}:Set X) :=
  select_antichain I (mixedBank I) T hT (actual_support_decomposes I)
    (fun _ hx _ hy hxy => mixed_antichain I hx hy hxy)

#print axioms actual_support_decomposes
#print axioms mixed_antichain
#print axioms actual_select
end GSTNativeActualMixedBranchBank
