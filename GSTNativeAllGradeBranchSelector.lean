import GSTNativeSupportIncidenceNavigation
noncomputable section
namespace GSTNativeAllGradeBranchSelector
open AlgebraicGeometry TopologicalSpace GSTNativeSupportIncidenceNavigation GSTNativeCoherentIdealPulse
universe u
variable {X : Scheme.{u}}

theorem destroy_exact_bank (I A : X.IdealSheafData) (S T : Finset X)
    (hTS : T ⊆ S)
    (hbank : (I.support : Set X) = ⋃ x ∈ S, closure ({x} : Set X))
    (hmask : ∀ x ∈ S, x ∉ A.support ↔ x ∈ T) :
    ((destroy I A).support : Set X) = ⋃ x ∈ T, closure ({x} : Set X) := by
  classical
  rw [support_destroy]
  apply le_antisymm
  · apply closure_minimal _ (isClosed_biUnion_finset (fun _ _ => isClosed_closure))
    intro y hy
    have hb := hy.1
    rw [hbank] at hb
    simp only [Set.mem_iUnion] at hb ⊢
    obtain ⟨x,hx,hxy⟩ := hb
    have hnot : x ∉ A.support := by
      intro hh
      exact hy.2 (closure_minimal (Set.singleton_subset_iff.mpr hh) A.support.isClosed hxy)
    exact ⟨x,(hmask x hx).mp hnot,hxy⟩
  · intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    have hxs : x ∈ S := hTS hx
    have hxi : x ∈ I.support := by
      change x ∈ (I.support : Set X)
      rw [hbank]
      simp only [Set.mem_iUnion]
      exact ⟨x,hxs,subset_closure (Set.mem_singleton x)⟩
    have hn := (hmask x hxs).mpr hx
    have hs : ({x} : Set X) ⊆ (I.support : Set X) \ (A.support : Set X) :=
      Set.singleton_subset_iff.mpr ⟨hxi,hn⟩
    exact (closure_mono hs) hxy

theorem select_antichain {X : Scheme.{0}} (I : X.IdealSheafData) (S T : Finset X)
    (hTS : T ⊆ S)
    (hbank : (I.support : Set X) = ⋃ x ∈ S, closure ({x} : Set X))
    (hanti : ∀ x ∈ S, ∀ y ∈ S, x ∈ closure ({y}:Set X) → x=y) :
    ∃ A : X.IdealSheafData,
      ((destroy I A).support : Set X) = ⋃ x ∈ T, closure ({x}:Set X) := by
  classical
  refine ⟨finiteBankPulse X (S \ T), destroy_exact_bank I _ S T hTS hbank ?_⟩
  intro x hx
  change x ∉ ((finiteBankPulse X (S \ T)).support : Set X) ↔ x ∈ T
  rw [finiteBankPulse_support]
  change x ∉ (⋃ y ∈ S \ T, closure ({y}:Set X)) ↔ x ∈ T
  simp only [Set.mem_iUnion]
  constructor
  · intro h
    by_contra hn
    exact h ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩,subset_closure (Set.mem_singleton x)⟩
  · rintro ht ⟨y,hy,hxy⟩
    have he := hanti x hx y (Finset.mem_sdiff.mp hy).1 hxy
    exact (Finset.mem_sdiff.mp hy).2 (he ▸ ht)

#print axioms destroy_exact_bank
#print axioms select_antichain
end GSTNativeAllGradeBranchSelector
