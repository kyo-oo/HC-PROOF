import GSTNativePrimeJetBank
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Localization

/-! A finite bank of genuine localized ideal constraints spreads to a
single principal open from the original scalar base. In the polynomial
family case the common denominator is independent of all parameters. -/
noncomputable section
namespace GSTNativeCommonOpenDescent
open scoped BigOperators

theorem common_away_membership {A B L ι : Type*} [CommRing A] [CommRing B] [CommRing L] [Algebra B L] [Fintype ι]
    (f:A→+*B) (M:Submonoid A) [IsLocalization (M.map f) L]
    (z:ι→B) (J:ι→Ideal B)
    (h:∀i,algebraMap B L (z i) ∈ (J i).map (algebraMap B L)) :
    ∃ g ∈ M, ∀ i, algebraMap B (Localization.Away (f g)) (z i) ∈
      (J i).map (algebraMap B (Localization.Away (f g))) := by
  classical
  have hex : ∀i, ∃ s:A, s∈M ∧ f s*z i∈J i := by
    intro i
    obtain ⟨m,hm,hmz⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (M.map f) L (J i) (z i)).mp (h i)
    obtain ⟨s,hs,rfl⟩ := Submonoid.mem_map.mp hm
    exact ⟨s,hs,hmz⟩
  choose s hs hsz using hex
  let g : A := ∏ i,s i
  refine ⟨g,M.prod_mem (fun i _ =>hs i),fun i =>?_⟩
  have he : (∏ k ∈ Finset.univ.erase i,s k)*s i=g := Finset.prod_erase_mul Finset.univ s (Finset.mem_univ i)
  have hz : f g*z i∈J i := by
    rw [←he,map_mul,mul_assoc]
    exact (J i).mul_mem_left _ (hsz i)
  let φ := algebraMap B (Localization.Away (f g))
  have hu : IsUnit (φ (f g)) := IsLocalization.Away.algebraMap_isUnit (f g)
  apply ((J i).map φ).unit_mul_mem_iff_mem hu |>.mp
  rw [←map_mul]
  exact Ideal.mem_map_of_mem φ hz

/-- Two finite actual generating banks which agree at a scalar localization
already agree on one common original principal-open chart. -/
theorem common_away_equality {A B L ι κ : Type*} [CommRing A] [CommRing B] [CommRing L] [Algebra B L]
    [Fintype ι] [Fintype κ]
    (f:A→+*B) (M:Submonoid A) [IsLocalization (M.map f) L]
    (u:ι→B) (v:κ→B)
    (he:(Ideal.span (Set.range u)).map (algebraMap B L) =
        (Ideal.span (Set.range v)).map (algebraMap B L)) :
    ∃ g ∈ M, (Ideal.span (Set.range u)).map (algebraMap B (Localization.Away (f g))) =
        (Ideal.span (Set.range v)).map (algebraMap B (Localization.Away (f g))) := by
  let S:=Ideal.span (Set.range u)
  let T:=Ideal.span (Set.range v)
  have h : ∀ i:ι⊕κ, algebraMap B L (Sum.elim u v i) ∈
      (Sum.elim (fun _=>T) (fun _=>S) i).map (algebraMap B L) := by
    intro i
    cases i with
    | inl j =>
      change algebraMap B L (u j)∈T.map (algebraMap B L)
      rw [←he]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j,rfl⟩)
    | inr j =>
      change algebraMap B L (v j)∈S.map (algebraMap B L)
      rw [he]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j,rfl⟩)
  obtain ⟨g,hg,hh⟩:=common_away_membership f M (Sum.elim u v) (Sum.elim (fun _=>T) (fun _=>S)) h
  refine ⟨g,hg,le_antisymm ?_ ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hh (Sum.inl j)
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hh (Sum.inr j)

#print axioms common_away_equality
end GSTNativeCommonOpenDescent
