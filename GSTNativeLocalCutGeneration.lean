import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Length
import GSTNativePrimeJetBank

/-! Every finitely generated genuine local prime ideal has a finite affine cut
system, with exactly its actual local minimal generator count. The selected
prime is a minimal prime of the cut and the local scheme length is one.
At a regular local point this count is exactly its codimension.
No prescribed cohomological read or global support-purity is asserted. -/
noncomputable section
namespace GSTNativeLocalCutGeneration
open IsLocalRing
variable {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]

abbrev R := Localization.AtPrime P
abbrev m := maximalIdeal (R P)
abbrev r := (m P).spanFinrank

theorem local_generator_family [IsNoetherianRing (R P)] :
    ∃ x : Fin (r P) → R P, Ideal.span (Set.range x) = m P := by
  classical
  obtain ⟨s,hs,hsp⟩ :=
    (IsNoetherian.noetherian (m P : Submodule (R P) (R P))).exists_span_finset_card_eq_spanFinrank
  let e : Fin (r P) ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  refine ⟨fun i => (e i : R P), ?_⟩
  have he : Set.range (fun i => (e i : R P)) = (s : Set (R P)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).2
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩, by simp⟩
  rw [he]
  exact hsp

theorem clear_generator_family {ι : Type*} (x : ι → R P)
    (hx : Ideal.span (Set.range x) = m P) :
    ∃ v : ι → A, (∀ i, v i ∈ P) ∧
      (Ideal.span (Set.range v)).map (algebraMap A (R P)) = m P := by
  classical
  choose v u hu h using fun i =>
    GSTNativePrimeJetBank.clear_local_denominator P (x i)
  have hxi (i : ι) : x i ∈ m P := hx ▸ Ideal.subset_span ⟨i,rfl⟩
  have hvi (i : ι) : algebraMap A (R P) (v i) ∈ m P := by
    rw [h i]
    exact (m P).mul_mem_left _ (hxi i)
  refine ⟨v, fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff (R P) P (v i)).mp (hvi i), ?_⟩
  rw [Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · exact Ideal.span_le.mpr (fun x h => by rcases h with ⟨i,rfl⟩; exact hvi i)
  · rw [← hx]
    apply Ideal.span_le.mpr
    rintro y ⟨i,rfl⟩
    apply (Ideal.unit_mul_mem_iff_mem _ (hu i)).mp
    rw [← h i]
    exact Ideal.subset_span ⟨i,rfl⟩

theorem minimal_of_unit_local_cut (J : Ideal A) (hJP : J ≤ P)
    (hJ : J.map (algebraMap A (R P)) = m P) :
    P ∈ J.minimalPrimes := by
  refine ⟨⟨inferInstance,hJP⟩, ?_⟩
  intro Q hQ hQP
  haveI : Q.IsPrime := hQ.1
  haveI : (Q.map (algebraMap A (R P))).IsPrime :=
    Ideal.isPrime_map_of_isLocalizationAtPrime P hQP
  have he : Q.map (algebraMap A (R P)) = m P := by
    apply le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime _) 
    change m P ≤ Q.map (algebraMap A (R P))
    rw [← hJ]
    exact Ideal.map_mono hQ.2
  have hunder := Ideal.under_map_of_isLocalizationAtPrime P (S:=R P) hQP
  rw [he] at hunder
  change (maximalIdeal (R P)).under A = Q at hunder
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (R P),
    Ideal.under_map_of_isLocalizationAtPrime P le_rfl] at hunder
  exact hunder.le

theorem localized_cut_length (J : Ideal A)
    (hJ : J.map (algebraMap A (R P)) = m P) :
    Module.length (R P) ((R P) ⧸ J.map (algebraMap A (R P))) = 1 := by
  rw [hJ]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_quot_maximal.mpr
    ⟨m P,inferInstance,⟨LinearEquiv.refl (R P) _⟩⟩

theorem actual_local_cut [IsNoetherianRing (R P)] :
    ∃ v : Fin (r P) → A,
      let J := Ideal.span (Set.range v)
      P ∈ J.minimalPrimes ∧ J.map (algebraMap A (R P)) = m P ∧
      Module.length (R P) ((R P) ⧸ J.map (algebraMap A (R P))) = 1 := by
  obtain ⟨x,hx⟩ := local_generator_family P
  obtain ⟨v,hv,hm⟩ := clear_generator_family P x hx
  refine ⟨v, minimal_of_unit_local_cut P _ (Ideal.span_le.mpr ?_) hm,
    hm, localized_cut_length P _ hm⟩
  rintro _ ⟨i,rfl⟩
  exact hv i

/-- The independently verified local normal count suffices: no separate
regular-local-ring typeclass is needed by the cut construction. -/
theorem actual_counted_local_cut [IsNoetherianRing (R P)] (p : ℕ)
    (hr : r P = p) :
    ∃ v : Fin p → A,
      let J := Ideal.span (Set.range v)
      P ∈ J.minimalPrimes ∧ J.map (algebraMap A (R P)) = m P ∧
      Module.length (R P) ((R P) ⧸ J.map (algebraMap A (R P))) = 1 := by
  rw [← hr]
  exact actual_local_cut P

theorem actual_regular_local_cut [IsRegularLocalRing (R P)] (p : ℕ)
    (hd : ringKrullDim (R P) = p) :
    ∃ v : Fin p → A,
      let J := Ideal.span (Set.range v)
      P ∈ J.minimalPrimes ∧ J.map (algebraMap A (R P)) = m P ∧
      Module.length (R P) ((R P) ⧸ J.map (algebraMap A (R P))) = 1 := by
  have hr : r P = p := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R:=R P)
    rw [hd] at h
    exact_mod_cast h
  rw [← hr]
  exact actual_local_cut P

#print axioms actual_local_cut
#print axioms actual_counted_local_cut
#print axioms actual_regular_local_cut
end GSTNativeLocalCutGeneration
