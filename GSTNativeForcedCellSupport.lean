import GSTNativeForcedSupport
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.AtPrime.Basic
open scoped BigOperators
namespace GSTNativeForcedCellSupport
open GSTNativeForcedSupport
variable {R S I A : Type*} [CommRing R] [CommRing S]

theorem forced_radical (P J : Ideal R) (x u : I → R) (w : I → ℕ)
    (hP : P.IsPrime) (hx : Ideal.span (Set.range x) = P) (hJP : J ≤ P)
    (hu : ∀ i, IsUnit (u i)) (h : ∀ i, x i ^ w i * u i ∈ J) : J.radical = P := by
  apply le_antisymm
  · calc
      J.radical ≤ P.radical := Ideal.radical_mono hJP
      _ = P := hP.radical
  · rw [← hx]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_radical_iff.mpr ⟨w i, mem_of_unit_residual J (x i ^ w i) (u i) (hu i) (h i)⟩

theorem radical_prime_locus (J P Q : Ideal R) (hQ : Q.IsPrime)
    (hr : J.radical = P) : J ≤ Q ↔ P ≤ Q := by
  rw [← hr]
  exact hQ.radical_le_iff.symm

theorem product_prime_locus (s : Finset A) (J P : A → Ideal R) (Q : Ideal R)
    (hQ : Q.IsPrime) (hr : ∀ a ∈ s, (J a).radical = P a) :
    (∏ a ∈ s, J a) ≤ Q ↔ ∃ a ∈ s, P a ≤ Q := by
  rw [hQ.prod_le]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (radical_prime_locus (J a) (P a) Q hQ (hr a ha)).mp h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (radical_prime_locus (J a) (P a) Q hQ (hr a ha)).mpr h⟩

theorem exact_cell_height (J P Q : Ideal R) [P.IsPrime] [P.FiniteHeight]
    (hQ : Q.IsPrime) (hr : J.radical = P) (hh : Q.height ≤ P.height) :
    J ≤ Q ↔ Q = P := by
  constructor
  · intro h
    exact (Ideal.eq_of_le_of_height_le P ((radical_prime_locus J P Q hQ hr).mp h) hh).symm
  · intro h
    subst Q
    exact (radical_prime_locus J P P inferInstance hr).mpr le_rfl

theorem map_top_of_no_cell (φ : R →+* S) (J Q : Ideal R)
    (hnot : ¬ J ≤ Q) (hunit : ∀ x, x ∉ Q → IsUnit (φ x)) :
    Ideal.map φ J = ⊤ := by
  obtain ⟨x, hx, hxQ⟩ := SetLike.not_le_iff_exists.mp hnot
  exact (Ideal.map φ J).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem φ hx) (hunit x hxQ)

theorem selected_stalk_product (φ : R →+* S) (s : Finset A) (J : A → Ideal R)
    (Q : Ideal R) (j : A) (hj : j ∈ s)
    (hunit : ∀ x, x ∉ Q → IsUnit (φ x))
    (hnot : ∀ a ∈ s, a ≠ j → ¬ J a ≤ Q) :
    Ideal.map φ (∏ a ∈ s, J a) = Ideal.map φ (J j) := by
  classical
  calc
    _ = ∏ a ∈ s, Ideal.map φ (J a) := map_prod (Ideal.mapHom φ) J s
    _ = Ideal.map φ (J j) := by
      apply Finset.prod_eq_single j
      · intro a ha hne
        rw [Ideal.one_eq_top]
        exact map_top_of_no_cell φ (J a) Q (hnot a ha hne) hunit
      · intro hn
        exact False.elim (hn hj)

theorem selected_actual_stalk_product (s : Finset A) (J : A → Ideal R)
    (Q : Ideal R) [Q.IsPrime] (j : A) (hj : j ∈ s)
    (hnot : ∀ a ∈ s, a ≠ j → ¬ J a ≤ Q) :
    Ideal.map (algebraMap R (Localization.AtPrime Q)) (∏ a ∈ s, J a) =
      Ideal.map (algebraMap R (Localization.AtPrime Q)) (J j) := by
  apply selected_stalk_product _ s J Q j hj _ hnot
  intro x hx
  exact IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨x, hx⟩
/-- The precise finite grade-p prime locus of the whole product:
every containing prime of the selected height is one of the given cells. -/
theorem product_exact_height_locus (s : Finset A) (J P : A → Ideal R)
    (Q : Ideal R) (hQ : Q.IsPrime)
    (hp : ∀ a ∈ s, (P a).IsPrime)
    (hf : ∀ a ∈ s, (P a).FiniteHeight)
    (hr : ∀ a ∈ s, (J a).radical = P a)
    (hh : ∀ a ∈ s, Q.height ≤ (P a).height) :
    (∏ a ∈ s, J a) ≤ Q ↔ ∃ a ∈ s, Q = P a := by
  rw [product_prime_locus s J P Q hQ hr]
  constructor
  · rintro ⟨a, ha, hle⟩
    letI : (P a).IsPrime := hp a ha
    letI : (P a).FiniteHeight := hf a ha
    exact ⟨a, ha, (Ideal.eq_of_le_of_height_le (P a) hle (hh a ha)).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, le_rfl⟩

/-- Distinct, same-height radical cells preserve the entire local defining
ideal at each selected actual prime. Deeper intersections are allowed. -/
theorem same_height_selected_actual_stalk (s : Finset A) (J P : A → Ideal R)
    (j : A) (hj : j ∈ s)
    (hp : ∀ a ∈ s, (P a).IsPrime)
    (hf : ∀ a ∈ s, (P a).FiniteHeight)
    (hr : ∀ a ∈ s, (J a).radical = P a)
    (hh : ∀ a ∈ s, (P j).height ≤ (P a).height)
    (hd : ∀ a ∈ s, a ≠ j → P a ≠ P j) :
    letI : (P j).IsPrime := hp j hj
    Ideal.map (algebraMap R (Localization.AtPrime (P j))) (∏ a ∈ s, J a) =
      Ideal.map (algebraMap R (Localization.AtPrime (P j))) (J j) := by
  letI : (P j).IsPrime := hp j hj
  apply selected_actual_stalk_product s J (P j) j hj
  intro a ha hne hle
  letI : (P a).IsPrime := hp a ha
  letI : (P a).FiniteHeight := hf a ha
  exact hd a ha hne
    ((exact_cell_height (J a) (P a) (P j) (hp j hj) (hr a ha) (hh a ha)).mp hle).symm

end GSTNativeForcedCellSupport

#print axioms GSTNativeForcedCellSupport.forced_radical
#print axioms GSTNativeForcedCellSupport.product_prime_locus
#print axioms GSTNativeForcedCellSupport.exact_cell_height
#print axioms GSTNativeForcedCellSupport.selected_actual_stalk_product
#print axioms GSTNativeForcedCellSupport.same_height_selected_actual_stalk

#print axioms GSTNativeForcedCellSupport.product_exact_height_locus
