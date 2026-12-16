import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Maps

/-! Formalizes only the local branch split of the GST controlled-excess
construction. Work in the quotient by the already cut directions:
the remaining GST equation is v*w. No geometric realization, purity,
cycle-class transfer, or detection of a primitive class is assumed. -/

namespace GSTNativeLocalExcessBranch

theorem product_dvd_iff_separated {R : Type*} [CommMonoid R]
    (v w z : R) (hsep : ∀ a : R, v ∣ w * a → v ∣ a) :
    v * w ∣ z ↔ v ∣ z ∧ w ∣ z := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨w * a, by ac_rfl⟩, ⟨v * a, by ac_rfl⟩⟩
  · rintro ⟨hv, a, rfl⟩
    obtain ⟨b, rfl⟩ := hsep a hv
    exact ⟨b, by ac_rfl⟩

/-- The controlled-excess GST incidence has exactly this two-ideal
decomposition once the separated normal coordinates are provided.
Comapping by a quotient amounts to restoring the already cut directions. -/
theorem branch_ideal_split {R : Type*} [CommRing R] (v w : R)
    (hsep : ∀ a : R, v ∣ w * a → v ∣ a) :
    Ideal.span ({v * w} : Set R) =
      Ideal.span ({v} : Set R) ⊓ Ideal.span ({w} : Set R) := by
  ext z
  change z ∈ Ideal.span ({v * w} : Set R) ↔
    z ∈ Ideal.span ({v} : Set R) ∧ z ∈ Ideal.span ({w} : Set R)
  simp only [Ideal.mem_span_singleton]
  exact product_dvd_iff_separated v w z hsep

theorem branch_ideal_split_pullback {S R : Type*} [CommRing S] [CommRing R]
    (q : S →+* R) (v w : R) (hsep : ∀ a : R, v ∣ w * a → v ∣ a) :
    Ideal.comap q (Ideal.span ({v * w} : Set R)) =
      Ideal.comap q (Ideal.span ({v} : Set R)) ⊓
        Ideal.comap q (Ideal.span ({w} : Set R)) := by
  ext z
  change q z ∈ Ideal.span ({v * w} : Set R) ↔
    q z ∈ Ideal.span ({v} : Set R) ∧ q z ∈ Ideal.span ({w} : Set R)
  simp only [Ideal.mem_span_singleton]
  exact product_dvd_iff_separated v w (q z) hsep

#print axioms branch_ideal_split
#print axioms branch_ideal_split_pullback

end GSTNativeLocalExcessBranch
