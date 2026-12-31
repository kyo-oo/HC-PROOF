import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
/-! Local pivot residual certificates for the forced-support native matrix.
Global columns, pivot existence, genuine conormal and actual scheme grade
are independently proved in the accompanying research. Research draft,
uncompiled. -/
namespace GSTNativeForcedSupport
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Multiplication by a unit cannot hide a defining ideal generator. -/
theorem mem_of_unit_residual (J : Ideal R) (f u : R)
    (hu : IsUnit u) (hf : f*u ∈ J) : f ∈ J := by
  obtain ⟨v, rfl⟩ := hu
  have h := J.mul_mem_left (↑v⁻¹ : R) hf
  have he : (↑v⁻¹ : R) * (f * (↑v : R)) = f := by
    calc
      _ = f * ((↑v⁻¹ : R) * (↑v : R)) := by ac_rfl
      _ = f := by simp
  exact he ▸ h

/-- Each annihilator column has a residual containing a generator times a
unit. Hence the whole actual support ideal is in the pivot-minor ideal. -/
theorem forced_ideal_le {I : Type*} (J : Ideal R) (f u : I → R)
    (hu : ∀ i, IsUnit (u i)) (h : ∀ i, f i*u i ∈ J) :
    Ideal.span (Set.range f) ≤ J := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact mem_of_unit_residual J (f i) (u i) (hu i) (h i)

/-- Once the true support ideal is contained, exact quotient pivot
equations lift to the actual local ideal, not merely its radical. -/
theorem exact_quotient_pivot (q : R →+* S) (J : Ideal R) (D : Ideal S)
    (hker : ∀ x, q x = 0 → x ∈ J)
    (hmap : ∀ x ∈ J, q x ∈ D)
    (hlift : ∀ y ∈ D, ∃ x ∈ J, q x = y) :
    J = Ideal.comap q D := by
  ext x
  change x ∈ J ↔ q x ∈ D
  constructor
  · exact hmap x
  · intro hx
    obtain ⟨a,ha,he⟩ := hlift (q x) hx
    have hk : x - a ∈ J := by
      apply hker
      rw [map_sub, he, sub_self]
    have hh := J.add_mem hk ha
    simpa using hh

end GSTNativeForcedSupport
