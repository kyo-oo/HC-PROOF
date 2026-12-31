import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeNonreducedMaskSaturation
variable {R : Type*} [CommRing R]

/-- Retain the original scheme structure on an actual principal open and
take its schematic closure. This does not replace multiplicities by one. -/
def saturation (J : Ideal R) (m : R) : Ideal R :=
  Ideal.comap (algebraMap R (Localization.Away m))
    (Ideal.map (algebraMap R (Localization.Away m)) J)

theorem mem_saturation (J : Ideal R) (m x : R) :
    x ∈ saturation J m ↔ ∃ n : ℕ, m^n*x ∈ J := by
  rw [saturation, Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers m)]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨n,rfl⟩ := ha
    exact ⟨n,h⟩
  · rintro ⟨n,hn⟩
    exact ⟨m^n,⟨n,rfl⟩,hn⟩

theorem original_le_saturation (J : Ideal R) (m : R) :
    J ≤ saturation J m := by
  intro x hx
  exact (mem_saturation J m x).mpr ⟨0,by simpa using hx⟩

/-- At retained actual primes the mask is a unit, hence every original
localized ideal, quotient, and multiplicity is preserved exactly. -/
theorem retained_local_ideal (J : Ideal R) (m : R) (P : Ideal R) [P.IsPrime]
    (hm : m ∉ P) :
    (saturation J m).map (algebraMap R (Localization.AtPrime P)) =
      J.map (algebraMap R (Localization.AtPrime P)) := by
  apply le_antisymm _ (Ideal.map_mono (original_le_saturation J m))
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  obtain ⟨n,hn⟩ := (mem_saturation J m x).mp hx
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime P)) hn
  rw [map_mul,map_pow] at h
  have hu : IsUnit (algebraMap R (Localization.AtPrime P) m) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨m,hm⟩ : P.primeCompl)
  exact (Ideal.unit_mul_mem_iff_mem _ (hu.pow n)).mp h

/-- A mask already nilpotent modulo the local ideal is killed, not
mistaken for a simple surviving component. -/
theorem nilpotent_mask_removed (J : Ideal R) (m : R)
    (hn : ∃ n : ℕ, m^n ∈ J) : saturation J m = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨n,h⟩ := hn
  exact (mem_saturation J m 1).mpr ⟨n,by simpa using h⟩

/-- Saturation is not sensitive to a change of trivializing local unit. -/
theorem unit_change (J : Ideal R) (m u : R) (hu : IsUnit u) :
    saturation J (u*m) = saturation J m := by
  ext x
  simp only [mem_saturation]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [mul_pow,mul_assoc] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (hu.pow n)).mp h
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [mul_pow,mul_assoc]
    exact J.mul_mem_left _ h

#print axioms mem_saturation
#print axioms retained_local_ideal
#print axioms nilpotent_mask_removed
#print axioms unit_change
end GSTNativeNonreducedMaskSaturation
