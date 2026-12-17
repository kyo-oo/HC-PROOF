import GSTOwnerExoticGluing

/-!
# The exotic satellite CONSTRUCTED (round-3, obligation E)
The satellite is the corrected read (id - E) for a nilpotent defect
operator E. Source-completeness is PROVEN by the owner's nilpotent
telescope (surjective_return_of_nilpotent), not assumed. The charge
vanishing is proven from the defect-carries-the-charge law.
-/

noncomputable section
namespace GSTExoticSpaceConstruction
open GSTOwnerExoticGluing

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- The satellite (corrected) read: the telescope-invertible correction. -/
def satelliteRead (E : B →ₗ[ℚ] B) : B →ₗ[ℚ] B := LinearMap.id - E

/-- **THE NONCIRCULAR SOURCE MECHANISM.** The corrected read is surjective
by nilpotence — the owner's finite telescope, not an assumption. -/
theorem satellite_sources (E : B →ₗ[ℚ] B) (hn : IsNilpotent E) :
    Function.Surjective (satelliteRead E) :=
  surjective_return_of_nilpotent E hn

/-- The charge vanishing: when the defect carries the charge exactly
(the defect-amplification law, the named geometric input), the corrected
read is charge-free. -/
theorem satellite_charge_vanishes (E : B →ₗ[ℚ] B)
    {T : Type*} [AddCommGroup T] (delta : B →+ T)
    (hcarry : ∀ b, delta (E b) = delta b) (b : B) :
    delta (satelliteRead E b) = 0 := by
  have : satelliteRead E b = b - E b := by
    simp [satelliteRead, LinearMap.sub_apply, LinearMap.id_apply]
  rw [this, map_sub, hcarry, sub_self]

end GSTExoticSpaceConstruction
end -- noncomputable section

/-! ## Receipts (round-3, obligation E-1)
`#check` + `#print axioms` for the three delivered declarations.
Printed by `lake build` (comparator V5 gate). `satellite_sources`
consumes the owner's nilpotent telescope, so its axiom set must be the
standard Mathlib triad (propext, Quot.sound, Classical.choice) — any
`sorryAx` here means the telescope chain upstream is broken. -/

#check @GSTExoticSpaceConstruction.satelliteRead
#check @GSTExoticSpaceConstruction.satellite_sources
#check @GSTExoticSpaceConstruction.satellite_charge_vanishes

#print axioms GSTExoticSpaceConstruction.satelliteRead
#print axioms GSTExoticSpaceConstruction.satellite_sources
#print axioms GSTExoticSpaceConstruction.satellite_charge_vanishes
