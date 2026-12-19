/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTIntegralCycleBirth
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# R4-A-3r — SATURATED SEPARATION (the ℓ-multiplication killer)

## The obligation (BRIEF "FAILURE PATTERNS", `hsep` entry)

`hsep`-style separation laws are refuted by scalar multiplication: for a
cycle `a`, the multiple `ell • a` has the SAME rational span as `a` but its
read is `red (ell • a) = ell • red a = 0` (ℓ-torsion), so any law transferring
rational-span membership to read equality forces every read to vanish
(`GSTIntegralCycleBirth.naive_separation_forces_read_zero`, proven in the
corpus).  The BRIEF's prescribed repair: saturated lattices.

## Paper mathematics

Fix an integral cycle lattice `L : IntegralCycleLattice V p ell c`
(`GSTIntegralCycleBirth.lean:98`) and an old subgroup `H : AddSubgroup L.Λ`
(the integrally old cycles).  No coefficient layer is rationalized anywhere.

**(1) Saturation.**  `Saturated H` says: if some NONZERO integer multiple of
`a` is integrally old, then `a` is integrally old:
`∀ a, (∃ q : ℤ, q ≠ 0 ∧ q • a ∈ H) → a ∈ H`.
This is a pure integrality condition on the source lattice — it is the
ℓ-multiplication KILLER: since `ell ≠ 0` (primality), membership
`(ell : ℤ) • a ∈ H` forces `a ∈ H`.  Consequently, for a cycle that is NOT
old, its ℓ-multiple is NOT old either (`saturated_ell_multiple_notMem`):
the scalar-multiplication trick CANNOT enter a saturated old subgroup.
This is exactly the separation the refuted `hsep` wanted, at the correct
integral layer.  (The task's alternative draft — saturation through the
rational landing `iota` and `Submodule.span ℚ` — is deliberately NOT used:
the integral form is strictly simpler, needs no ℚ-layer, and is the form the
repaired newness law's `hsep_sat` gate consumes.)

**(2) The residual quotient read.**  Because the lattice is abelian, every
subgroup is normal and the quotients `L.Λ ⧸ H` and `L.B ⧸ H.map L.red` exist
unconditionally.  The read `red : L.Λ →+ L.B` does NOT kill `H`, so it does
not descend to `L.B` — but it DOES descend to the quotient by the image:
`QuotientRead L H : (L.Λ ⧸ H) →+ (L.B ⧸ H.map L.red)`, constructed by
`QuotientAddGroup.lift` applied to `(QuotientAddGroup.mk' (H.map L.red)).comp
L.red` (which kills `H` by construction: old cycles read into the old read
image).  The constructed map satisfies the composition law
`bar ∘ QuotientAddGroup.mk = QuotientAddGroup.mk ∘ red`
(`QuotientRead_comp_apply`, hom form `QuotientRead_comp_eq`).  Note the
construction uses NO ℓ-torsion (`hB`) and NO named input — it is pure
additive structure.

**(3) The honest newness transfer.**  On the quotient:
* old cycles read to zero: `x ∈ H → bar (mk x) = 0`
  (`bar_mk_eq_zero_of_mem`);
* if the read of `x` avoids the old read image
  `L.red x ∉ AddMonoidHom.range (L.red.comp H.subtype)`
  (equivalently `L.red x ∉ H.map L.red`), then `bar (mk x) ≠ 0`
  (`bar_mk_ne_zero_of_notMem`).

HONESTY NOTE (why the second law keeps the read-avoidance hypothesis): from
`bar (mk x) = 0` one gets ONLY `L.red x ∈ H.map L.red`, i.e. some old cycle
with the SAME read as `x` — saturation of `H` cannot improve this to
`x ∈ H` (the read can be non-injective), so no `bar (mk x) ≠ 0` conclusion
from `x ∉ H` alone is claimed.  The task-interface hypotheses
`Saturated H` and `x ∉ H` are retained in `bar_mk_ne_zero_of_notMem` for
signature compatibility; mathematically the read-avoidance hypothesis alone
carries the conclusion (documented in the proof).

## What is discharged / what is consumed

* Constructed objects: `Saturated`, `QuotientRead`.
* Theorems discharged: `saturation_blocks_ell_trick`,
  `saturated_ell_multiple_notMem`, `QuotientRead_comp_apply`,
  `QuotientRead_comp_eq`, `bar_mk_eq_zero_of_mem`,
  `bar_mk_ne_zero_of_notMem`.
* Named inputs consumed: NONE (no `hexact`, no `hcarry`, no `hfold`); this
  module SUPPLIES the saturation device for the `hsep_sat`-style gates of
  the repaired newness law (`GSTIntegralCycleBirth.new_integral_cycle_not_in_old_span`).
* Mathlib names grep-verified in the pinned rc2 tree
  (`/tmp/mathlib-rc2/full`): `QuotientAddGroup.lift` / `mk'` / `mk` /
  `lift_mk'` / `eq_zero_iff` (`Mathlib.GroupTheory.QuotientGroup.Defs`;
  usages at `Algebra/Category/Grp/Colimits.lean:92`,
  `Algebra/Homology/HomotopyCategory/HomComplexCohomology.lean:100`,
  `Algebra/Homology/ShortComplex/Ab.lean:70`),
  `AddSubgroup.map` / `mem_map` / `mem_map_of_mem`
  (`Algebra/Group/Subgroup/Map.lean:112/128/133`),
  `AddMonoidHom.mem_range` (`ShortComplex/Ab.lean:70`),
  `Nat.cast_ne_zero` (`Algebra/CharZero/Defs.lean:114`),
  `Prime.ne_zero` (`Algebra/Prime/Defs.lean:51`), `AddMonoidHom.ext`,
  `AddMonoidHom.comp_apply`, `AddSubgroup.subtype`.
  `QuotientAddGroup.map` is not found by grep in the available sparse rc2
  checkout (the `Mathlib/GroupTheory/` directory is not cloned there), so the
  quotient-to-quotient read is built by the grep-verified
  `QuotientAddGroup.lift` instead.
-/

noncomputable section
namespace GSTSaturatedSeparation

open GSTProjectiveOverC
open GSTIntegralCycleBirth

variable {V : SmoothProjectiveComplexScheme} {p ell c : ℕ} [Fact ell.Prime]

/-! ## Integral saturation: the ℓ-multiplication killer -/

/-- **INTEGRAL SATURATION.**  A subgroup `H` of an additive group `Γ` is
saturated when every element with a NONZERO integer multiple in `H` already
lies in `H`.  Purely integral: no rationalization of the source layer. -/
def Saturated {Γ : Type*} [AddCommGroup Γ] (H : AddSubgroup Γ) : Prop :=
  ∀ a : Γ, (∃ q : ℤ, q ≠ 0 ∧ q • a ∈ H) → a ∈ H

/-- **SATURATION BLOCKS THE ℓ-TRICK.**  In a saturated old subgroup, if the
`ell`-multiple of a cycle is integrally old then the cycle itself is
integrally old — one application of `Saturated` with `q := ell`, using
`ell ≠ 0` from primality.  This kills the audit's counterexample device at
the integral layer: scalar multiplication can no longer smuggle a cycle into
the old subgroup. -/
theorem saturation_blocks_ell_trick (L : IntegralCycleLattice V p ell c)
    (H : AddSubgroup L.Λ) (hH : Saturated H) (a : L.Λ)
    (hmem : (ell : ℤ) • a ∈ H) : a ∈ H := by
  have hp : ell.Prime := Fact.out
  exact hH a ⟨(ell : ℤ), Nat.cast_ne_zero.mpr hp.ne_zero, hmem⟩

/-- **A NEW CYCLE'S ℓ-MULTIPLE STAYS NEW.**  Contrapositive form of
`saturation_blocks_ell_trick`: inside a saturated old subgroup, the
`ell`-multiple of a non-old cycle is non-old.  This is the separation law
the refuted `hsep` pattern wanted — proven at the correct integral layer,
with no rational span and no read vanishing anywhere. -/
theorem saturated_ell_multiple_notMem (L : IntegralCycleLattice V p ell c)
    (H : AddSubgroup L.Λ) (hH : Saturated H) {a : L.Λ} (ha : a ∉ H) :
    (ell : ℤ) • a ∉ H :=
  fun hmem => ha (saturation_blocks_ell_trick L H hH a hmem)

/-! ## The residual quotient read -/

/-- **THE RESIDUAL QUOTIENT READ.**  The additive read `red : L.Λ →+ L.B`
does not kill `H`, so it does not factor through `L.Λ ⧸ H` into `L.B`; it
factors through the QUOTIENT BY THE IMAGE: `bar : (L.Λ ⧸ H) →+ (L.B ⧸
H.map L.red)`, constructed by `QuotientAddGroup.lift` from the composite
`(QuotientAddGroup.mk' (H.map L.red)).comp L.red`, which kills `H` because
old cycles read into the old read image.  Pure additive structure: consumes
no ℓ-torsion law and no named input. -/
def QuotientRead (L : IntegralCycleLattice V p ell c) (H : AddSubgroup L.Λ) :
    (L.Λ ⧸ H) →+ (L.B ⧸ H.map L.red) :=
  QuotientAddGroup.lift H ((QuotientAddGroup.mk' (H.map L.red)).comp L.red)
    (fun x hx => by
      have hmem : L.red x ∈ H.map L.red := AddSubgroup.mem_map_of_mem L.red hx
      exact (QuotientAddGroup.eq_zero_iff (L.red x)).mpr hmem)

/-- **THE COMPOSITION LAW (pointwise).**  The quotient read of a class is
the class of the read: `bar (mk x) = mk (red x)`. -/
theorem QuotientRead_comp_apply (L : IntegralCycleLattice V p ell c)
    (H : AddSubgroup L.Λ) (x : L.Λ) :
    QuotientRead L H (QuotientAddGroup.mk x) = QuotientAddGroup.mk (L.red x) := by
  show QuotientAddGroup.lift H ((QuotientAddGroup.mk' (H.map L.red)).comp L.red) _ _ = _
  erw [QuotientAddGroup.lift_mk']
  rfl

/-- **THE COMPOSITION LAW (hom form).**  `bar ∘ QuotientAddGroup.mk =
QuotientAddGroup.mk ∘ red` as additive homomorphisms. -/
theorem QuotientRead_comp_eq (L : IntegralCycleLattice V p ell c)
    (H : AddSubgroup L.Λ) :
    (QuotientRead L H).comp (QuotientAddGroup.mk' H)
      = (QuotientAddGroup.mk' (H.map L.red)).comp L.red :=
  AddMonoidHom.ext fun x => QuotientRead_comp_apply L H x

/-! ## The newness transfer on the quotient (honest form) -/

/-- **OLD CYCLES READ TO ZERO ON THE QUOTIENT.**  If `x` is integrally old,
its quotient read vanishes: `bar (mk x) = mk (red x)` and `red x` lies in the
old read image `H.map L.red`, which is exactly the zero condition. -/
theorem bar_mk_eq_zero_of_mem (L : IntegralCycleLattice V p ell c)
    (H : AddSubgroup L.Λ) {x : L.Λ} (hx : x ∈ H) :
    QuotientRead L H (QuotientAddGroup.mk x) = 0 := by
  rw [QuotientRead_comp_apply]
  exact (QuotientAddGroup.eq_zero_iff (L.red x)).mpr
    (AddSubgroup.mem_map_of_mem L.red hx)

/-- **NEW READ DIRECTION (honest form).**  If the read of `x` avoids the old
read image — `L.red x ∉ AddMonoidHom.range (L.red.comp H.subtype)`, i.e.
`L.red x ∉ H.map L.red` — then the quotient read of `x` is nonzero.

Why the read-avoidance hypothesis is kept (and saturation is not claimed to
suffice): `bar (mk x) = 0` yields only `L.red x ∈ H.map L.red`, i.e. some
old cycle with the SAME read as `x`; saturation of `H` cannot upgrade this
to `x ∈ H` because the read need not be injective.  The task-interface
hypotheses `hH : Saturated H` and `hx : x ∉ H` are retained for signature
compatibility; mathematically `hred` alone carries the conclusion. -/
set_option linter.unusedVariables false in
theorem bar_mk_ne_zero_of_notMem (L : IntegralCycleLattice V p ell c)
    (H : AddSubgroup L.Λ) (hH : Saturated H) {x : L.Λ} (hx : x ∉ H)
    (hred : L.red x ∉ AddMonoidHom.range (L.red.comp H.subtype)) :
    QuotientRead L H (QuotientAddGroup.mk x) ≠ 0 := by
  rw [QuotientRead_comp_apply]
  intro hzero
  rw [QuotientAddGroup.eq_zero_iff] at hzero
  rw [AddSubgroup.mem_map] at hzero
  obtain ⟨y, hy, hxy⟩ := hzero
  exact hred (AddMonoidHom.mem_range.mpr ⟨⟨y, hy⟩, hxy⟩)

#print axioms saturation_blocks_ell_trick
#print axioms saturated_ell_multiple_notMem
#print axioms QuotientRead_comp_apply
#print axioms QuotientRead_comp_eq
#print axioms bar_mk_eq_zero_of_mem
#print axioms bar_mk_ne_zero_of_notMem

end GSTSaturatedSeparation
end -- noncomputable section
