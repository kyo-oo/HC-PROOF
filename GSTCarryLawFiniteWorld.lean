import Mathlib

/-!
# E-1 — THE CARRY LAW `hcarry` AT THE FINITE WORLD (obligation E)

The exotic module (`GSTExoticSpaceConstruction.lean:29-35`) consumes the named
geometric input `hcarry : ∀ b, delta (E b) = delta b` (line 31) — the defect
carries the charge — on top of the owner's nilpotent telescope
(`surjective_return_of_nilpotent`, `IsNilpotent E`).  The corpus certifies a
nilpotent defect ONLY at the finite world, and only the trivial one
(`GSTResidualProducerComposition.finite_world_trivial_defect : E = 0`).

* THE TENSION THEOREM (`trivial_defect_carry_forces_vanishing`): at the trivial
  defect `hcarry` reads `delta 0 = delta b`, so it forces `delta = 0`.  The
  literal discharge of `hcarry` at `E = 0` is therefore FALSE for every nonzero
  charge; the honest finite-world law is the equivalence
  `trivial_defect_carry_iff_charge_zero` — at the trivial defect the telescope
  sees exactly the zero charge, which is the finite world's certified
  `delta = 0` (`finite_world_exotic_satellite`, carry by `rfl`).
* THE GENERAL CARRY FORM (`carry_iff_charge_preserve`): for ANY defect,
  `hcarry` ⟺ the defect displacements `E b - b` are uncharged.
* THE CORRECTED-READ CONSEQUENCE (`corrected_read_charge`): `hcarry` makes the
  telescope's source classes `b - E b` (the satellite read `id - E`) uncharged.
* THE PRECISE REDUCTION (`nilpotent_carry_forces_vanishing`): nilpotence
  (`IsNilpotent E`) AND `hcarry` jointly force `delta = 0` — at every world,
  not only the finite one.  Hence the telescope's two hypotheses are jointly
  satisfiable only by the zero charge; a nonzero charge can never carry the
  nilpotent defect's law.  The genuine discharge at positive-dimensional worlds
  (where a nontrivial nilpotent `E` is still unconstructed) therefore reduces
  to the charge's vanishing `delta = 0` — or to a relaxation of `hcarry`.

Honesty ledger: every statement is proved unconditionally from `Mathlib`.
No `sorry`, no new axioms, no `native_decide`.  Repo law: no local Lean — the
GitHub CI lane owns the kernel check.
-/

namespace GSTCarryLawFiniteWorld

variable {B T : Type*} [AddCommGroup B] [Module ℚ B] [AddCommGroup T]

/-- **THE TENSION THEOREM (finite world, certified defect `E = 0`).**  The carry
law of the trivial defect forces the charge to vanish identically: `delta 0 = 0`
(`LinearMap.zero_apply`, `map_zero`) turns `hcarry b` into `delta b = 0`, and
`AddMonoidHom.ext` concludes. -/
theorem trivial_defect_carry_forces_vanishing (delta : B →+ T)
    (hcarry : ∀ b, delta ((0 : Module.End ℚ B) b) = delta b) : delta = 0 := by
  refine AddMonoidHom.ext fun b => ?_
  rw [AddMonoidHom.zero_apply, ← hcarry b, LinearMap.zero_apply, map_zero]

/-- **The finite-world law.**  The identically vanishing charge — the finite
world's certified `delta = 0` — satisfies the carry law at the trivial defect
`E = 0` (both sides are `delta 0 = 0`). -/
theorem zero_charge_carries_trivial_defect (delta : B →+ T) (h : delta = 0) :
    ∀ b, delta ((0 : Module.End ℚ B) b) = delta b := by
  intro b
  simp [h]

/-- At the trivial defect the telescope sees exactly the zero charge: the carry
law and the vanishing of `delta` are equivalent. -/
theorem trivial_defect_carry_iff_charge_zero (delta : B →+ T) :
    (∀ b, delta ((0 : Module.End ℚ B) b) = delta b) ↔ delta = 0 :=
  ⟨trivial_defect_carry_forces_vanishing delta, zero_charge_carries_trivial_defect delta⟩

/-- **THE GENERAL CARRY FORM.**  For any defect `E`, the carry law says exactly
that the defect displacements `E b - b` are uncharged (`map_sub`, `sub_self`;
conversely `← sub_eq_zero` and `← map_sub` at the goal root, `Mathlib.RingTheory/Henselian.lean:140`-idiom). -/
theorem carry_iff_charge_preserve (delta : B →+ T) (E : Module.End ℚ B) :
    (∀ b, delta (E b) = delta b) ↔ ∀ b, delta (E b - b) = 0 := by
  constructor
  · intro h b
    rw [map_sub, h b, sub_self]
  · intro h b
    rw [← sub_eq_zero, ← map_sub]
    exact h b

/-- **THE CORRECTED-READ CONSEQUENCE.**  Under `hcarry` the telescope's source
classes `b - E b` are uncharged — the composition law the exotic module
consumes (`satellite_charge_vanishes`). -/
theorem corrected_read_charge (delta : B →+ T) (E : Module.End ℚ B)
    (hcarry : ∀ b, delta (E b) = delta b) (b : B) : delta (b - E b) = 0 := by
  rw [map_sub, hcarry b, sub_self]

/-- The same law for the satellite read written as `LinearMap.id - E`
(`GSTExoticSpaceConstruction.satelliteRead`); the leaf ascription is CI-load-bearing. -/
theorem corrected_read_charge_id_sub (delta : B →+ T) (E : Module.End ℚ B)
    (hcarry : ∀ b, delta (E b) = delta b) (b : B) :
    delta (((LinearMap.id : Module.End ℚ B) - E) b) = 0 := by -- R6: CI fallback delta ((LinearMap.id - E : Module.End ℚ B) b) = 0
  rw [LinearMap.sub_apply, LinearMap.id_apply]
  exact corrected_read_charge delta E hcarry b

/-- The carry law iterates through the telescope: `delta` is invariant under
every power of the defect (induction on `k`, `pow_succ`, `Module.End.mul_apply`). -/
theorem carry_iterate (delta : B →+ T) (E : Module.End ℚ B)
    (hcarry : ∀ b, delta (E b) = delta b) (k : ℕ) (b : B) :
    delta ((E ^ k) b) = delta b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, ih (E b), hcarry b]

/-- **THE PRECISE REDUCTION OF OBLIGATION E.**  A nilpotent defect carrying the
charge forces `delta = 0`: `carry_iterate` at the nilpotence index `n` gives
`delta ((E ^ n) b) = delta b`, and `E ^ n = 0` collapses the left side to `0`.
The telescope's two inputs (nilpotence, carry) are jointly satisfiable only by
the zero charge. -/
theorem nilpotent_carry_forces_vanishing (delta : B →+ T) (E : Module.End ℚ B)
    (hn : IsNilpotent E) (hcarry : ∀ b, delta (E b) = delta b) : delta = 0 := by
  obtain ⟨n, hn0⟩ := hn
  refine AddMonoidHom.ext fun b => ?_
  rw [AddMonoidHom.zero_apply, ← carry_iterate delta E hcarry n b, hn0,
    LinearMap.zero_apply, map_zero]

/-- At any nilpotent defect the carry law is equivalent to the vanishing of the
charge (the reverse direction needs no nilpotence). -/
theorem nilpotent_carry_iff_charge_zero (delta : B →+ T) (E : Module.End ℚ B)
    (hn : IsNilpotent E) : (∀ b, delta (E b) = delta b) ↔ delta = 0 :=
  ⟨nilpotent_carry_forces_vanishing delta E hn, fun h b => by simp [h]⟩

end GSTCarryLawFiniteWorld

/-! ## Receipts (E-1)
`#check` + `#print axioms` for the delivered declarations.  Printed by
`lake build` (comparator gate).  The axiom set must be the standard Mathlib
triad (`propext`, `Quot.sound`, `Classical.choice`) — any `sorryAx` here means
this module's proofs are broken. -/

#check @GSTCarryLawFiniteWorld.trivial_defect_carry_forces_vanishing
#check @GSTCarryLawFiniteWorld.trivial_defect_carry_iff_charge_zero
#check @GSTCarryLawFiniteWorld.carry_iff_charge_preserve
#check @GSTCarryLawFiniteWorld.corrected_read_charge
#check @GSTCarryLawFiniteWorld.corrected_read_charge_id_sub
#check @GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing
#check @GSTCarryLawFiniteWorld.nilpotent_carry_iff_charge_zero

#print axioms GSTCarryLawFiniteWorld.trivial_defect_carry_forces_vanishing
#print axioms GSTCarryLawFiniteWorld.carry_iff_charge_preserve
#print axioms GSTCarryLawFiniteWorld.corrected_read_charge
#print axioms GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing
