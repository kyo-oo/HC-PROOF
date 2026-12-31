import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! Lift coefficients of an independently measured mod-three branch matrix
to an integral worldtrace packet. No division or p-adic limit is used. -/
namespace GSTNativeMod3PacketLift
open scoped BigOperators
variable {I T : Type*} [Fintype T] [DecidableEq I]

theorem lift_mod3_unit_packets (c : T → I → ℤ)
    (hspan : ∀ j : I, ∃ a : T → ZMod 3, ∀ i,
      (∑ t, a t * (c t i : ZMod 3)) = if i = j then 1 else 0) :
    ∀ j : I, ∃ (a : T → ℤ) (d : I → ℤ), ∀ i,
      (∑ t, a t * c t i) = (if i = j then 1 else 0) + 3 * d i := by
  classical
  intro j
  obtain ⟨x,hx⟩ := hspan j
  let a : T → ℤ := fun t => (x t).val
  have hz : ∀ i, 3 ∣ ((∑ t, a t * c t i) - (if i=j then 1 else 0) : ℤ) := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    simp [a, hx i]
  choose d hd using hz
  refine ⟨a,d,?_⟩
  intro i
  have hi := hd i
  omega

theorem lift_mod3_unit_packets_of_span (c : T → I → ℤ)
    (hspan : Submodule.span (ZMod 3) (Set.range (fun t i => (c t i : ZMod 3))) = ⊤) :
    ∀ j : I, ∃ (a : T → ℤ) (d : I → ℤ), ∀ i,
      (∑ t, a t * c t i) = (if i = j then 1 else 0) + 3 * d i := by
  apply lift_mod3_unit_packets c
  intro j
  let u : I → ZMod 3 := fun i => if i = j then 1 else 0
  have hu : u ∈ Submodule.span (ZMod 3) (Set.range (fun t i => (c t i : ZMod 3))) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp hu
  refine ⟨a, fun i => ?_⟩
  have hi := congrFun ha i
  simpa [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi

end GSTNativeMod3PacketLift
#print axioms GSTNativeMod3PacketLift.lift_mod3_unit_packets
#print axioms GSTNativeMod3PacketLift.lift_mod3_unit_packets_of_span
