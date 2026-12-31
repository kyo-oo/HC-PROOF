module

public import GSTIncidenceFold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic

/-! The binary counter is read modulo q, where q exceeds the number
of edges. The ternary marker is fixed by the original component. -/

public section
namespace GSTIncidenceFold

def steps {p : ℕ} (mask : Fin p → Bool) : ℕ :=
  (Finset.univ.filter fun i => mask i = true).card

theorem steps_le {p : ℕ} (mask : Fin p → Bool) : steps mask ≤ p := by
  simpa only [steps, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i => mask i = true)

theorem neutral_only {p q : ℕ} (hq : p < q) (mask : Fin p → Bool) :
    steps mask % q = 0 ↔ mask = (fun _ => false) := by
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (steps_le mask) hq)]
  constructor
  · intro h
    have empty := Finset.card_eq_zero.mp h
    funext i
    cases e : mask i with
    | false => rfl
    | true =>
      have hi : i ∈ Finset.univ.filter (fun j => mask j = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩
      rw [empty] at hi
      exact False.elim (Finset.notMem_empty _ hi)
  · rintro rfl
    simp [steps]

/-- The signed expansion of all p differences on a fixed component.
The final binary label must be zero. Only the all-neutral path survives. -/
theorem integral_multiplicity (p q : ℕ) (hq : p < q) :
    (∑ mask : Fin p → Bool,
      if steps mask % q = 0 then (-1 : ℤ) ^ steps mask else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single (fun _ : Fin p => false)]
  · simp [steps]
  · intro m _ hm
    exact if_neg (fun e => hm ((neutral_only hq m).mp e))
  · simp

/-- A separate marker on the first edge carries independent signed
integer weights without any division by the cover degree. -/
theorem integral_return {J M : Type*} [Fintype J] [DecidableEq M]
    (tag : J → M) (hinj : Function.Injective tag)
    (p q : ℕ) (hq : p < q) (w : J → ℤ) (j : J) :
    (∑ k : J, if tag k = tag j then
      w k * (∑ mask : Fin p → Bool,
        if steps mask % q = 0 then (-1 : ℤ) ^ steps mask else 0)
      else 0) = w j := by
  classical
  simp [integral_multiplicity p q hq, hinj.eq_iff]

/-- If a proper product meets just one edge at an internal vertex,
a single deck move exchanges the two terms of its exposed difference
after pushforward. No torsion cancellation is used. -/
theorem exposed_difference {A B : Type*} [Ring A] [AddCommGroup B]
    (push : A →+ B) (deck : A →+* A) (D D' rest : A)
    (hpush : ∀ y, push (deck y) = push y)
    (hedge : deck D = D') (hrest : deck rest = rest) :
    push ((D - D') * rest) = 0 := by
  have e := hpush (D * rest)
  rw [map_mul, hedge, hrest] at e
  rw [sub_mul, map_sub, e, sub_self]

#print axioms neutral_only
#print axioms integral_multiplicity
#print axioms integral_return
#print axioms exposed_difference
end GSTIncidenceFold
