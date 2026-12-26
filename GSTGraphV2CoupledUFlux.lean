import Mathlib

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GSTGraphV2CoupledUFlux

/-!
# GST Graph V2 — red-seam-independent coupled U-flux core

This module deliberately does **not** import `ErdosTernary2`: the latest Codex
monolith has the one known RED obligation.  The equations below are therefore
kernel-testable independently and can later be instantiated with the monolith's
exact `gstStepCarryS`, `gstHandwrittenUChargeS`, and canonical phase state.

Nothing terminates here.  `K : Nat` is always an observation coordinate.
-/

structure State where
  parentSeed : Nat
  parentOffset : Nat
  childCarry : Nat
  childTail : Nat
  deriving Repr

def childDigit (st : State) : Nat := st.childTail % 3

def parentDigit (A : Nat) (st : State) : Nat :=
  (st.parentOffset + A * childDigit st) % 3

def stepWith (nextCarry : Nat → Nat → Nat) (A : Nat) (st : State) : State :=
  {
    parentSeed := nextCarry st.parentSeed (parentDigit A st)
    parentOffset := (st.parentOffset + A * childDigit st) / 3
    childCarry := nextCarry st.childCarry (childDigit st)
    childTail := st.childTail / 3
  }

def jumpWith
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (C d : Nat) : Int :=
  3 * charge (nextCarry C d) - charge C - 24 * (d : Int)

def parentJumpWith
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (A : Nat) (st : State) : Int :=
  jumpWith charge nextCarry st.parentSeed (parentDigit A st)

def childJumpWith
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (st : State) : Int :=
  jumpWith charge nextCarry st.childCarry (childDigit st)

def potentialWith (charge : Nat → Int) (A : Nat) (st : State) : Int :=
  charge st.parentSeed - (A : Int) * charge st.childCarry +
    24 * (st.parentOffset : Int)

private theorem coupled_u_flux_algebra
    (A Z r e Z' Up Up' Uc Uc' : Int)
    (h : Z + A*r = e + 3*Z') :
    (3*Up' - Up - 24*e) - A*(3*Uc' - Uc - 24*r) =
      3*(Up' - A*Uc' + 24*Z') - (Up - A*Uc + 24*Z) := by
  nlinarith [h]

/-- **Experimental Equation III — Coupled U-Flux Derivative.** -/
theorem coupled_u_flux_step_exact
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (A : Nat) (st : State) :
    parentJumpWith charge nextCarry A st -
        (A : Int) * childJumpWith charge nextCarry st =
      3 * potentialWith charge A (stepWith nextCarry A st) -
        potentialWith charge A st := by
  let r := childDigit st
  let e := parentDigit A st
  let Z' := (st.parentOffset + A*r) / 3
  have hsplitNat : st.parentOffset + A*r = e + 3*Z' := by
    have h := Nat.mod_add_div (st.parentOffset + A*r) 3
    dsimp [e, Z', parentDigit, r, childDigit]
    omega
  have hsplitInt :
      (st.parentOffset : Int) + (A : Int)*(r : Int) =
        (e : Int) + 3*(Z' : Int) := by
    exact_mod_cast hsplitNat
  have halg := coupled_u_flux_algebra
    (A : Int) (st.parentOffset : Int) (r : Int) (e : Int) (Z' : Int)
    (charge st.parentSeed)
    (charge (nextCarry st.parentSeed e))
    (charge st.childCarry)
    (charge (nextCarry st.childCarry r))
    hsplitInt
  dsimp [parentJumpWith, childJumpWith, jumpWith, potentialWith,
    stepWith, e, r, Z', parentDigit, childDigit] at halg ⊢
  exact halg

def orbitWith
    (nextCarry : Nat → Nat → Nat) (A : Nat) (initial : State) :
    Nat → State
  | 0 => initial
  | K+1 => stepWith nextCarry A (orbitWith nextCarry A initial K)

/-- Weighted Ω-form of Equation III, valid at every observation depth. -/
theorem coupled_u_flux_telescope_exact
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (A : Nat) (initial : State) (K : Nat) :
    Finset.sum (Finset.range K) (fun j =>
      ((3^j : Nat) : Int) *
        (parentJumpWith charge nextCarry A
            (orbitWith nextCarry A initial j) -
          (A : Int) * childJumpWith charge nextCarry
            (orbitWith nextCarry A initial j))) =
      ((3^K : Nat) : Int) *
          potentialWith charge A (orbitWith nextCarry A initial K) -
        potentialWith charge A initial := by
  induction K with
  | zero => simp [orbitWith]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := coupled_u_flux_step_exact charge nextCarry A
        (orbitWith nextCarry A initial K)
      rw [orbitWith]
      rw [hstep]
      push_cast
      rw [pow_succ]
      ring

/-- **CLOSED-ORBIT FLUX LAW.**
If the potential returns to its initial value after K steps, the entire
weighted coupled flux is exactly (3^K-1) times that potential. -/
theorem coupled_u_flux_closed_orbit_exact
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (A : Nat) (initial : State) (K : Nat)
    (hclose :
      potentialWith charge A (orbitWith nextCarry A initial K) =
        potentialWith charge A initial) :
    Finset.sum (Finset.range K) (fun j =>
      ((3^j : Nat) : Int) *
        (parentJumpWith charge nextCarry A
            (orbitWith nextCarry A initial j) -
          (A : Int) * childJumpWith charge nextCarry
            (orbitWith nextCarry A initial j))) =
      ((((3^K : Nat) : Int)) - 1) *
        potentialWith charge A initial := by
  rw [coupled_u_flux_telescope_exact, hclose]
  ring

/-- A zero-potential orbit has zero total weighted coupled flux at every
observation depth whose endpoint potential also vanishes. -/
theorem coupled_u_flux_zero_boundary
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (A : Nat) (initial : State) (K : Nat)
    (h0 : potentialWith charge A initial = 0)
    (hK : potentialWith charge A (orbitWith nextCarry A initial K) = 0) :
    Finset.sum (Finset.range K) (fun j =>
      ((3^j : Nat) : Int) *
        (parentJumpWith charge nextCarry A
            (orbitWith nextCarry A initial j) -
          (A : Int) * childJumpWith charge nextCarry
            (orbitWith nextCarry A initial j))) = 0 := by
  rw [coupled_u_flux_telescope_exact, h0, hK]
  ring

/-- Conversely, vanishing weighted flux pins the endpoint potential to the
exact scaled boundary relation 3^K P_K = P_0. -/
theorem coupled_u_flux_zero_iff_scaled_boundary
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (A : Nat) (initial : State) (K : Nat) :
    (Finset.sum (Finset.range K) (fun j =>
      ((3^j : Nat) : Int) *
        (parentJumpWith charge nextCarry A
            (orbitWith nextCarry A initial j) -
          (A : Int) * childJumpWith charge nextCarry
            (orbitWith nextCarry A initial j))) = 0)
      ↔
    ((3^K : Nat) : Int) *
        potentialWith charge A (orbitWith nextCarry A initial K) =
      potentialWith charge A initial := by
  rw [coupled_u_flux_telescope_exact]
  constructor <;> intro h <;> linarith

/-! ## Exact standalone GST specialization -/

def gstStepCarryExact (C d : Nat) : Nat := (C + 4*d) / 3

def gstUChargeExact (C : Nat) : Int :=
  if C = 0 then 5 else if C = 3 then 21 else 15

def gstUJumpExact (C d : Nat) : Int :=
  jumpWith gstUChargeExact gstStepCarryExact C d

theorem gst_u_jump_exact_table :
    gstUJumpExact 0 0 = 10 ∧
    gstUJumpExact 0 1 = 16 ∧
    gstUJumpExact 0 2 = -8 ∧
    gstUJumpExact 1 0 = 0 ∧
    gstUJumpExact 1 1 = 6 ∧
    gstUJumpExact 1 2 = 0 ∧
    gstUJumpExact 2 0 = 0 ∧
    gstUJumpExact 2 1 = 6 ∧
    gstUJumpExact 2 2 = 0 ∧
    gstUJumpExact 3 0 = 24 ∧
    gstUJumpExact 3 1 = 0 ∧
    gstUJumpExact 3 2 = -6 := by
  decide

theorem gst_coupled_u_flux_step_exact (A : Nat) (st : State) :
    parentJumpWith gstUChargeExact gstStepCarryExact A st -
        (A : Int) * childJumpWith gstUChargeExact gstStepCarryExact st =
      3 * potentialWith gstUChargeExact A
          (stepWith gstStepCarryExact A st) -
        potentialWith gstUChargeExact A st :=
  coupled_u_flux_step_exact gstUChargeExact gstStepCarryExact A st

/-- Equation II — exact 2/3/6 mixed exponential coupling. -/
theorem mixed_world_scale_exact (K : Nat) :
    6^K = 2^K * 3^K := by
  rw [show (6 : Nat) = 2*3 by decide, mul_pow]

#check coupled_u_flux_step_exact
#check coupled_u_flux_telescope_exact
#check coupled_u_flux_closed_orbit_exact
#check coupled_u_flux_zero_boundary
#check coupled_u_flux_zero_iff_scaled_boundary
#check gst_coupled_u_flux_step_exact
#check mixed_world_scale_exact
#print axioms coupled_u_flux_step_exact
#print axioms coupled_u_flux_telescope_exact
#print axioms coupled_u_flux_closed_orbit_exact
#print axioms coupled_u_flux_zero_iff_scaled_boundary
#print axioms gst_coupled_u_flux_step_exact
#print axioms mixed_world_scale_exact

end GSTGraphV2CoupledUFlux

/-! ## Further results -/

namespace GSTGraphV2CoupledUFlux

/-- A balanced infinite path cannot hide a nonzero boundary.
A nonzero integer at time k would cost at least 3^k at time zero. -/
theorem potential_vanishes (P : Nat → Int) (h : ∀ i, 3*P (i+1) = P i) :
    ∀ i, P i = 0 := by
  have bound (i k : Nat) (hne : P i ≠ 0) : k < (P i).natAbs := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      have step := h i
      have hn : P (i+1) ≠ 0 := by omega
      have := ih (i+1) hn
      omega
  intro i
  by_cases hz : P i = 0
  · exact hz
  · exact False.elim (Nat.lt_irrefl _ (bound i (P i).natAbs hz))

theorem balanced_orbit_iff (charge : Nat → Int) (step : Nat → Nat → Nat)
    (A : Nat) (s : State) :
    (∀ i, parentJumpWith charge step A (orbitWith step A s i) =
      (A : Int) * childJumpWith charge step (orbitWith step A s i)) ↔
    ∀ i, potentialWith charge A (orbitWith step A s i) = 0 := by
  have link (i : Nat) :
      parentJumpWith charge step A (orbitWith step A s i) -
      (A : Int)*childJumpWith charge step (orbitWith step A s i) =
      3*potentialWith charge A (orbitWith step A s (i+1)) -
      potentialWith charge A (orbitWith step A s i) :=
    coupled_u_flux_step_exact charge step A _
  constructor
  · intro h
    apply potential_vanishes (fun i => potentialWith charge A (orbitWith step A s i))
    intro i
    have hi := link i
    rw [h i] at hi
    omega
  · intro h i
    have hi := link i
    rw [h i,h (i+1)] at hi
    omega

#print axioms balanced_orbit_iff
end GSTGraphV2CoupledUFlux

namespace GSTGraphV2CoupledUFlux
/-- The infinite-balance rigidity is stable under bounded defects.
The starting value controls the duration of the transient. -/
theorem bounded_defect_rigidity (P : Nat → Int) (B : Nat)
    (h : ∀ i, (3*P (i+1) - P i).natAbs ≤ B) :
    ∀ i, 2*(P ((P 0).natAbs+i)).natAbs ≤ B := by
  have decay (n : Nat) : 2*(P n).natAbs ≤ B ∨ (P n).natAbs+n ≤ (P 0).natAbs := by
    induction n with
    | zero => omega
    | succ n ih =>
      have := h n
      omega
  intro i
  have := decay ((P 0).natAbs+i)
  omega
/-- The error left after n steps is controlled at scale 3^n. -/
theorem quantitative_relaxation (P : Nat → Int) (B : Nat)
    (h : ∀ i, (3*P (i+1) - P i).natAbs ≤ B) (n : Nat) :
    3^n * (2*(P n).natAbs) + B ≤ 2*(P 0).natAbs + 3^n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s := h n
    have b : 3*(2*(P (n+1)).natAbs) ≤ 2*(P n).natAbs + 2*B := by omega
    have u := Nat.mul_le_mul_left (3^n) b
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm (3^n) 2 B] at u
    rw [Nat.pow_succ, Nat.mul_right_comm (3^n) 3 B]
    omega

theorem after_transient (P : Nat → Int) (B : Nat)
    (h : ∀ i, (3*P (i+1) - P i).natAbs ≤ B) (n : Nat)
    (large : 2*(P 0).natAbs < 3^n) : 2*(P n).natAbs ≤ B := by
  have e := quantitative_relaxation P B h n
  apply Nat.le_of_not_lt
  intro b
  have u := Nat.mul_le_mul_left (3^n) b
  rw [Nat.mul_succ] at u
  omega
#print axioms after_transient
#print axioms bounded_defect_rigidity
end GSTGraphV2CoupledUFlux
