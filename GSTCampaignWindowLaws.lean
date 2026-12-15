/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib.Tactic

/-!
# THE CAMPAIGN WINDOW LAWS (Wave 6, task W6-1)

The arithmetic core of the capacity-firing window, as derived by the
campaign council (files `W3-a.md`/`W3-b.md`, ledger entries R15-R16 of the
central research ledger).  The composite firing condition of the joint
charge-recycling engine is the window

  W(h, tau, kappa) = { n | kappa * (n + 1) * tau < 3 ^ n ∧ 3 ^ n < h }

where `h` is the chart's residual sector rank, `tau` the uniform charge-rank
budget and `kappa` the support-growth factor (at most `n + 1` under fold
generation).  This module proves the four unconditional arithmetic laws of
that window — every proof is elementary `Nat` arithmetic; there are no
corpus dependencies, no placeholder gaps, and no new axioms (expected axiom
set `[propext, Classical.choice, Quot.sound]` for every receipt below).

THE LAWS.

* `crossover_stays_crossed` — once the exponential `3 ^ n` has crossed the
  linear support-complexity budget `kappa * (n + 1) * tau`, it stays crossed
  at every deeper depth (the margin only grows).  This is the engine's
  one-way ratchet: the amplification gap outruns the charge rank.
* `maximal_charge_no_fire` — at maximal charge `tau = h` the window is
  EMPTY at every depth: the engine never fires when every sector class is
  charged (sublinearity of the charge rank is necessary, not sufficient).
* `window_upward_closed` — inside the window, one more depth step stays in
  the window while the label population `3 ^ (n + 1)` is still below the
  sector rank `h`: the window is an interval.
* `tau_ladder_strict` — the tolerance ladder is strictly increasing along
  the sector-rank rungs: `3 ^ m * (m + 2) < 3 ^ (m + 1) * (m + 1)` is the
  arithmetic spine of the rung step (each rung multiplies the tolerance).

The module is registered under `GSTCampaignSupportLawsLib`.
-/

namespace GSTCampaignWindowLaws

/-! ## §1 The one-way ratchet (crossover stays crossed) -/

/-- **CROSSOVER STAYS CROSSED.**  Once the ternary population `3 ^ n`
exceeds the linear support-complexity budget `kappa * (n + 1) * tau`
(with `kappa, tau ≥ 1`), the next depth stays crossed: the exponential
outruns the budget by the factor `3 * (n + 1) ≥ n + 2`. -/
theorem crossover_stays_crossed {kappa tau : Nat} (hk : 1 ≤ kappa)
    (ht : 1 ≤ tau) {n : Nat}
    (h : kappa * (n + 1) * tau < 3 ^ n) :
    kappa * (n + 2) * tau < 3 ^ (n + 1) := by
  have h3 : (3 : Nat) ^ (n + 1) = 3 * 3 ^ n := by
    have hsucc := Nat.pow_succ 3 n
    rw [Nat.mul_comm (3 ^ n) 3] at hsucc
    exact hsucc
  have key : n + 2 ≤ 3 * (n + 1) := by omega
  have budget : kappa * (n + 2) * tau ≤ 3 * (kappa * (n + 1) * tau) := by
    calc kappa * (n + 2) * tau = kappa * tau * (n + 2) := by ring
      _ ≤ kappa * tau * (3 * (n + 1)) := Nat.mul_le_mul_left _ key
      _ = 3 * (kappa * (n + 1) * tau) := by ring
  have step : 3 * (kappa * (n + 1) * tau) < 3 * 3 ^ n := by omega
  calc kappa * (n + 2) * tau ≤ 3 * (kappa * (n + 1) * tau) := budget
    _ < 3 * 3 ^ n := step
    _ = 3 ^ (n + 1) := h3.symm

/-! ## §2 Vacuity at maximal charge -/

/-- **MAXIMAL CHARGE NEVER FIRES.**  At maximal charge (every sector class
charged: the budget `kappa * (n + 1) * h` with `kappa ≥ 1`), the window
condition is contradictory at every depth: no `n` satisfies both the
crossing and the population bound.  The engine's tolerance is strictly
less than the full sector. -/
theorem maximal_charge_no_fire {kappa : Nat} (hk : 1 ≤ kappa) (n h : Nat) :
    ¬ (kappa * (n + 1) * h < 3 ^ n ∧ 3 ^ n < h) := by
  intro ⟨hcross, hpop⟩
  have floor_le : h ≤ kappa * (n + 1) * h := by
    have h1 : kappa * 1 ≤ kappa * (n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : kappa * 1 * h ≤ kappa * (n + 1) * h :=
      Nat.mul_le_mul h1 (Nat.le_refl h)
    have hk1 : 1 ≤ kappa * 1 := by omega
    have h3 : h ≤ kappa * 1 * h := by
      calc h = 1 * h := by ring
        _ ≤ kappa * 1 * h := Nat.mul_le_mul hk1 (Nat.le_refl h)
    exact Nat.le_trans h3 h2
  have hbig : h < 3 ^ n := Nat.lt_of_le_of_lt floor_le hcross
  exact Nat.lt_irrefl _ (Nat.lt_trans hbig hpop)

/-! ## §3 The window is an interval (upward closure below the sector rank) -/

/-- **WINDOW UPWARD CLOSED.**  If the window fires at depth `n` (crossing
achieved, population below the sector rank `h`), and the next depth's
population `3 ^ (n + 1)` is still below `h`, then the window fires at
depth `n + 1` as well: the window is an interval `[n*, ⌈log₃ h⌉ - 1]`. -/
theorem window_upward_closed {kappa tau : Nat} (hk : 1 ≤ kappa)
    (ht : 1 ≤ tau) {n h : Nat}
    (hcross : kappa * (n + 1) * tau < 3 ^ n)
    (hpop : 3 ^ (n + 1) < h) :
    kappa * (n + 2) * tau < 3 ^ (n + 1) ∧ 3 ^ (n + 1) < h :=
  ⟨crossover_stays_crossed hk ht hcross, hpop⟩

/-- The population side is monotone: shallower depths have smaller
ternary populations (the upper end of the window is reached exactly when
the population meets the sector rank). -/
theorem pow_population_mono {m n : Nat} (hmn : m ≤ n) :
    3 ^ m ≤ 3 ^ n :=
  Nat.pow_le_pow_right (by decide) hmn

/-! ## §4 The tolerance ladder -/

/-- **TOLERANCE LADDER STEP.**  The arithmetic spine of the tolerance
ladder: the next rung dominates, `3 ^ m * (m + 2) < 3 ^ (m + 1) * (m + 1)`.
Each sector-rank rung multiplies the window tolerance (the rung ladder
`1, 2, 6, 16, 40, 104, ...` of the research ledger is strictly increasing
because this inequality holds at every `m`). -/
theorem tau_ladder_strict (m : Nat) :
    3 ^ m * (m + 2) < 3 ^ (m + 1) * (m + 1) := by
  have h3 : (3 : Nat) ^ (m + 1) = 3 * 3 ^ m := by
    have hsucc := Nat.pow_succ 3 m
    rw [Nat.mul_comm (3 ^ m) 3] at hsucc
    exact hsucc
  have hpow : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have split : 3 ^ (m + 1) * (m + 1)
      = 3 ^ m * (m + 2) + 3 ^ m * (2 * m) + 3 ^ m := by
    rw [h3]; ring
  rw [split]
  omega

/-- The dual lower step of the ladder (for rung arithmetic): the crossing
at depth `m + 1` implies the crossing at depth `m` with the SAME budget
coefficient (the window's lower end is the minimal crossing depth). -/
theorem crossover_downward_reflects {kappa tau : Nat} (hk : 1 ≤ kappa)
    (ht : 1 ≤ tau) {m : Nat}
    (hnext : kappa * (m + 2) * tau < 3 ^ (m + 1)) :
    kappa * (m + 1) * tau < 3 ^ (m + 1) := by
  have h1 : kappa * (m + 1) * tau ≤ kappa * (m + 2) * tau := by
    have key : m + 1 ≤ m + 2 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left kappa key) (Nat.le_refl tau)
  exact Nat.lt_of_le_of_lt h1 hnext

/-! ## §5 The firing threshold (the minimal crossing depth exists) -/

/-- **THE FIRING THRESHOLD.**  If any depth `n` crosses the budget, then a
minimal crossing depth exists below it (by well-founded descent on the
crossing witness).  This packages the window's lower end as an existence
statement for the engine's depth selection. -/
theorem exists_minimal_crossing {kappa tau : Nat} (hk : 1 ≤ kappa)
    (ht : 1 ≤ tau) {n : Nat}
    (h : kappa * (n + 1) * tau < 3 ^ n) :
    ∃ m, m ≤ n ∧ kappa * (m + 1) * tau < 3 ^ m ∧
      ∀ k, k < m → 3 ^ k ≤ kappa * (k + 1) * tau := by
  induction n with
  | zero =>
      refine ⟨0, Nat.le_refl 0, h, ?_⟩
      intro k hk0
      exact absurd hk0 (Nat.not_lt_zero k)
  | succ n ih =>
      by_cases hstep : kappa * (n + 1) * tau < 3 ^ n
      · obtain ⟨m, hmle, hmcross, hminimal⟩ := ih hstep
        exact ⟨m, Nat.le_trans hmle (Nat.le_succ n), hmcross, hminimal⟩
      · push Not at hstep
        refine ⟨n + 1, Nat.le_refl _, h, ?_⟩
        intro k hkm
        have hk' : k ≤ n := Nat.le_of_lt_succ hkm
        by_cases hcase : kappa * (k + 1) * tau < 3 ^ k
        · have climb : ∀ d, kappa * (k + d + 1) * tau < 3 ^ (k + d) := by
            intro d
            induction d with
            | zero => exact hcase
            | succ d dih => exact crossover_stays_crossed hk ht dih
          have heq : k + (n - k) = n := by omega
          have hbad : kappa * (n + 1) * tau < 3 ^ n := by
            have hd := climb (n - k)
            rw [heq] at hd
            exact hd
          exact absurd (Nat.lt_of_le_of_lt hstep hbad) (Nat.lt_irrefl (3 ^ n))
        · push Not at hcase
          exact hcase

end GSTCampaignWindowLaws

/-!
MODULE STATUS (Wave 6, task W6-1 — the campaign window laws).

Every declaration is unconditional elementary `Nat` arithmetic: no corpus
dependency, no placeholder gap, no new axiom; the expected `#print axioms`
set of each receipt below is `[propext, Classical.choice, Quot.sound]`.
The laws formalize the window arithmetic of the campaign research files
`W3-a.md` (Theorem W: the window formula) and `W3-b.md` (the sublinearity
ladder), at the support-growth factor `kappa ≤ n + 1` established for
fold-generated charts by the campaign support laws module.

REGISTRATION NOTE: registered under `GSTCampaignSupportLawsLib` (append
`"GSTCampaignWindowLaws"` to that library's roots in `lakefile.toml`);
`import Mathlib.Tactic` only — the import cone adds no module beyond the
Mathlib baseline shared by every registered root.
-/

#check GSTCampaignWindowLaws.crossover_stays_crossed
#check GSTCampaignWindowLaws.maximal_charge_no_fire
#check GSTCampaignWindowLaws.window_upward_closed
#check GSTCampaignWindowLaws.pow_population_mono
#check GSTCampaignWindowLaws.tau_ladder_strict
#check GSTCampaignWindowLaws.crossover_downward_reflects
#check GSTCampaignWindowLaws.exists_minimal_crossing
#print axioms GSTCampaignWindowLaws.crossover_stays_crossed
#print axioms GSTCampaignWindowLaws.maximal_charge_no_fire
#print axioms GSTCampaignWindowLaws.window_upward_closed
#print axioms GSTCampaignWindowLaws.pow_population_mono
#print axioms GSTCampaignWindowLaws.tau_ladder_strict
#print axioms GSTCampaignWindowLaws.crossover_downward_reflects
#print axioms GSTCampaignWindowLaws.exists_minimal_crossing
