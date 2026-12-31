import GSTGraphV2UnifiedPowerRectangle
import GSTQuantaFlux
namespace GSTSConstructionField.QuantaFlux
set_option maxHeartbeats 1000000

/-- A coherent S state retains all lower scales. -/
structure Layer where
  k : ℕ → ℕ
  bound : ∀ n, k n < 3^n
  keep : ∀ n m, n ≤ m → k m % 3^n = k n

def build (s : ℕ → Pulse) : Layer :=
  ⟨exponent s, fun n => (tower s n).1, coherent s⟩

def observe (x : Layer) (n : ℕ) : Pulse := row (x.k (n+1)) n

theorem observe_build (s : ℕ → Pulse) : observe (build s) = s := by
  funext n
  exact (tower s (n+1)).2 n (Nat.lt_succ_self _)

private theorem distinct_three (a b c : Pulse)
    (h : ∀ p : Pulse, a = p ∨ b = p ∨ c = p) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hm := h .minus
  have hi := h .idle
  have hp := h .plus
  cases a <;> cases b <;> cases c <;> simp_all

private theorem three_lifts (k n : ℕ) (bound : k < 3^(n+1)) :
    k = k % 3^n ∨ k = k % 3^n + 3^n ∨ k = k % 3^n + 3^n + 3^n := by
  rw [Nat.pow_succ] at bound
  have t := Nat.mod_add_div k (3^n)
  have u : k / 3^n < 3 := (Nat.div_lt_iff_lt_mul (show 0 < 3^n from Nat.pow_pos (by decide))).mpr (by
    rw [Nat.mul_comm]; exact bound)
  have tri : ∀ j : ℕ, j < 3 → j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have v := tri _ u
  rcases v with v | v | v <;> rw [v] at t <;> omega

theorem build_observe (x : Layer) : build (observe x) = x := by
  have eq : exponent (observe x) = x.k := by
    funext n
    induction n with
    | zero =>
      have h := x.bound 0
      simp only [Nat.pow_zero] at h
      rw [exponent]
      omega
    | succ n ih =>
      rw [exponent, ih]
      have h := three_lifts _ n (x.bound (n+1))
      rw [x.keep n _ (Nat.le_succ n)] at h
      obtain ⟨ab,ac,bc⟩ := distinct_three _ _ _ (choice_at (x.k n) n)
      unfold nextDigit observe
      rcases h with e|e|e
      · rw [e, if_pos rfl]
      · rw [e, if_neg ab, if_pos rfl]
      · rw [e, if_neg ac, if_neg bc]
  cases x
  simp only [build] at *
  congr

#print axioms build_observe
end GSTSConstructionField.QuantaFlux

namespace GSTSConstructionField.QuantaFlux
open GSTGraphV2UnifiedPowerRectangle GSTGraphV2CoupledUFlux GSTGraphV2InfiniteControl
set_option maxHeartbeats 1500000

/-- The two widths share the entire left boundary. -/
def derivative (E N p : ℕ) : ℤ :=
  let c := (unifiedState E N p).core
  3 * potentialWith gstUChargeExact (4^N) (stepWith gstStepCarryExact (4^N) c) -
    potentialWith gstUChargeExact (4^N) c

private theorem split_mass (a E D : ℕ) (hd : 0 < D) :
    a * E / D = a * (E % D) / D + a * (E / D) := by
  have h : a * E = a * (E % D) + D * (a * (E / D)) := by
    calc
      _ = a * (E % D + D * (E / D)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [h, Nat.add_mul_div_left _ _ hd]

private theorem carry_eq (a E D : ℕ) (hd : 0 < D) :
    4 * (a * E % D) / D = (4 * a * (E % D) / D) % 4 := by
  have h := split_mass 4 (a * E) D hd
  rw [← Nat.mul_assoc, split_mass (4*a) E D hd, Nat.mul_assoc 4 a (E/D)] at h
  have lt : 4 * (a * E % D) / D < 4 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hd) (by decide))
  have eq := congrArg (fun i : ℕ => i % 4) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt] at eq
  exact eq.symm

theorem physical (E p : ℕ) :
    field E (3^p) = read (derivative E 1 p) (derivative E 2 p) := by
  have hd : 0 < 3^p := Nat.pow_pos (by decide)
  have hi (m a : ℕ) (e : 64 = m * a) :
      GSTSConstructionField.cell E (3^p) / m = a * (E % 3^p) / 3^p := by
    unfold cell
    rw [Nat.div_div_eq_div_mul, e, Nat.mul_assoc, Nat.mul_comm (3^p)]
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at e)
    exact Nat.mul_div_mul_left _ _ hm
  have h4 := hi 4 16 rfl
  have h16 := hi 16 4 rfl
  have c0 : (graph E 0 p).seven.carry = GSTSConstructionField.cell E (3^p) / 16 := by
    change 4 * (1 * E % 3^p) / 3^p = _
    rw [one_mul, h16]
  have c1 : (graph E 1 p).seven.carry = GSTSConstructionField.cell E (3^p) / 4 % 4 := by
    change 4 * (4 * E % 3^p) / 3^p = _
    rw [carry_eq 4 E _ hd, h4]
  have c2 : (graph E 2 p).seven.carry = GSTSConstructionField.cell E (3^p) % 4 := by
    change 4 * (16 * E % 3^p) / 3^p = _
    rw [carry_eq 16 E _ hd]
    rfl
  have d0 : (graph E 0 p).seven.digit = E / 3^p % 3 := by
    change 1 * E / 3^p % 3 = _
    rw [one_mul]
  have d1 : (graph E 1 p).seven.digit = (GSTSConstructionField.cell E (3^p)/16 + 4*(E/3^p%3))%3 := by
    change 4 * E / 3^p % 3 = _
    rw [split_mass 4 E _ hd, h16]
    simp [Nat.add_mod,Nat.mul_mod]
  have d2 : (graph E 2 p).seven.digit = (GSTSConstructionField.cell E (3^p)/4 + 16*(E/3^p%3))%3 := by
    change 16 * E / 3^p % 3 = _
    rw [split_mass 16 E _ hd, h4]
    simp [Nat.add_mod,Nat.mul_mod]
  simp only [derivative]
  rw [← unified_equationIII_graph_exact, ← unified_equationIII_graph_exact,
    c0,c1,c2,d0,d1,d2]
  rfl
end GSTSConstructionField.QuantaFlux

namespace GSTSConstructionField.QuantaFlux

/-- Both rectangular potentials are taken on one power at one height. -/
def signal (k n : ℕ) : Pulse :=
  read (derivative (4^k) 1 (n+1)) (derivative (4^k) 2 (n+1))

theorem signal_eq (k n : ℕ) : signal k n = row k n :=
  (physical (4^k) (n+1)).symm

/-- R sees only the height and the existing exponent. It can compute
both physical boundaries and the full history from this prefix. -/
def evolve (R : ℕ → ℕ → Pulse) : ℕ → ℕ
  | 0 => 0
  | n+1 => nextDigit (evolve R n) n (R n (evolve R n))

def response (R : ℕ → ℕ → Pulse) : Layer :=
  build (fun n => R n (evolve R n))

theorem response_k (R : ℕ → ℕ → Pulse) (n : ℕ) :
    (response R).k n = evolve R n := by
  change exponent (fun i => R i (evolve R i)) n = _
  induction n with
  | zero => rfl
  | succ n ih => rw [exponent, ih, evolve]

/-- All heights share a single state, including when the request at the
next height is computed from the current state. -/
def Follows (R : ℕ → ℕ → Pulse) (x : Layer) : Prop :=
  ∀ n m, n < m → signal (x.k m) n = R n (x.k n)

theorem follows_response (R : ℕ → ℕ → Pulse) : Follows R (response R) := by
  intro n m lt
  rw [signal_eq, response_k R n]
  exact (tower (fun i => R i (evolve R i)) m).2 n lt

theorem unique_response (R : ℕ → ℕ → Pulse) (x : Layer) (h : Follows R x) :
    x = response R := by
  have hx (n : ℕ) : observe x n = R n (x.k n) := by
    rw [← h n (n+1) (Nat.lt_succ_self _), signal_eq]
    rfl
  have ek (n : ℕ) : x.k n = evolve R n := by
    have b (i : ℕ) : x.k i = exponent (observe x) i :=
      congrArg (fun a : Layer => a.k i) (build_observe x).symm
    induction n with
    | zero => exact b 0
    | succ n ih => rw [b (n+1), exponent, ← b n, hx n, ih, evolve]
  calc
    x = build (observe x) := (build_observe x).symm
    _ = response R := congrArg build (funext fun i => (hx i).trans (congrArg (R i) (ek i)))

/-- No exponent change is spent on a satisfied read. Every unmet read
forces an actual jump, permanent at all higher observation depths. -/
theorem last_resort (R : ℕ → ℕ → Pulse) (n : ℕ) :
    (response R).k (n+1) = (response R).k n ↔
      signal ((response R).k n) n = R n ((response R).k n) := by
  constructor
  · intro h
    have e := follows_response R n (n+1) (Nat.lt_succ_self _)
    rw [h] at e
    exact e
  · rw [signal_eq, response_k, response_k, evolve]
    intro h
    unfold nextDigit
    rw [if_pos h]

#print axioms physical
#print axioms follows_response
#print axioms unique_response
#print axioms last_resort
end GSTSConstructionField.QuantaFlux

namespace GSTSConstructionField.QuantaFlux

/-- The two failed readings can depend on every decision made so far.
When the current reading survives it has priority. -/
def spare (old a b : Pulse) : Pulse :=
  if old ≠ a ∧ old ≠ b then old
  else if a ≠ .idle ∧ b ≠ .idle then .idle
  else if a ≠ .plus ∧ b ≠ .plus then .plus
  else .minus

private theorem spare_spec (old a b : Pulse) :
    spare old a b ≠ a ∧ spare old a b ≠ b ∧
    (old = spare old a b ↔ old ≠ a ∧ old ≠ b) := by
  cases old <;> cases a <;> cases b <;> decide

def repair (A B : ℕ → ℕ → Pulse) (n k : ℕ) : Pulse :=
  spare (signal k n) (A n k) (B n k)

theorem permanent_repair (A B : ℕ → ℕ → Pulse) :
    let x := response (repair A B)
    ∀ n, (x.k (n+1) = x.k n ↔
      signal (x.k n) n ≠ A n (x.k n) ∧ signal (x.k n) n ≠ B n (x.k n)) ∧
    ∀ m > n, signal (x.k m) n ≠ A n (x.k n) ∧ signal (x.k m) n ≠ B n (x.k n) := by
  intro x n
  have h := spare_spec (signal (x.k n) n) (A n (x.k n)) (B n (x.k n))
  refine ⟨(last_resort (repair A B) n).trans h.2.2, ?_⟩
  intro m hm
  have e : signal (x.k m) n = repair A B n (x.k n) :=
    follows_response (repair A B) n m hm
  rw [e]
  exact ⟨h.1,h.2.1⟩

/-- Defeat the current stalled read and the n-th competing graph at the
same height. No preassigned pulse sequence enters this construction. -/
def escape (competitor : ℕ → Layer) : Layer :=
  response (repair (fun n k => signal k n) (fun n _ => observe (competitor n) n))

theorem escape_all (competitor : ℕ → Layer) (n : ℕ) :
    (escape competitor).k (n+1) ≠ (escape competitor).k n ∧
    ∀ m > n, signal ((escape competitor).k m) n ≠ observe (competitor n) n := by
  have h := permanent_repair (fun i k => signal k i)
    (fun i _ => observe (competitor i) i) n
  exact ⟨fun e => ((h.1.mp e).1 rfl), fun m hm => (h.2 m hm).2⟩

theorem outside_every_list (competitor : ℕ → Layer) :
    ∀ n, escape competitor ≠ competitor n := by
  intro n he
  have h := (escape_all competitor n).2 (n+1) (Nat.lt_succ_self _)
  rw [he,signal_eq] at h
  exact h rfl

/-- One coherent physical field differs from each fixed power 4^k
at height k+1 and keeps the difference in every deeper truncation. -/
def beyond : Layer :=
  response (repair (fun n k => signal k n) (fun n _ => signal n n))

theorem beyond_every_power (k m : ℕ) (hm : k < m) :
    signal (beyond.k m) k ≠ signal k k :=
  ((permanent_repair (fun n j => signal j n) (fun n _ => signal n n) k).2 m hm).2

#print axioms permanent_repair
#print axioms escape_all
#print axioms outside_every_list
#print axioms beyond_every_power
end GSTSConstructionField.QuantaFlux
