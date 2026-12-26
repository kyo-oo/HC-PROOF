import Mathlib

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GSTV2

/-!
# GST V2 production infinite-control core

This module is intentionally independent of `ErdosTernary2.lean`.
It contains only all-Nat information/control primitives that can be imported
by the monolith without creating a circular proof dependency.
-/

inductive Space
  | null
  | altMinus
  | gstPlus
  deriving DecidableEq, Repr

def digit (N k : Nat) : Nat := N / 3^k % 3

def cellMass (carry d : Nat) : Nat := carry + 4*d

def cellOutput (carry d : Nat) : Nat := cellMass carry d % 3

def cellNextCarry (carry d : Nat) : Nat := cellMass carry d / 3

theorem cell_mass_conservation (carry d : Nat) :
    cellMass carry d = cellOutput carry d + 3 * cellNextCarry carry d := by
  unfold cellMass cellOutput cellNextCarry
  exact (Nat.mod_add_div (carry + 4*d) 3).symm

def omegaTransfer (t N k : Nat) : Nat := 3^(t+1+k) * digit N k

def omegaPast (t N K : Nat) : Nat :=
  Finset.sum (Finset.range K) (fun k => omegaTransfer t N k)

def omegaFuture (t N K : Nat) : Nat := 3^(t+1+K) * (N / 3^K)

theorem digit_prefix_value (N K : Nat) :
    Finset.sum (Finset.range K) (fun k => 3^k * digit N k) = N % 3^K := by
  induction K with
  | zero =>
      change 0 = N % 1
      exact (Nat.mod_one N).symm
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      unfold digit
      rw [Nat.pow_succ, Nat.mod_mul]

theorem omega_past_closed (t N K : Nat) :
    omegaPast t N K = 3^(t+1) * (N % 3^K) := by
  unfold omegaPast omegaTransfer
  calc
    Finset.sum (Finset.range K) (fun k => 3^(t+1+k) * digit N k) =
        Finset.sum (Finset.range K) (fun k => 3^(t+1) * (3^k * digit N k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Nat.pow_add]
          ring
    _ = 3^(t+1) * Finset.sum (Finset.range K) (fun k => 3^k * digit N k) := by
          rw [Finset.mul_sum]
    _ = 3^(t+1) * (N % 3^K) := by
          rw [digit_prefix_value]

theorem omega_past_future_conservation (t N K : Nat) :
    omegaPast t N K + omegaFuture t N K = 3^(t+1) * N := by
  rw [omega_past_closed]
  unfold omegaFuture
  have hpow : 3^(t+1+K) = 3^(t+1) * 3^K := by
    rw [Nat.pow_add]
  rw [hpow]
  have hsplit : N = N % 3^K + 3^K * (N / 3^K) := by
    have h := Nat.mod_add_div N (3^K)
    omega
  calc
    3^(t+1) * (N % 3^K) +
        (3^(t+1) * 3^K) * (N / 3^K) =
      3^(t+1) * (N % 3^K + 3^K * (N / 3^K)) := by ring
    _ = 3^(t+1) * N := by rw [← hsplit]

theorem omega_past_step (t N K : Nat) :
    omegaPast t N (K+1) = omegaPast t N K + omegaTransfer t N K := by
  unfold omegaPast
  rw [Finset.sum_range_succ]


/-! ## Exact multiscale decomposition -/

/-- **OMEGA PAST COCYCLE.**  Reading a prefix of length `K+L` is exactly
reading the first `K` digits and then reading the next `L` digits in the
renormalized suffix world.  The second block automatically carries the
correct absolute ternary scale. -/
theorem omega_past_add_exact (t N K L : Nat) :
    omegaPast t N (K+L) =
      omegaPast t N K +
        omegaPast (t+K) (N / 3^K) L := by
  rw [omega_past_closed, omega_past_closed, omega_past_closed]
  have hmod :
      N % 3^(K+L) =
        N % 3^K + 3^K * ((N / 3^K) % 3^L) := by
    rw [Nat.pow_add, Nat.mod_mul]
  have hscale :
      3^(t+K+1) = 3^(t+1) * 3^K := by
    rw [show t+K+1 = (t+1)+K by omega, Nat.pow_add]
  rw [hmod, hscale]
  ring

/-- **OMEGA FUTURE SEMIGROUP.**  Discarding `K+L` digits in one move is
identical to discarding `K` digits and then `L` more in the renormalized
suffix world. -/
theorem omega_future_add_exact (t N K L : Nat) :
    omegaFuture t N (K+L) =
      omegaFuture (t+K) (N / 3^K) L := by
  unfold omegaFuture
  have hdiv :
      N / 3^(K+L) = (N / 3^K) / 3^L := by
    rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [hdiv]
  have hexp : t + 1 + (K+L) = t + K + 1 + L := by omega
  rw [hexp]

/-- **TWO-STAGE CONSERVATION.**  Past information from the first block,
past information from the renormalized second block, and the twice-renormalized
future reconstruct the original scaled state exactly. -/
theorem omega_two_stage_conservation (t N K L : Nat) :
    omegaPast t N K +
        omegaPast (t+K) (N / 3^K) L +
      omegaFuture (t+K) (N / 3^K) L =
        3^(t+1) * N := by
  rw [← omega_past_add_exact t N K L,
      ← omega_future_add_exact t N K L]
  exact omega_past_future_conservation t N (K+L)

/-- The multiscale decomposition is lossless at every pair of cut depths. -/
theorem omega_multiscale_crown :
    (∀ t N K L,
      omegaPast t N (K+L) =
        omegaPast t N K +
          omegaPast (t+K) (N / 3^K) L)
    ∧
    (∀ t N K L,
      omegaFuture t N (K+L) =
        omegaFuture (t+K) (N / 3^K) L)
    ∧
    (∀ t N K L,
      omegaPast t N K +
          omegaPast (t+K) (N / 3^K) L +
        omegaFuture (t+K) (N / 3^K) L =
          3^(t+1) * N) :=
  ⟨omega_past_add_exact, omega_future_add_exact,
    omega_two_stage_conservation⟩

#check omega_past_add_exact
#check omega_future_add_exact
#check omega_two_stage_conservation
#check omega_multiscale_crown
#print axioms omega_multiscale_crown

end GSTV2

/-! ## Further results -/

namespace GSTV2

/-- Read an arbitrary partition of the digit stream. A zero-width
observation is permitted and consumes no information. -/
def partitionMass (t N : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => omegaPast t N k + partitionMass (t+k) (N/3^k) ks

theorem partition_exact (ks : List Nat) (t N : Nat) :
    partitionMass t N ks = omegaPast t N ks.sum := by
  induction ks generalizing t N with
  | nil => simp [partitionMass, omegaPast]
  | cons k ks ih =>
    rw [partitionMass, ih, List.sum_cons, omega_past_add_exact]

/-- Equality for every input detects the total observed width exactly.
A single trit at the smaller cut separates unequal partitions. -/
theorem partitions_equivalent_iff (ks ls : List Nat) :
    (∀ N, partitionMass 0 N ks = partitionMass 0 N ls) ↔ ks.sum = ls.sum := by
  simp only [partition_exact, omega_past_closed]
  constructor
  · intro h
    have sep (a b : Nat) (hab : a < b) :
        3^(0+1) * (3^a % 3^a) ≠ (3^(0+1) * (3^a % 3^b) : Nat) := by
      have hp : 0 < (3:Nat)^a := Nat.pow_pos (by decide)
      rw [Nat.mod_self, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) hab)]
      omega
    rcases Nat.lt_trichotomy ks.sum ls.sum with hl|he|hg
    · exact False.elim (sep _ _ hl (h _))
    · exact he
    · exact False.elim (sep _ _ hg (h _).symm)
  · intro h N; rw [h]

#print axioms partitions_equivalent_iff
end GSTV2

namespace GSTV2
/-- Uniform control of a tree of variable cumulative widths. If all
exceptional valuations are excluded by a previous half-depth cut,
one first obtains a uniform linear upper bound. -/
theorem pruned_width_bound (U : Nat → Nat) (a c : Nat)
    (start : U 0 ≤ c)
    (recur : ∀ n, 0 < n → ∃ j, 2*j ≤ n ∧ U n ≤ a*n+c+U j) :
    ∀ n, U n ≤ (2*a+2*c)*n+c := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n; simpa using start
    obtain ⟨j,hj,b⟩ := recur n (by omega)
    have t := ih j (by omega)
    have u := Nat.mul_le_mul_left (a+c) hj
    have v := Nat.mul_le_mul_left c (show 1 ≤ n by omega)
    have f : (2*a+2*c)*j ≤ (a+c)*n := by
      rw [show (2*a+2*c)*j=(a+c)*(2*j) by grind]
      exact u
    have e : (2*a+2*c)*n=2*(a*n+c*n) := by grind
    rw [Nat.add_mul a c n] at f
    omega
#print axioms pruned_width_bound
end GSTV2
