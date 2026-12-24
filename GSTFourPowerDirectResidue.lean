import Mathlib

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

namespace GSTFourPowerDirectResidue

/-- Pure ternary digit, deliberately independent of every Graph-V2 module. -/
def digit3 (R p : Nat) : Nat := R / 3^p % 3

/-- Exact quotient in `4^(3^r) = 1 + 3^(r+1) * lteCoeff r`.
Kept here so the direct proof spine has no dependency on the Graph-V2
exponential/relocation tower. -/
def lteCoeff : Nat → Nat
  | 0 => 1
  | r+1 =>
      let c := lteCoeff r
      c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3

/-- Exact power-of-four LTE identity at every ternary scale. -/
theorem pow4_three_power_lte_exact : ∀ r : Nat,
    4^(3^r) = 1 + 3^(r+1) * lteCoeff r
  | 0 => by norm_num [lteCoeff]
  | r+1 => by
      have ih := pow4_three_power_lte_exact r
      calc
        4^(3^(r+1)) = (4^(3^r))^3 := by
          rw [Nat.pow_succ, Nat.pow_mul]
        _ = (1 + 3^(r+1) * lteCoeff r)^3 := by rw [ih]
        _ = 1 + 3^((r+1)+1) * lteCoeff (r+1) := by
          simp only [lteCoeff]
          rw [show (r+1)+1 = r+2 by omega]
          have h1 : 3^(r+1) = 3^r * 3 := by
            rw [Nat.pow_succ]
          have h2 : 3^(2*r+1) = (3^r)^2 * 3 := by
            calc
              3^(2*r+1) = 3^((r+r)+1) := by congr 1 <;> omega
              _ = 3^(r+r) * 3 := by rw [Nat.pow_succ]
              _ = (3^r * 3^r) * 3 := by rw [Nat.pow_add]
              _ = (3^r)^2 * 3 := by ring
          have h3 : 3^(r+2) = 3^r * 9 := by
            calc
              3^(r+2) = 3^((r+1)+1) := by congr 1 <;> omega
              _ = 3^(r+1) * 3 := by rw [Nat.pow_succ]
              _ = 3^r * 9 := by rw [h1]; ring
          rw [h3, h1, h2]
          ring

/-- The exact LTE quotient is always one modulo three. -/
theorem lteCoeff_mod3_one : ∀ r : Nat, lteCoeff r % 3 = 1
  | 0 => by decide
  | r+1 => by
      have ih := lteCoeff_mod3_one r
      simp only [lteCoeff]
      have hpow1 : 3^(r+1) % 3 = 0 := by
        rw [Nat.pow_succ]
        simp
      have hpow2 : 3^(2*r+1) % 3 = 0 := by
        rw [Nat.pow_succ]
        simp
      simp [Nat.add_mod, Nat.mul_mod, hpow1, hpow2, ih]

/-- Any multiple of the scale exponent is one modulo the next ternary cut. -/
theorem pow4_scaled_mod_next (r u : Nat) :
    4^(3^r * u) % 3^(r+1) = 1 := by
  have hA := pow4_three_power_lte_exact r
  rw [Nat.pow_mul, hA, Nat.pow_mod]
  have hMgt1 : 1 < 3^(r+1) := by
    have h3 : 3^1 ≤ 3^(r+1) :=
      Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega)
    norm_num at h3 ⊢
  have hbase : (1 + 3^(r+1) * lteCoeff r) % 3^(r+1) = 1 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hMgt1]
  simpa [hbase, Nat.mod_eq_of_lt hMgt1]

/-- A ternary digit at row `p` is determined by the residue modulo `3^(p+1)`. -/
theorem digit3_eq_of_mod_next
    (R S p : Nat)
    (hmod : R % 3^(p+1) = S % 3^(p+1)) :
    digit3 R p = digit3 S p := by
  unfold digit3
  have hpow : 3^(p+1) = 3^p * 3 := by
    rw [Nat.pow_succ]
  have hfull : R % (3^p * 3) = S % (3^p * 3) := by
    simpa [hpow] using hmod
  have hR : R % (3^p * 3) =
      R % 3^p + 3^p * (R / 3^p % 3) := by
    rw [Nat.mod_mul]
  have hS : S % (3^p * 3) =
      S % 3^p + 3^p * (S / 3^p % 3) := by
    rw [Nat.mod_mul]
  have hdvd : 3^p ∣ 3^(p+1) := Nat.pow_dvd_pow 3 (by omega)
  have hRlow := Nat.mod_mod_of_dvd R hdvd
  have hSlow := Nat.mod_mod_of_dvd S hdvd
  have hlow : R % 3^p = S % 3^p := by
    calc
      R % 3^p = (R % 3^(p+1)) % 3^p := hRlow.symm
      _ = (S % 3^(p+1)) % 3^p := by rw [hmod]
      _ = S % 3^p := hSlow
  rw [hR, hS, hlow] at hfull
  have hmul : 3^p * (R / 3^p % 3) =
      3^p * (S / 3^p % 3) := by omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^p) hmul

/-- Row `p` of `4^K` is periodic in `K` with exponent period `3^p`. -/
theorem pow4_digit_period
    (p K u : Nat) :
    digit3 (4^(K + 3^p*u)) p = digit3 (4^K) p := by
  apply digit3_eq_of_mod_next
  rw [Nat.pow_add, Nat.mul_mod]
  rw [pow4_scaled_mod_next p u]
  simp


/-! ## Exponent quotient factorization -/

/-- Row `p` does not merely have period `3^p`: it factors exactly through
the exponent residue class modulo `3^p`. -/
theorem pow4_digit_eq_residue_representative
    (p K : Nat) :
    digit3 (4^K) p =
      digit3 (4^(K % 3^p)) p := by
  have hs := Nat.mod_add_div K (3^p)
  have hshape :
      K = K % 3^p + 3^p * (K / 3^p) := by
    simpa [Nat.add_comm, Nat.mul_comm] using hs.symm
  calc
    digit3 (4^K) p =
        digit3 (4^(K % 3^p + 3^p * (K / 3^p))) p := by
          exact congrArg (fun e : Nat => digit3 (4^e) p) hshape
    _ = digit3 (4^(K % 3^p)) p :=
      pow4_digit_period p (K % 3^p) (K / 3^p)

/-- **FINITE-QUOTIENT CLASSIFIER.**  Equal exponent residues modulo `3^p`
force exactly equal row-`p` ternary digits.  Hence every row of the
four-power digit field descends to the finite exponent quotient
`Nat / 3^p` without any additional hypothesis. -/
theorem pow4_digit_eq_of_exponent_mod
    (p K L : Nat)
    (hmod : K % 3^p = L % 3^p) :
    digit3 (4^K) p = digit3 (4^L) p := by
  rw [pow4_digit_eq_residue_representative p K,
      pow4_digit_eq_residue_representative p L,
      hmod]

/-- Consecutive row values are therefore determined entirely by one residue
representative and its successor. -/
theorem pow4_digit_pair_eq_residue_pair
    (p K : Nat) :
    (digit3 (4^K) p, digit3 (4^(K+1)) p) =
      (digit3 (4^(K % 3^p)) p,
        digit3 (4^((K+1) % 3^p)) p) := by
  rw [pow4_digit_eq_residue_representative p K,
      pow4_digit_eq_residue_representative p (K+1)]


/-- Every power of four is one modulo three. -/
theorem pow4_mod3_one (m : Nat) : 4^m % 3 = 1 := by
  rw [Nat.pow_mod]
  norm_num

/-- Adding one exponent trit at scale `3^p` shifts row `p+1` by one modulo 3. -/
theorem pow4_exponent_lift_one_digit
    (p m c : Nat)
    (hA : 4^(3^p) = 1 + 3^(p+1)*c)
    (hc : c % 3 = 1) :
    digit3 (4^(m + 3^p)) (p+1) =
      (digit3 (4^m) (p+1) + 1) % 3 := by
  let L := 3^(p+1)
  have hL : 0 < L := by
    dsimp [L]
    exact Nat.pow_pos (by decide)
  have hpow : 4^(m + 3^p) = 4^m * (1 + L*c) := by
    rw [Nat.pow_add, hA]
  have hshape : 4^m * (1 + L*c) = 4^m + L * (4^m*c) := by ring
  unfold digit3
  rw [show 3^(p+1) = L by rfl, hpow, hshape]
  rw [Nat.add_mul_div_left _ _ hL]
  rw [Nat.add_mod, Nat.mul_mod, pow4_mod3_one, hc]

/-- Adding exponent trit two shifts row `p+1` by two modulo 3. -/
theorem pow4_exponent_lift_two_digit
    (p m c : Nat)
    (hA : 4^(3^p) = 1 + 3^(p+1)*c)
    (hc : c % 3 = 1) :
    digit3 (4^(m + 2*3^p)) (p+1) =
      (digit3 (4^m) (p+1) + 2) % 3 := by
  have h1 := pow4_exponent_lift_one_digit p m c hA hc
  have h2 := pow4_exponent_lift_one_digit p (m + 3^p) c hA hc
  have hexp : m + 2*3^p = (m + 3^p) + 3^p := by omega
  rw [hexp]
  rw [h2, h1]
  have hd : digit3 (4^m) (p+1) < 3 := by
    unfold digit3
    exact Nat.mod_lt _ (by decide)
  omega

/-- Canonical ternary-exponent digit lift. -/
theorem pow4_exponent_trit_lift_digit
    (p m a : Nat)
    (ha : a < 3) :
    digit3 (4^(m + a*3^p)) (p+1) =
      (digit3 (4^m) (p+1) + a) % 3 := by
  have hA := pow4_three_power_lte_exact p
  have hc := lteCoeff_mod3_one p
  have haCases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases haCases with h0 | h1 | h2
  · subst a
    simp only [Nat.zero_mul, Nat.add_zero]
    have hd : digit3 (4^m) (p+1) < 3 := by
      unfold digit3
      exact Nat.mod_lt _ (by decide)
    omega
  · subst a
    simpa using pow4_exponent_lift_one_digit p m (lteCoeff p) hA hc
  · subst a
    simpa using pow4_exponent_lift_two_digit p m (lteCoeff p) hA hc

/-- Exponent residues five and six modulo nine have a shared row-two digit 2. -/
theorem row_two_overlap_of_mod9_five_or_six
    (L : Nat) (hres : L % 9 = 5 ∨ L % 9 = 6) :
    digit3 (4^L) 2 = 2 ∧ digit3 (4^(L+1)) 2 = 2 := by
  rcases hres with h5 | h6
  · have hs := Nat.mod_add_div L 9
    rw [h5] at hs
    have hshape : L = 5 + 9 * (L / 9) := by
      simpa [Nat.add_comm, Nat.mul_comm] using hs.symm
    have hshape1 : L+1 = 6 + 9 * (L / 9) := by omega
    constructor
    · rw [hshape]
      calc
        digit3 (4 ^ (5 + 9 * (L / 9))) 2 = digit3 (4^5) 2 :=
          pow4_digit_period 2 5 (L/9)
        _ = 2 := by norm_num [digit3]
    · rw [hshape1]
      calc
        digit3 (4 ^ (6 + 9 * (L / 9))) 2 = digit3 (4^6) 2 :=
          pow4_digit_period 2 6 (L/9)
        _ = 2 := by norm_num [digit3]
  · have hs := Nat.mod_add_div L 9
    rw [h6] at hs
    have hshape : L = 6 + 9 * (L / 9) := by
      simpa [Nat.add_comm, Nat.mul_comm] using hs.symm
    have hshape1 : L+1 = 7 + 9 * (L / 9) := by omega
    constructor
    · rw [hshape]
      calc
        digit3 (4 ^ (6 + 9 * (L / 9))) 2 = digit3 (4^6) 2 :=
          pow4_digit_period 2 6 (L/9)
        _ = 2 := by norm_num [digit3]
    · rw [hshape1]
      calc
        digit3 (4 ^ (7 + 9 * (L / 9))) 2 = digit3 (4^7) 2 :=
          pow4_digit_period 2 7 (L/9)
        _ = 2 := by norm_num [digit3]

/-- Exact row-two residue classification. -/
theorem row_two_overlap_iff_mod9_five_or_six
    (L : Nat) :
    (digit3 (4^L) 2 = 2 ∧ digit3 (4^(L+1)) 2 = 2) ↔
      (L % 9 = 5 ∨ L % 9 = 6) := by
  constructor
  · intro hov
    let r := L % 9
    have hr : r < 9 := by
      dsimp [r]
      exact Nat.mod_lt _ (by norm_num)
    have hs := Nat.mod_add_div L 9
    have hshape : L = r + 9 * (L / 9) := by
      dsimp [r]
      omega
    have hshape1 : L + 1 = (r + 1) + 9 * (L / 9) := by
      omega
    have h0 : digit3 (4^r) 2 = 2 := by
      have h := hov.1
      rw [hshape] at h
      have hperiod := pow4_digit_period 2 r (L / 9)
      norm_num at hperiod
      rw [hperiod] at h
      exact h
    have h1 : digit3 (4^(r+1)) 2 = 2 := by
      have h := hov.2
      rw [hshape1] at h
      have hperiod := pow4_digit_period 2 (r+1) (L / 9)
      norm_num at hperiod
      rw [hperiod] at h
      exact h
    have hres : r = 5 ∨ r = 6 := by
      interval_cases r <;> norm_num [digit3] at *
    simpa [r] using hres
  · exact row_two_overlap_of_mod9_five_or_six L

/-- Direct obstruction: global common-two failure excludes both row-two classes. -/
theorem no_common_two_forbids_mod9_five_six
    (K : Nat)
    (hNo : ¬ ∃ p : Nat, 1 ≤ p ∧
      digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2) :
    K % 9 ≠ 5 ∧ K % 9 ≠ 6 := by
  constructor
  · intro h5
    apply hNo
    refine ⟨2, by norm_num, ?_⟩
    exact row_two_overlap_of_mod9_five_or_six K (Or.inl h5)
  · intro h6
    apply hNo
    refine ⟨2, by norm_num, ?_⟩
    exact row_two_overlap_of_mod9_five_or_six K (Or.inr h6)

#check digit3
#check pow4_three_power_lte_exact
#check lteCoeff_mod3_one
#check pow4_scaled_mod_next
#check digit3_eq_of_mod_next
#check pow4_digit_period
#check pow4_digit_eq_residue_representative
#check pow4_digit_eq_of_exponent_mod
#check pow4_digit_pair_eq_residue_pair
#check pow4_exponent_trit_lift_digit
#check row_two_overlap_of_mod9_five_or_six
#check row_two_overlap_iff_mod9_five_or_six
#check no_common_two_forbids_mod9_five_six
#print axioms pow4_three_power_lte_exact
#print axioms lteCoeff_mod3_one
#print axioms pow4_scaled_mod_next
#print axioms digit3_eq_of_mod_next
#print axioms pow4_digit_period
#print axioms pow4_digit_eq_of_exponent_mod
#print axioms pow4_exponent_trit_lift_digit
#print axioms row_two_overlap_of_mod9_five_or_six
#print axioms row_two_overlap_iff_mod9_five_or_six
#print axioms no_common_two_forbids_mod9_five_six

end GSTFourPowerDirectResidue

/-! ## Further results -/

namespace GSTFourPowerDirectResidue

/-- The first k nonconstant rows classify the exponent modulo 3^k.
The converse recovers the exponent trits in order. -/
theorem exponent_prefix_iff (k m n : Nat) :
    (∀ j, j < k → digit3 (4^m) (j+1) = digit3 (4^n) (j+1)) ↔
      m % 3^k = n % 3^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have split (x : Nat) : x % 3^(k+1) = x % 3^k + (x/3^k%3)*3^k := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (3^k)]
    have row (x : Nat) :
        digit3 (4^x) (k+1) = (digit3 (4^(x%3^k)) (k+1) + x/3^k%3)%3 := by
      rw [pow4_digit_eq_residue_representative (k+1) x, split,
        pow4_exponent_trit_lift_digit _ _ _ (Nat.mod_lt _ (by decide))]
    constructor
    · intro h
      have low := ih.mp (fun j hj => h j (by omega))
      have top := h k (by omega)
      rw [row m, row n, low] at top
      have high : m/3^k%3 = n/3^k%3 := by omega
      rw [split, split n, low, high]
    · intro h j hj
      by_cases e : j = k
      · subst j; exact pow4_digit_eq_of_exponent_mod _ _ _ h
      have low := congrArg (fun a => a % 3^k) h
      simp only [Nat.pow_succ, Nat.mod_mul_right_mod] at low
      exact ih.mpr low j (by omega)

#print axioms exponent_prefix_iff
end GSTFourPowerDirectResidue

namespace GSTFourPowerDirectResidue

/-- Indicator for avoiding a simultaneous two in rows 1 through k of
the two consecutive powers. Row zero is always (1,1). -/
def clearPair (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if digit3 (4^m) (k+1) = 2 ∧ digit3 (4^(m+1)) (k+1) = 2
            then 0 else clearPair m k

def pairCarry (m k : Nat) := 4 * (4^m % 3^(k+1)) / 3^(k+1)

def pairMass (k : Nat) (w : Nat → Nat) :=
  Finset.sum (Finset.range (3^k)) (fun m => clearPair m k * w (pairCarry m k))

def pairCount (k : Nat) := pairMass k (fun _ => 1)

private theorem pair_step (m k : Nat) :
    let d := digit3 (4^m) (k+1)
    let c := pairCarry m k
    pairCarry m (k+1) = (c+4*d)/3 ∧ digit3 (4^(m+1)) (k+1) = (c+4*d)%3 := by
  have hp : 0 < (3:Nat)^(k+1) := Nat.pow_pos (by decide)
  dsimp only [pairCarry, digit3]
  constructor
  · rw [Nat.pow_succ 3 (k+1), Nat.mod_mul, Nat.mul_add, Nat.mul_left_comm 4 (3^(k+1)),
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp]
  · have h : 4^(m+1) = 4*(4^m % 3^(k+1)) + 3^(k+1)*(4*(4^m/3^(k+1))) := by
      rw [Nat.mul_left_comm (3^(k+1)) 4, ← Nat.mul_add, Nat.mod_add_div, Nat.pow_succ,
        Nat.mul_comm]
    rw [h, Nat.add_mul_div_left _ _ hp]
    omega

private theorem pair_stable (m n k : Nat) (he : m%3^k = n%3^k) :
    clearPair m k = clearPair n k ∧ pairCarry m k = pairCarry n k := by
  induction k with
  | zero => simp [clearPair, pairCarry, pow4_mod3_one]
  | succ k ih =>
    have low := congrArg (fun a => a % 3^k) he
    simp only [Nat.pow_succ, Nat.mod_mul_right_mod] at low
    obtain ⟨heq,hc⟩ := ih low
    have hd := pow4_digit_eq_of_exponent_mod _ _ _ he
    simp only [clearPair]
    rw [(pair_step m k).1, (pair_step n k).1,
      (pair_step m k).2, (pair_step n k).2, heq, hc, hd]
    exact ⟨rfl,rfl⟩

private def branchMass (w : Nat → Nat) (c d : Nat) :=
  if d = 2 ∧ (c+4*d)%3 = 2 then 0 else w ((c+4*d)/3)

private def advance (w : Nat → Nat) (c : Nat) :=
  branchMass w c 0 + branchMass w c 1 + branchMass w c 2

private theorem three_lifts (m k : Nat) (w : Nat → Nat) :
    let f := fun n => clearPair n (k+1) * w (pairCarry n (k+1))
    f m + f (3^k+m) + f (3^k+3^k+m) = clearPair m k * advance w (pairCarry m k) := by
  let d := digit3 (4^m) (k+1)
  let c := pairCarry m k
  let f := fun n => clearPair n (k+1) * w (pairCarry n (k+1))
  have lift (a : Nat) (ha : a < 3) :
      f (m+a*3^k) = clearPair m k * branchMass w c ((d+a)%3) := by
    obtain ⟨he,hc⟩ := pair_stable (m+a*3^k) m k (by simp)
    dsimp only [f,c,d,branchMass]
    rw [clearPair, (pair_step _ k).1, (pair_step _ k).2, hc, he,
        pow4_exponent_trit_lift_digit k m a ha]
    split <;> simp
  change f m + f (3^k+m) + f (3^k+3^k+m) = clearPair m k * advance w c
  have h0 := lift 0 (by decide)
  have h1 := lift 1 (by decide)
  have h2 := lift 2 (by decide)
  rw [Nat.zero_mul, Nat.add_zero] at h0
  rw [Nat.one_mul, Nat.add_comm m] at h1
  rw [Nat.two_mul, Nat.add_comm m] at h2
  rw [h0,h1,h2,advance, Nat.mul_add, Nat.mul_add]
  have hd : d < 3 := Nat.mod_lt _ (by decide)
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with e|e|e <;>
    rw [e] <;> norm_num <;> omega

private theorem pairMass_succ (k : Nat) (w : Nat → Nat) :
    pairMass (k+1) w = pairMass k (advance w) := by
  unfold pairMass
  rw [show (3:Nat)^(k+1) = 3^k+3^k+3^k by rw [Nat.pow_succ]; omega,
    Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => three_lifts m k w)

/-- Exact census of non-overlap classes modulo 3^k. The three initial
counts are 1, 3, 7. No limiting or independence assumption is needed. -/
theorem pairCount_recurrence (k : Nat) :
    pairCount (k+3) + 2*pairCount k = 2*pairCount (k+2) + 2*pairCount (k+1) := by
  let w : Nat → Nat := fun _ => 1
  have localLaw (c : Nat) (hc : c < 4) :
      advance (advance (advance w)) c + 2*w c =
      2*advance (advance w) c + 2*advance w c := by
    dsimp only [w]
    interval_cases c <;> decide
  unfold pairCount
  rw [pairMass_succ (k+2), pairMass_succ (k+1), pairMass_succ k,
    pairMass_succ (k+1), pairMass_succ k, pairMass_succ k]
  unfold pairMass
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hc : pairCarry m k < 4 := by
    have hp : 0 < (3:Nat)^(k+1) := Nat.pow_pos (by decide)
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by decide)
  have h := congrArg (fun x => clearPair m k * x) (localLaw _ hc)
  dsimp only [w] at h
  simp only [Nat.mul_add, Nat.mul_left_comm (clearPair m k) 2] at h
  exact h

theorem pairCount_initial : pairCount 0 = 1 ∧ pairCount 1 = 3 ∧ pairCount 2 = 7 := by
  have base (w : Nat → Nat) : pairMass 0 w = w 1 := by
    simp [pairMass, clearPair, pairCarry]
  unfold pairCount
  rw [pairMass_succ 1, pairMass_succ 0, pairMass_succ 0, base, base, base]
  decide

#print axioms pairCount_initial
#print axioms pairCount_recurrence
end GSTFourPowerDirectResidue

namespace GSTFourPowerDirectResidue

theorem clearPair_spec (m k : Nat) :
    clearPair m k = 1 ↔ ∀ i, i < k →
      ¬ (digit3 (4^m) (i+1) = 2 ∧ digit3 (4^(m+1)) (i+1) = 2) := by
  induction k with
  | zero => simp [clearPair]
  | succ k ih =>
    rw [clearPair]
    split
    · rename_i h
      exact ⟨fun he => by omega, fun ha => False.elim (ha k (by omega) h)⟩
    · rename_i h
      rw [ih]
      constructor
      · intro ha i hi
        by_cases he : i = k
        · subst i; exact h
        · exact ha i (by omega)
      · exact fun ha i hi => ha i (by omega)

private theorem mass_le (k a b : Nat) (v w : Nat → Nat)
    (h : ∀ c, c < 4 → a*v c ≤ b*w c) :
    a*pairMass k v ≤ b*pairMass k w := by
  unfold pairMass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  have hc : pairCarry m k < 4 := by
    have hp : 0 < (3:Nat)^(k+1) := Nat.pow_pos (by decide)
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by decide)
  rw [Nat.mul_left_comm a, Nat.mul_left_comm b]
  exact Nat.mul_le_mul_left _ (h _ hc)

/-- Integer certificates pin the exponential rate to within 0.001.
The lower certificate pays for every surviving word. The upper one
bounds the total by the initial weight ratio times the geometric rate. -/
theorem pairCount_bounds (k : Nat) :
    2481^k ≤ 1000^k * pairCount k ∧
    1000 * (1000^k * pairCount k) ≤ 1482 * 2482^k := by
  let l : Nat → Nat := fun c => if c = 0 then 10000 else if c = 3 then 11935 else 14810
  let u : Nat → Nat := fun c => if c = 0 then 1000 else if c = 3 then 1195 else 1482
  have base (w : Nat → Nat) : pairMass 0 w = w 1 := by simp [pairMass, clearPair, pairCarry]
  have lo : 14810 * 2481^k ≤ 1000^k * pairMass k l := by
    induction k with
    | zero => rw [base]; dsimp only [l]; decide
    | succ n ih =>
      have h := mass_le n 2481 1000 l (advance l)
        (by intro c hc; dsimp only [l]; interval_cases c <;> decide)
      rw [Nat.pow_succ, Nat.pow_succ, pairMass_succ]
      calc
        _ = (14810 * 2481^n)*2481 := by ac_rfl
        _ ≤ (1000^n * pairMass n l)*2481 := Nat.mul_le_mul_right _ ih
        _ = 1000^n * (2481*pairMass n l) := by ac_rfl
        _ ≤ 1000^n * (1000*pairMass n (advance l)) := Nat.mul_le_mul_left _ h
        _ = _ := by ac_rfl
  have hi : 1000^k * pairMass k u ≤ 1482 * 2482^k := by
    clear lo
    induction k with
    | zero => rw [base]; dsimp only [u]; decide
    | succ n ih =>
      have h := mass_le n 1000 2482 (advance u) u
        (by intro c hc; dsimp only [u]; interval_cases c <;> decide)
      rw [Nat.pow_succ, Nat.pow_succ, pairMass_succ]
      calc
        _ = 1000^n * (1000 * pairMass n (advance u)) := by ac_rfl
        _ ≤ 1000^n * (2482 * pairMass n u) := Nat.mul_le_mul_left _ h
        _ = (1000^n * pairMass n u) * 2482 := by ac_rfl
        _ ≤ (1482 * 2482^n) * 2482 := Nat.mul_le_mul_right _ ih
        _ = _ := by ac_rfl
  have hl := mass_le k 1 14810 l (fun _ => 1)
    (by intro c hc; dsimp only [l]; interval_cases c <;> decide)
  have hu := mass_le k 1000 1 (fun _ => 1) u
    (by intro c hc; dsimp only [u]; interval_cases c <;> decide)
  rw [Nat.one_mul] at hl hu
  unfold pairCount
  constructor
  · have h := Nat.le_trans lo (Nat.mul_le_mul_left _ hl)
    rw [Nat.mul_left_comm (1000^k) 14810] at h
    omega
  · rw [Nat.mul_left_comm 1000]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hu) hi

theorem clearPair_binary (m k : Nat) : clearPair m k = 0 ∨ clearPair m k = 1 := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih =>
    rw [clearPair]
    split
    · exact Or.inl rfl
    · exact ih

#print axioms clearPair_spec
#print axioms clearPair_binary
#print axioms pairCount_bounds
end GSTFourPowerDirectResidue
