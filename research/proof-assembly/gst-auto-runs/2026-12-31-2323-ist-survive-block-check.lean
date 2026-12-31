import Lean
namespace GSTSurviveBlockExtractedCheck

def digit3 (R p : Nat) : Nat := R / 3^p % 3
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p
def twoI (d : Nat) : Int := if d=2 then 1 else 0
def midDigit (C d : Nat) : Nat := (C/2 + 2*d)%3
def finalMicroDigit (C d : Nat) : Nat := (C%2 + 2*midDigit C d)%3
def surviveI (C d : Nat) : Int :=
  twoI d * twoI (midDigit C d) + twoI (midDigit C d) * twoI (finalMicroDigit C d)
def infoPotential (d : Nat) : Int := 112*twoI d - 56*Int.ofNat d
def mask (R : Nat) : List Int := (List.range 6).map (fun p => infoPotential (digit3 R p))
def source (R : Nat) : Int := ((List.range 6).map (fun p => (3:Int)^p*surviveI (carry4 R p) (digit3 R p))).sum
theorem left_boundary : mask 61 = mask 79 := by decide
theorem right_boundary : mask (4*61) = mask (4*79) := by decide
theorem lower_carry : carry4 61 0 = 0 ∧ carry4 79 0 = 0 := by decide
theorem upper_carry : carry4 61 6 = 0 ∧ carry4 79 6 = 0 := by decide
theorem survive_incidence : source 61 = 0 ∧ source 79 = 72 := by decide
theorem mixed_source_difference : 56*(source 79-source 61) = 4032 := by decide

theorem high_div (a b p : Nat) (ha : a < 729) :
    (a+729*b) / 3^(6+p) = b / 3^p := by
  rw [Nat.pow_add]
  change (a+729*b)/(729*3^p) = b/3^p
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem high_digit (a b p : Nat) (ha : a < 729) :
    digit3 (a+729*b) (6+p) = digit3 b p := by
  unfold digit3
  rw [high_div a b p ha]

theorem low_mod (a b p : Nat) (hp : p ≤ 6) :
    (a+729*b)%3^p = a%3^p := by
  obtain ⟨c,hc⟩ := Nat.pow_dvd_pow 3 hp
  change 729 = 3^p*c at hc
  rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem low_digit (a b p : Nat) (hp : p < 6) :
    digit3 (a+729*b) p = digit3 a p := by
  unfold digit3
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a,
      ← Nat.pow_succ, low_mod a b (p+1) (by omega)]

theorem low_carry (a b p : Nat) (hp : p ≤ 6) :
    carry4 (a+729*b) p = carry4 a p := by
  unfold carry4
  rw [low_mod a b p hp]

theorem carry_as_digit (a p : Nat) :
    carry4 a p = (4*a/3^p)%4 := by
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have he : 4*a = 4*(a%3^p) + 3^p*(4*(a/3^p)) := by
    calc
      4*a = 4*(a%3^p+3^p*(a/3^p)) := congrArg (4*·) (Nat.mod_add_div a (3^p)).symm
      _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm 4]
  have hlt : 4*(a%3^p)/3^p < 4 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt a hp) (by decide)
  unfold carry4
  rw [he, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem high_carry (a b p : Nat) (ha : 4*a < 729) :
    carry4 (a+729*b) (6+p) = carry4 b p := by
  rw [carry_as_digit, carry_as_digit,
      Nat.mul_add, Nat.mul_left_comm 4 729 b, high_div (4*a) (4*b) p ha]

theorem low_survive (a b p : Nat) (hp : p < 6) :
    surviveI (carry4 (a+729*b) p) (digit3 (a+729*b) p)
       = surviveI (carry4 a p) (digit3 a p) := by
  rw [low_digit a b p hp, low_carry a b p (by omega)]

theorem high_survive (a b p : Nat) (ha : 4*a < 729) :
    surviveI (carry4 (a+729*b) (6+p)) (digit3 (a+729*b) (6+p))
       = surviveI (carry4 b p) (digit3 b p) := by
  rw [high_digit a b p (by omega), high_carry a b p ha]

def block (b : Bool) : Nat := if b then 79 else 61
def energy : List Bool → Nat
  | [] => 0
  | b::bs => block b + 729*energy bs

theorem block_mask (t p : Nat) (ht : t ≤ 1) (hp : p < 6) (b c : Bool) :
    infoPotential (digit3 (4^t*block b) p) =
      infoPotential (digit3 (4^t*block c) p) := by
  have tt : t=0 ∨ t=1 := by omega
  have pp : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
  rcases tt with rfl|rfl <;> rcases pp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b <;> cases c <;> decide

theorem block_bound (t : Nat) (ht : t ≤ 1) (b : Bool) :
    4^t*block b < 729 := by
  have hh : t=0 ∨ t=1 := by omega
  rcases hh with rfl|rfl <;> cases b <;> decide

theorem all_masks (bs cs : List Bool) (hl : bs.length=cs.length)
    (t p : Nat) (ht : t≤1) :
    infoPotential (digit3 (4^t*energy bs) p) =
      infoPotential (digit3 (4^t*energy cs) p) := by
  induction bs generalizing cs p with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp at hl
  | cons b bs ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      have hlen : bs.length=cs.length := by simpa using hl
      simp only [energy, Nat.mul_add, Nat.mul_left_comm (4^t) 729]
      by_cases hp : p<6
      · rw [low_digit _ _ _ hp, low_digit _ _ _ hp]
        exact block_mask t p ht hp b c
      · have he : p=6+(p-6) := by omega
        rw [he, high_digit _ _ _ (block_bound t ht b),
          high_digit _ _ _ (block_bound t ht c)]
        exact ih cs hlen (p-6)

def cell (R p : Nat) : Int := surviveI (carry4 R p) (digit3 R p)
def window (R p : Nat) : Nat → Int
  | 0 => 0
  | n+1 => cell R p + 3*window R (p+1) n

theorem window_append (R p m n : Nat) :
    window R p (m+n) = window R p m + (3:Int)^m*window R (p+m) n := by
  induction m generalizing p with
  | zero => simp [window]
  | succ m ih =>
    rw [Nat.succ_add, window, window, ih, Int.mul_add, Int.pow_succ]
    rw [show p+(m+1)=(p+1)+m by omega]
    rw [← Int.mul_assoc, Int.mul_comm 3 ((3:Int)^m), Int.mul_assoc]
    omega

theorem high_window (a b p n : Nat) (ha : 4*a<729) :
    window (a+729*b) (6+p) n = window b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [window, window, show 6+p+1=6+(p+1) by omega, ih (p+1)]
    unfold cell
    rw [high_survive a b p ha]

theorem low_window (a b p n : Nat) (h : p+n≤6) :
    window (a+729*b) p n = window a p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [window, window, ih (p+1) (by omega)]
    unfold cell
    rw [low_survive a b p (by omega)]

theorem window_block (a b n : Nat) (ha : 4*a<729) :
    window (a+729*b) 0 (6+n) = window a 0 6 + 729*window b 0 n := by
  rw [window_append, low_window a b 0 6 (by decide)]
  change window a 0 6 + 729*window (a+729*b) (6+0) n = _
  rw [high_window a b 0 n ha]

theorem block_window (b : Bool) : window (block b) 0 6 = if b then 72 else 0 := by
  cases b <;> decide

def code : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 729*code bs

theorem all_sources (bs : List Bool) :
    window (energy bs) 0 (6*bs.length) = 72*Int.ofNat (code bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [energy, List.length_cons, Nat.mul_succ, Nat.add_comm (6*bs.length) 6,
        window_block _ _ _ (by cases b <;> decide), block_window b, ih]
    cases b <;> simp [code, Int.natCast_add, Int.natCast_mul, Int.mul_add] <;> omega

theorem code_injective (bs cs : List Bool) (hl : bs.length=cs.length)
    (he : code bs=code cs) : bs=cs := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp at hl
  | cons b bs ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      have hlen : bs.length=cs.length := by simpa using hl
      have bit : b=c := by
        have eq := congrArg (fun k => k%729) he
        simp only [code, Nat.add_mul_mod_self_left] at eq
        cases b <;> cases c <;> simp_all
      subst c
      have htail : code bs=code cs := by
        simp only [code] at he
        omega
      rw [ih cs hlen htail]

theorem source_distinct (bs cs : List Bool) (hl : bs.length=cs.length) (hne : bs≠cs) :
    window (energy bs) 0 (6*bs.length) ≠ window (energy cs) 0 (6*cs.length) := by
  intro he
  apply hne
  apply code_injective bs cs hl
  rw [all_sources, all_sources] at he
  exact Int.ofNat.inj (Int.eq_of_mul_eq_mul_left (by decide : (72:Int) ≠ 0) he)

theorem energy_bound (bs : List Bool) :
    4*energy bs < 3^(6*bs.length) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [energy, List.length_cons, Nat.mul_succ, Nat.pow_add,
      Nat.mul_add, Nat.mul_left_comm 4 729]
    change 4*block b + 729*(4*energy bs) < 3^(6*bs.length)*729
    have hb : 4*block b < 729 := by cases b <;> decide
    have hi : 4*energy bs+1 ≤ 3^(6*bs.length) := by omega
    have hm := Nat.mul_le_mul_left 729 hi
    rw [Nat.mul_add] at hm
    rw [Nat.mul_comm (3^(6*bs.length)) 729]
    omega

theorem all_outer_carry (bs : List Bool) :
    carry4 (energy bs) 0 = 0 ∧ carry4 (energy bs) (6*bs.length) = 0 := by
  constructor
  · simp [carry4, Nat.mod_one]
  · rw [carry_as_digit, Nat.div_eq_of_lt (energy_bound bs)]

#print axioms left_boundary
#print axioms right_boundary
#print axioms survive_incidence
#print axioms mixed_source_difference
#print axioms high_digit
#print axioms low_mod
#print axioms all_masks
#print axioms source_distinct
#print axioms all_outer_carry
end GSTSurviveBlockExtractedCheck
