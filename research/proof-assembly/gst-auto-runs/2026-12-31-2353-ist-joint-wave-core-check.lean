import Lean
namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p
end GSTCanonicalSevenAxisBridge
namespace GST2DMixedEmergence
def microOutput (a d : Nat) : Nat := (a + 2*d) % 3
def highBit (C : Nat) : Nat := C / 2
def lowBit (C : Nat) : Nat := C % 2
def midDigit (C d : Nat) : Nat := microOutput (highBit C) d
def finalMicroDigit (C d : Nat) : Nat := microOutput (lowBit C) (midDigit C d)
def outDigit (C d : Nat) : Nat := (C+4*d)%3
def nextCarry (C d : Nat) : Nat := (C+4*d)/3
def twoI (d : Nat) : Int := if d=2 then 1 else 0
def surviveI (C d : Nat) : Int := twoI d * twoI (midDigit C d) + twoI (midDigit C d) * twoI (finalMicroDigit C d)
def infoPotential (d : Nat) : Int := 112*twoI d - 56*Int.ofNat d
def carryPotential (C : Nat) : Int := if C=0 then -5 else if C=1 then -7 else if C=2 then 1 else 3
end GST2DMixedEmergence
namespace GSTWaveCohomology
open GSTCanonicalSevenAxisBridge GST2DMixedEmergence
structure WaveCell where
  carry : Nat
  digit : Nat
  hcarry : carry<4
  hdigit : digit<3
def cellOf (E p:Nat) : WaveCell where
  carry:=carry4 E p
  digit:=digit3 E p
  hcarry:=by
    have hp : 0<3^p := Nat.pow_pos (by decide)
    have hr := Nat.mod_lt E hp
    simp only [carry4]
    exact (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  hdigit:=by simp only [digit3]; exact Nat.mod_lt _ (by decide)
def horizontalCoboundary (c:WaveCell):Int := infoPotential (outDigit c.carry c.digit)-infoPotential c.digit
def verticalCoboundary (c:WaveCell):Int := 7*carryPotential c.carry-21*carryPotential (nextCarry c.carry c.digit)
end GSTWaveCohomology
namespace GSTNCohomology
open GSTWaveCohomology GST2DMixedEmergence GSTCanonicalSevenAxisBridge
def waveIIAmplitude (R p:Nat):Int := Int.ofNat ((R/3^p)%3)-Int.ofNat ((R/3^(p+1))%3)
theorem waveIIAmplitude_eq (R p:Nat):waveIIAmplitude R p=Int.ofNat (digit3 R p)-Int.ofNat (digit3 R (p+1)):=rfl
end GSTNCohomology
namespace GSTNativeSurviveBoundaryCollision
open GSTCanonicalSevenAxisBridge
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

end GSTNativeSurviveBoundaryCollision
namespace GSTNativeJointWaveBoundary
open GSTCanonicalSevenAxisBridge GST2DMixedEmergence
open GSTWaveCohomology GSTNCohomology


def B : Nat := 3^11
def block (b : Bool) : Nat := if b then 38940 else 34506
def energy : List Bool → Nat
  | [] => 0
  | b::bs => block b + B*energy bs

def H (r p : Nat) : Int := horizontalCoboundary (cellOf r p) * waveIIAmplitude r p
def V (r p : Nat) : Int := verticalCoboundary (cellOf r p) * waveIIAmplitude r p
def S (r p : Nat) : Int := surviveI (carry4 r p) (digit3 r p) * waveIIAmplitude r p
def U (r p : Nat) : Int := surviveI (carry4 r p) (digit3 r p)

def Hblock (r j : Nat) : Int := ((List.range 11).map (fun p => H r (11*j+p))).sum
def Vblock (r j : Nat) : Int := ((List.range 11).map (fun p => V r (11*j+p))).sum
def Sblock (r j : Nat) : Int := ((List.range 11).map (fun p => S r (11*j+p))).sum
def Ublock (r j : Nat) : Int := ((List.range 11).map (fun p => (3:Int)^p * U r (11*j+p))).sum

theorem block_small (b : Bool) : 4*block b < B := by cases b <;> decide
theorem block_low (b : Bool) : digit3 (block b) 0 = 0 := by cases b <;> decide
theorem base_H (b : Bool) : Hblock (block b) 0 = 0 := by cases b <;> decide
theorem base_V (b : Bool) : Vblock (block b) 0 = -854 := by cases b <;> decide
theorem base_S (b : Bool) : Sblock (block b) 0 = if b then 2 else 0 := by cases b <;> decide
theorem base_U (b : Bool) : Ublock (block b) 0 = if b then 17496 else 0 := by cases b <;> decide
theorem base_mask (t p : Nat) (ht : t≤1) (hp : p<11) (b c : Bool) :
    infoPotential (digit3 (4^t*block b) p) = infoPotential (digit3 (4^t*block c) p) := by
  have tt : t=0 ∨ t=1 := by omega
  have pp : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 := by omega
  rcases tt with rfl|rfl <;> rcases pp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b <;> cases c <;> decide

theorem high_div (a b p : Nat) (ha : a < B) :
    (a+B*b) / 3^(11+p) = b / 3^p := by
  rw [Nat.pow_add]
  change (a+B*b)/(B*3^p) = b/3^p
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem high_digit (a b p : Nat) (ha : a < B) :
    digit3 (a+B*b) (11+p) = digit3 b p := by
  unfold digit3
  rw [high_div a b p ha]

theorem low_mod (a b p : Nat) (hp : p ≤ 11) :
    (a+B*b)%3^p = a%3^p := by
  obtain ⟨c,hc⟩ := Nat.pow_dvd_pow 3 hp
  change B = 3^p*c at hc
  rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem low_digit (a b p : Nat) (hp : p < 11) :
    digit3 (a+B*b) p = digit3 a p := by
  unfold digit3
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a,
      ← Nat.pow_succ, low_mod a b (p+1) (by omega)]

theorem low_carry (a b p : Nat) (hp : p ≤ 11) :
    carry4 (a+B*b) p = carry4 a p := by
  unfold carry4
  rw [low_mod a b p hp]

theorem high_carry (a b p : Nat) (ha : 4*a < B) :
    carry4 (a+B*b) (11+p) = carry4 b p := by
  rw [GSTNativeSurviveBoundaryCollision.carry_as_digit,
      GSTNativeSurviveBoundaryCollision.carry_as_digit,
      Nat.mul_add, Nat.mul_left_comm 4 B b, high_div (4*a) (4*b) p ha]

theorem low_wave (a b p : Nat) (ha : a<B) (hb : digit3 b 0=0) (hp : p<11) :
    waveIIAmplitude (a+B*b) p = waveIIAmplitude a p := by
  simp only [waveIIAmplitude_eq,low_digit a b p hp]
  by_cases hh : p+1<11
  · rw [low_digit a b (p+1) hh]
  · have he : p+1=11 := by omega
    rw [he, show 11=11+0 by decide, high_digit a b 0 ha,hb]
    have hz : digit3 a 11=0 := by
      unfold digit3
      change a/B%3=0
      rw [Nat.div_eq_of_lt ha]
    rw [show 11+0=11 by decide,hz]

theorem high_wave (a b p : Nat) (ha : a<B) :
    waveIIAmplitude (a+B*b) (11+p) = waveIIAmplitude b p := by
  simp only [waveIIAmplitude_eq,high_digit a b p ha]
  rw [show 11+p+1=11+(p+1) by omega,high_digit a b (p+1) ha]

theorem low_cell (a b p : Nat) (hp : p<11) :
    cellOf (a+B*b) p = cellOf a p := by
  unfold cellOf
  congr 1
  · exact low_carry a b p (by omega)
  · exact low_digit a b p hp

theorem high_cell (a b p : Nat) (ha : 4*a<B) :
    cellOf (a+B*b) (11+p) = cellOf b p := by
  unfold cellOf
  congr 1
  · exact high_carry a b p ha
  · exact high_digit a b p (by omega)

theorem energy_low (bs : List Bool) : digit3 (energy bs) 0 = 0 := by
  cases bs with
  | nil => decide
  | cons b bs =>
    rw [energy,low_digit _ _ _ (by decide),block_low]

theorem head_data (b : Bool) (bs : List Bool) :
    Hblock (energy (b::bs)) 0 = Hblock (block b) 0 ∧
    Vblock (energy (b::bs)) 0 = Vblock (block b) 0 ∧
    Sblock (energy (b::bs)) 0 = Sblock (block b) 0 ∧
    Ublock (energy (b::bs)) 0 = Ublock (block b) 0 := by
  have hb := block_small b
  have ha : block b<B := by omega
  have hlow := energy_low bs
  unfold Hblock Vblock Sblock Ublock
  simp only [energy, Nat.mul_zero, Nat.zero_add]
  refine ⟨?_,?_,?_,?_⟩ <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro p hp
  all_goals have h : p<11 := List.mem_range.mp hp
  · simp only [H,low_cell _ _ _ h,low_wave _ _ _ ha hlow h]
  · simp only [V,low_cell _ _ _ h,low_wave _ _ _ ha hlow h]
  · simp only [S,low_carry _ _ _ (Nat.le_of_lt h),low_digit _ _ _ h,low_wave _ _ _ ha hlow h]
  · simp only [U,low_carry _ _ _ (Nat.le_of_lt h),low_digit _ _ _ h]

theorem tail_data (b : Bool) (bs : List Bool) (j : Nat) :
    Hblock (energy (b::bs)) (j+1) = Hblock (energy bs) j ∧
    Vblock (energy (b::bs)) (j+1) = Vblock (energy bs) j ∧
    Sblock (energy (b::bs)) (j+1) = Sblock (energy bs) j ∧
    Ublock (energy (b::bs)) (j+1) = Ublock (energy bs) j := by
  have hb := block_small b
  have ha : block b<B := by omega
  unfold Hblock Vblock Sblock Ublock
  simp only [energy]
  refine ⟨?_,?_,?_,?_⟩ <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro p hp
  all_goals rw [show 11*(j+1)+p=11+(11*j+p) by omega]
  · simp only [H,high_cell _ _ _ hb,high_wave _ _ _ ha]
  · simp only [V,high_cell _ _ _ hb,high_wave _ _ _ ha]
  · simp only [S,high_carry _ _ _ hb,high_digit _ _ _ ha,high_wave _ _ _ ha]
  · simp only [U,high_carry _ _ _ hb,high_digit _ _ _ ha]

theorem block_data (bs : List Bool) (j : Nat) (hj : j<bs.length) :
    Hblock (energy bs) j = 0 ∧ Vblock (energy bs) j = -854 ∧
    Sblock (energy bs) j = (if bs[j] then 2 else 0) ∧
    Ublock (energy bs) j = (if bs[j] then 17496 else 0) := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero => simpa [base_H,base_V,base_S,base_U] using head_data b bs
    | succ j =>
      have hj' : j<bs.length := by simpa using hj
      have h := tail_data b bs j
      obtain ⟨hh,hv,hs,hu⟩:=ih j hj'
      simpa only [h.1,h.2.1,h.2.2.1,h.2.2.2,List.getElem_cons_succ] using
        (show Hblock (energy (b::bs)) (j+1)=0 ∧
          Vblock (energy (b::bs)) (j+1)= -854 ∧
          Sblock (energy (b::bs)) (j+1)=(if bs[j] then 2 else 0) ∧
          Ublock (energy (b::bs)) (j+1)=(if bs[j] then 17496 else 0) from
          ⟨h.1.trans hh,h.2.1.trans hv,h.2.2.1.trans hs,h.2.2.2.trans hu⟩)

theorem scaled_block_small (t : Nat) (ht : t≤1) (b : Bool) :
    4^t*block b < B := by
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
      simp only [energy, Nat.mul_add, Nat.mul_left_comm (4^t) B]
      by_cases hp : p<11
      · rw [low_digit _ _ _ hp,low_digit _ _ _ hp]
        exact base_mask t p ht hp b c
      · have he : p=11+(p-11) := by omega
        rw [he,high_digit _ _ _ (scaled_block_small t ht b),
            high_digit _ _ _ (scaled_block_small t ht c)]
        exact ih cs hlen (p-11)

theorem energy_bound (bs : List Bool) :
    4*energy bs < 3^(11*bs.length) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [energy,List.length_cons,Nat.mul_succ,Nat.pow_add,
        Nat.mul_add,Nat.mul_left_comm 4 B]
    change 4*block b+B*(4*energy bs) < 3^(11*bs.length)*B
    have hb := block_small b
    have hi : 4*energy bs+1 ≤ 3^(11*bs.length) := by omega
    have hm := Nat.mul_le_mul_left B hi
    rw [Nat.mul_add] at hm
    rw [Nat.mul_comm (3^(11*bs.length)) B]
    omega

theorem all_outer_carry (bs : List Bool) :
    carry4 (energy bs) 0=0 ∧ carry4 (energy bs) (11*bs.length)=0 := by
  constructor
  · simp [carry4,Nat.mod_one]
  · rw [GSTNativeSurviveBoundaryCollision.carry_as_digit,Nat.div_eq_of_lt (energy_bound bs)]

#print axioms block_data
#print axioms all_masks
#print axioms all_outer_carry
end GSTNativeJointWaveBoundary
