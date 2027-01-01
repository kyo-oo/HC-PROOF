import waves.GSTNCohomology
import GSTNativeMixedSurviveRectangle

/-! A joint collision for the actual mixed-wave rectangle boundary and
the owner's actual Wave-I × Wave-II N-cohomology paired boundary.
The arithmetic source signatures do not by themselves identify a class
on the original smooth projective variety. -/
namespace GSTNativeJointWaveBoundary
open GSTCanonicalSevenAxisBridge GST2DMixedEmergence
open GSTWaveCohomology GSTNCohomology
open scoped BigOperators

def B : Nat := 3^11
def block (b : Bool) : Nat := if b then 38940 else 34506
def energy : List Bool → Nat
  | [] => 0
  | b::bs => block b + B*energy bs

def H (r p : Nat) : Int := horizontalCoboundary (cellOf r p) * waveIIAmplitude r p
def V (r p : Nat) : Int := verticalCoboundary (cellOf r p) * waveIIAmplitude r p
def S (r p : Nat) : Int := surviveI (carry4 r p) (digit3 r p) * waveIIAmplitude r p
def U (r p : Nat) : Int := surviveI (carry4 r p) (digit3 r p)

def Hblock (r j : Nat) : Int := ∑ p ∈ Finset.range 11, H r (11*j+p)
def Vblock (r j : Nat) : Int := ∑ p ∈ Finset.range 11, V r (11*j+p)
def Sblock (r j : Nat) : Int := ∑ p ∈ Finset.range 11, S r (11*j+p)
def Ublock (r j : Nat) : Int := ∑ p ∈ Finset.range 11, (3:Int)^p * U r (11*j+p)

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
  refine ⟨?_,?_,?_,?_⟩ <;> apply Finset.sum_congr rfl <;> intro p hp
  all_goals have h : p<11 := Finset.mem_range.mp hp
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
  refine ⟨?_,?_,?_,?_⟩ <;> apply Finset.sum_congr rfl <;> intro p hp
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

theorem sum_block (f : Nat → Int) (j : Nat) :
    (∑ p ∈ Finset.range 11, f (11*j+p)) =
    ∑ p ∈ Finset.Icc (11*j) (11*j+10), f p := by
  apply Finset.sum_bij (fun p _ => 11*j+p)
  · intro p hp
    simp only [Finset.mem_range] at hp
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a ha b hb h
    omega
  · intro p hp
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hp
    refine ⟨p-11*j,Finset.mem_range.mpr (by omega),by omega⟩
  · intro p hp
    rfl

theorem true_horizontal (r j : Nat) :
    Hblock r j = horizontalPairing r (11*j) (11*j+10) := by
  unfold Hblock horizontalPairing H
  exact sum_block (fun p => horizontalCoboundary (cellOf r p) * waveIIAmplitude r p) j

theorem true_vertical (r j : Nat) :
    Vblock r j = verticalPairing r (11*j) (11*j+10) := by
  unfold Vblock verticalPairing V
  exact sum_block (fun p => verticalCoboundary (cellOf r p) * waveIIAmplitude r p) j

theorem true_incidence (r j : Nat) :
    Sblock r j = sourceIncidencePairing r (11*j) (11*j+10) := by
  unfold Sblock sourceIncidencePairing S
  exact sum_block (fun p => surviveI (carry4 r p) (digit3 r p) * waveIIAmplitude r p) j

theorem actual_joint_pairing (bs : List Bool) (j : Nat) (hj : j<bs.length) :
    horizontalPairing (energy bs) (11*j) (11*j+10) = 0 ∧
    verticalPairing (energy bs) (11*j) (11*j+10) = -854 ∧
    sourcePairing (energy bs) (11*j) (11*j+10) = (if bs[j] then 112 else 0) ∧
    interference (energy bs) (11*j) (11*j+10) = (if bs[j] then -742 else -854) := by
  obtain ⟨hh,hv,hs,hu⟩:=block_data bs j hj
  rw [true_horizontal] at hh
  rw [true_vertical] at hv
  rw [true_incidence] at hs
  refine ⟨hh,hv,?_,?_⟩
  · rw [sourcePairing_eq_56_mul_incidence,hs]
    split <;> decide
  · rw [interference_factored,hh,hv,hs]
    split <;> decide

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

theorem joint_boundary_collision (bs cs : List Bool) (hl : bs.length=cs.length)
    (j : Nat) (hj : j<bs.length) (hne : bs[j] ≠ cs[j]'(by omega)) :
    horizontalPairing (energy bs) (11*j) (11*j+10)
       = horizontalPairing (energy cs) (11*j) (11*j+10) ∧
    verticalPairing (energy bs) (11*j) (11*j+10)
       = verticalPairing (energy cs) (11*j) (11*j+10) ∧
    sourcePairing (energy bs) (11*j) (11*j+10)
       ≠ sourcePairing (energy cs) (11*j) (11*j+10) := by
  have hj' : j<cs.length := by omega
  obtain ⟨hb,hv,hs,hi⟩ := actual_joint_pairing bs j hj
  obtain ⟨hb',hv',hs',hi'⟩ := actual_joint_pairing cs j hj'
  refine ⟨hb.trans hb'.symm,hv.trans hv'.symm,?_⟩
  rw [hs,hs']
  cases hbb : bs[j] <;> cases hcc : cs[j] <;> simp_all

theorem boundary_carry_at_every_block (bs : List Bool) (j : Nat) :
    carry4 (energy bs) (11*j)=0 := by
  induction bs generalizing j with
  | nil => simp [energy,carry4]
  | cons b bs ih =>
    cases j with
    | zero => simp [carry4,Nat.mod_one]
    | succ j =>
      rw [energy,show 11*(j+1)=11+(11*j) by omega,high_carry _ _ _ (block_small b)]
      exact ih j

def Mblock (r j : Nat) : Int :=
    ∑ p ∈ Finset.range 11, (3:Int)^p* mixedDensity (carry4 r (11*j+p)) (digit3 r (11*j+p))
def Bblock (r j : Nat) : Int :=
    (∑ p ∈ Finset.range 11, (3:Int)^p *
       (infoPotential (digit3 (4*r) (11*j+p)) - infoPotential (digit3 r (11*j+p)))) +
       7*(carryPotential (carry4 r (11*j)) - (3:Int)^11 * carryPotential (carry4 r (11*j+11)))

theorem actual_mixed_local (r j : Nat) :
    Mblock r j - Bblock r j = 56*Ublock r j := by
  let C t p := GSTNativeMixedSurviveRectangle.C r t (11*j+p)
  let D t p := GSTNativeMixedSurviveRectangle.D r t (11*j+p)
  have hcell : ∀ t p, t<1 → p<11 →
      C t p<4 ∧ D t p<3 ∧ outDigit (C t p) (D t p)=D (t+1) p ∧
        nextCarry (C t p) (D t p)=C t (p+1) := by
    intro t p _ _
    have h := GSTNativeMixedSurviveRectangle.cell_exact r t (11*j+p)
    simpa only [C,D, Nat.add_assoc] using h
  have h := GSTU2DAtomicBridge.weighted_mixed_rectangle_source_extraction
    (fun _=>1) C D 1 11 hcell
  simp only [Finset.range_one,Finset.sum_singleton,one_mul,C,D,
    GSTNativeMixedSurviveRectangle.C,GSTNativeMixedSurviveRectangle.D,
    pow_zero,pow_one,Nat.zero_add] at h
  unfold Mblock Bblock Ublock U
  rw [sub_add_eq_sub_sub]
  simpa [Nat.zero_add,Nat.add_zero] using h

theorem actual_mixed_boundary_equal (bs cs : List Bool) (hl : bs.length=cs.length) (j : Nat) :
    Bblock (energy bs) j = Bblock (energy cs) j := by
  unfold Bblock
  have hb := boundary_carry_at_every_block bs j
  have hc := boundary_carry_at_every_block cs j
  have hb' : carry4 (energy bs) (11*j+11)=0 := by
    rw [show 11*j+11=11*(j+1) by omega]
    exact boundary_carry_at_every_block bs (j+1)
  have hc' : carry4 (energy cs) (11*j+11)=0 := by
    rw [show 11*j+11=11*(j+1) by omega]
    exact boundary_carry_at_every_block cs (j+1)
  rw [hb,hc,hb',hc']
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have h := all_masks bs cs hl 1 (11*j+p) (by decide)
  have h' := all_masks bs cs hl 0 (11*j+p) (by decide)
  simp only [pow_one] at h
  simp only [pow_zero,one_mul] at h'
  rw [h,h']

theorem actual_joint_mixed_collision (bs cs : List Bool) (hl : bs.length=cs.length)
    (j : Nat) (hj : j<bs.length) (hne : bs[j] ≠ cs[j]'(by omega)) :
    Bblock (energy bs) j = Bblock (energy cs) j ∧
    Mblock (energy bs) j ≠ Mblock (energy cs) j ∧
    horizontalPairing (energy bs) (11*j) (11*j+10)
       = horizontalPairing (energy cs) (11*j) (11*j+10) ∧
    verticalPairing (energy bs) (11*j) (11*j+10)
       = verticalPairing (energy cs) (11*j) (11*j+10) ∧
    sourcePairing (energy bs) (11*j) (11*j+10)
       ≠ sourcePairing (energy cs) (11*j) (11*j+10) := by
  have hBeq := actual_mixed_boundary_equal bs cs hl j
  have hk := joint_boundary_collision bs cs hl j hj hne
  refine ⟨hBeq,?_,hk⟩
  intro hm
  have h1 := actual_mixed_local (energy bs) j
  have h2 := actual_mixed_local (energy cs) j
  rw [hm,hBeq] at h1
  have hu := Int.eq_of_mul_eq_mul_left (by decide : (56:Int)≠0) (h1.symm.trans h2)
  have hj' : j<cs.length := by omega
  rw [(block_data bs j hj).2.2.2,(block_data cs j hj').2.2.2] at hu
  cases hbb : bs[j] <;> cases hcc : cs[j] <;> simp_all

#print axioms block_data
#print axioms all_masks
#print axioms actual_joint_pairing
#print axioms joint_boundary_collision
#print axioms all_outer_carry
#print axioms actual_joint_mixed_collision
end GSTNativeJointWaveBoundary
