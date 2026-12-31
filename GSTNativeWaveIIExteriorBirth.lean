import waves.GSTNCohomology

/-! Exact owner-native Wave-II nonlinear arithmetic birth and arbitrary translation.
No assertion of original-variety geometric source admission. -/
namespace GSTNativeWaveIIExteriorBirth
def W (r t i : Nat) : Int := GSTNCohomology.waveIIAmplitude (4^t*r) (2*i)
def mixed (a b t i : Nat) : Int := W (a+9*b) t i - W a t i - W (9*b) t i
def exterior (t i : Nat) : Int := 4 * mixed 2 1 t i + 3 * mixed 1 2 t i
theorem mixed12 : (mixed 1 2 2 0, mixed 1 2 2 1, mixed 1 2 2 2) = (0,-4,0) := by decide
theorem mixed21 : (mixed 2 1 2 0, mixed 2 1 2 1, mixed 2 1 2 2) = (0,3,1) := by decide
theorem exterior_init : (exterior 0 0, exterior 0 1, exterior 0 2) = (0,0,0) := by decide
theorem exterior_extinction : (exterior 1 0, exterior 1 1, exterior 1 2) = (0,0,0) := by decide
theorem exterior_birth : (exterior 2 0, exterior 2 1, exterior 2 2) = (0,0,4) := by decide
theorem shift_amplitude (R p j : Nat) :
    GSTNCohomology.waveIIAmplitude (3^(2*j)*R) (2*j+p) = GSTNCohomology.waveIIAmplitude R p := by
  simp only [GSTNCohomology.waveIIAmplitude_eq, GSTCanonicalSevenAxisBridge.digit3]
  rw [Nat.pow_add, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
  rw [show 2*j+p+1 = 2*j+(p+1) by omega, Nat.pow_add,
    Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]

theorem tail_W (r i : Nat) (hr : r ≤ 19) (hi : 3 ≤ i) (t : Nat) (ht : t ≤ 2) :
    W r t i = 0 := by
  have h1 : 4^t ≤ 16 := Nat.pow_le_pow_right (n:=4) (by decide) ht
  have h2 : 729 ≤ 3^(2*i) := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 6 ≤ 2*i)
  have h3 : 3^(2*i) ≤ 3^(2*i+1) := Nat.pow_le_pow_right (n:=3) (by decide) (by omega)
  have h4 : 4^t*r ≤ 304 := Nat.mul_le_mul h1 hr
  simp only [W, GSTNCohomology.waveIIAmplitude_eq, GSTCanonicalSevenAxisBridge.digit3]
  rw [Nat.div_eq_of_lt (by omega : 4^t*r < 3^(2*i)),
    Nat.div_eq_of_lt (by omega : 4^t*r < 3^(2*i+1))]
  rfl

theorem exterior_tail (t i : Nat) (ht : t ≤ 2) (hi : 3 ≤ i) :
    exterior t i = 0 := by
  unfold exterior mixed
  rw [tail_W _ _ (by decide) hi _ ht, tail_W _ _ (by decide) hi _ ht,
      tail_W _ _ (by decide) hi _ ht, tail_W _ _ (by decide) hi _ ht,
      tail_W _ _ (by decide) hi _ ht, tail_W _ _ (by decide) hi _ ht]
  decide

theorem exterior_support (t i : Nat) (ht : t ≤ 2) :
    exterior t i = if t = 2 ∧ i = 2 then 4 else 0 := by
  by_cases hi : 3 ≤ i
  · rw [exterior_tail t i ht hi, if_neg (by omega)]
  · have ti : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    have ii : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases ti with rfl|rfl|rfl <;> rcases ii with rfl|rfl|rfl <;> decide

theorem W_shift (r t i j : Nat) :
    W (3^(2*j)*r) t (j+i) = W r t i := by
  unfold W
  rw [show 2*(j+i)=2*j+2*i by omega,
      Nat.mul_left_comm (4^t) (3^(2*j)) r, shift_amplitude]

def exteriorShift (j t i : Nat) : Int :=
    4*(W (3^(2*j)*11) t i - W (3^(2*j)*2) t i - W (3^(2*j)*9) t i) +
    3*(W (3^(2*j)*19) t i - W (3^(2*j)*1) t i - W (3^(2*j)*18) t i)

theorem translated_exterior_support (j t i : Nat) (ht : t ≤ 2) :
    exteriorShift j t (j+i) = if t=2 ∧ i=2 then 4 else 0 := by
  unfold exteriorShift
  simp only [W_shift]
  exact exterior_support t i ht

theorem lower_digit_zero (j p R : Nat) (hp : p < 2*j) :
    ((3^(2*j)*R) / 3^p) % 3 = 0 := by
  have hj : 2*j = p+(2*j-p) := by omega
  have hd : 2*j-p = 1+(2*j-p-1) := by omega
  rw [hj, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
      hd, Nat.pow_add, Nat.mul_assoc]
  simp

theorem lower_W_zero (j i r t : Nat) (hi : i < j) :
    W (3^(2*j)*r) t i = 0 := by
  simp only [W, GSTNCohomology.waveIIAmplitude_eq, GSTCanonicalSevenAxisBridge.digit3]
  rw [Nat.mul_left_comm (4^t) (3^(2*j)) r,
    lower_digit_zero j _ _ (by omega),
    lower_digit_zero j _ _ (by omega)]
  rfl

theorem translated_exterior_all (j t i : Nat) (ht : t ≤ 2) :
    exteriorShift j t i = if t=2 ∧ i=j+2 then 4 else 0 := by
  by_cases hi : i < j
  · unfold exteriorShift
    simp only [lower_W_zero j i _ t hi]
    rw [if_neg (by omega)]
    decide
  · have h : i=j+(i-j) := by omega
    calc
      exteriorShift j t i = exteriorShift j t (j+(i-j)) := congrArg (exteriorShift j t) h
      _ = if t=2 ∧ i-j=2 then 4 else 0 := translated_exterior_support j t (i-j) ht
      _ = if t=2 ∧ i=j+2 then 4 else 0 := by
        have he : t=2 ∧ i-j=2 ↔ t=2 ∧ i=j+2 := by omega
        simp [he]

#print axioms mixed12
#print axioms mixed21
#print axioms exterior_init
#print axioms exterior_extinction
#print axioms exterior_birth
#print axioms exterior_support
#print axioms translated_exterior_all
end GSTNativeWaveIIExteriorBirth
