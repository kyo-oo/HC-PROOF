import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Rat

/-! Denominator-free arithmetic for the actual phase quotient rank-jump bank.
See the 0523 checkpoint for reduced scheme and independent normal reads. -/
namespace GSTNativeMixedPhaseRead
variable {R : Type*} [CommRing R]

def cleanK (d : R) : ℕ → R
  | 0 => 0
  | n+1 => 1+(1-d)*cleanK d n

theorem cleanK_closed (d : R) (n : ℕ) :
    d*cleanK d n = 1-(1-d)^n := by
  induction n with
  | zero => simp [cleanK]
  | succ n ih =>
    calc
      d*cleanK d (n+1)=d+(1-d)*(d*cleanK d n) := by
        simp only [cleanK]
        ring
      _ = 1-(1-d)^(n+1) := by rw [ih,pow_succ]; ring

def phaseFactor (d r : ℚ) (active : Bool) : ℚ :=
  if active then -d else r-d

theorem phase_zero_iff (d r : ℚ) (active : Bool) (hd : d ≠ 0) :
    phaseFactor d r active = 0 ↔ active = false ∧ r = d := by
  cases active <;> simp [phaseFactor,hd,sub_eq_zero]

def phaseProduct (d : ℚ) (v : List (ℚ × Bool)) : ℚ :=
  (v.map fun i => phaseFactor d i.1 i.2).prod

theorem phaseProduct_zero_iff (d : ℚ) (hd : d ≠ 0) (v : List (ℚ × Bool)) :
    phaseProduct d v = 0 ↔ ∃ i ∈ v, i.2 = false ∧ i.1 = d := by
  induction v with
  | nil => simp [phaseProduct]
  | cons i v ih =>
    change phaseFactor d i.1 i.2 * phaseProduct d v = 0 ↔ _
    rw [mul_eq_zero, phase_zero_iff _ _ _ hd, ih]
    constructor
    · rintro (h|⟨j,hj,h⟩)
      · exact ⟨i,List.mem_cons_self,h⟩
      · exact ⟨j,List.mem_cons_of_mem _ hj,h⟩
    · rintro ⟨j,hj,h⟩
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,h⟩


theorem phaseFactor_nonpos (d r : ℚ) (active : Bool) (hd : 0 ≤ d) (hr : r ≤ d) :
    phaseFactor d r active ≤ 0 := by
  cases active <;> simp [phaseFactor] <;> linarith

def signedMagnitude (d : ℚ) (v : List (ℚ × Bool)) : ℚ :=
  (v.map fun i => -phaseFactor d i.1 i.2).prod

theorem signedMagnitude_eq (d : ℚ) (v : List (ℚ × Bool)) :
    signedMagnitude d v = (-1 : ℚ)^v.length * phaseProduct d v := by
  induction v with
  | nil => simp [signedMagnitude, phaseProduct]
  | cons i v ih =>
    change -phaseFactor d i.1 i.2 * signedMagnitude d v =
      (-1 : ℚ)^(v.length+1) * (phaseFactor d i.1 i.2 * phaseProduct d v)
    rw [ih, pow_succ]
    ring

theorem signedMagnitude_pos (d : ℚ) (hd : 0 ≤ d) (v : List (ℚ × Bool))
    (h : ∀ i ∈ v, i.1 ≤ d ∧ phaseFactor d i.1 i.2 ≠ 0) :
    0 < signedMagnitude d v := by
  induction v with
  | nil => simp [signedMagnitude]
  | cons i v ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ v, j.1 ≤ d ∧ phaseFactor d j.1 j.2 ≠ 0 :=
      fun j hj => h j (by simp [hj])
    have hneg : phaseFactor d i.1 i.2 < 0 :=
      lt_of_le_of_ne (phaseFactor_nonpos d i.1 i.2 hd hi.1) hi.2
    change 0 < -phaseFactor d i.1 i.2 * signedMagnitude d v
    exact mul_pos (neg_pos.mpr hneg) (ih ht)

end GSTNativeMixedPhaseRead
