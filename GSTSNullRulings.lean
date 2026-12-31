module
public import GSTSNullCollision
public import Mathlib.Algebra.Field.Rat

/-!
The two extremes of one signed packet are separated by rows 3 and 6.
Order of the six addresses is A, B, A1, A2, B1, B2.
The geometric identification of these addresses on Q^(2m) is external
to this calculation. In particular this file does not postulate an
inverse of the cycle map.
-/
public section
namespace GSTSConstructionField.NullRulings
open NullCollision

def selectPair (w : ℤ) : ℤ × ℤ :=
  let K := (36+2*w).toNat
  (signal (row K 5), signal (row K 2))

theorem selector (w : ℤ) (h : -2 ≤ w ∧ w ≤ 2) :
    selectPair w = (if w = 2 then 1 else 0, if w = -2 then 1 else 0) := by
  have e : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases e with e|e|e|e|e <;> subst w <;> decide +kernel

theorem polarity (w : ℤ) (h : -2 ≤ w ∧ w ≤ 2) :
    selectPair (-w) = Prod.swap (selectPair w) := by
  rw [selector _ (by omega), selector w h]
  simp only [Prod.swap]
  split_ifs <;> first | rfl | omega

/-- The primitive signed difference from one row instead of two. -/
def signed (w : ℤ) := signal (row ((10+3*w).toNat) 2)

theorem signed_exact (w : ℤ) (h : -2 ≤ w ∧ w ≤ 2) :
    signed w = (selectPair w).1 - (selectPair w).2 := by
  have e : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases e with e|e|e|e|e <;> subst w <;> decide +kernel

/-- The only exclusions are triple occurrences at a signed cut.
Counterterms of opposite sign alone do not create a response. -/
theorem signed_cut (a b c d : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (cap : a+b+c+d ≤ 2) :
    signed (a+b-c-d) = a*b - c*d := by
  rw [signed_exact _ (by omega),selector _ (by omega)]
  have ea : a = 0 ∨ a = 1 := by omega
  have ec : c = 0 ∨ c = 1 := by omega
  rcases ea with ea|ea <;> rcases ec with ec|ec <;>
    subst a <;> subst c <;>
    split_ifs <;> omega

abbrev Packet := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
def c1 : Packet := ((1,0),(0,0),(1,0))
def c2 : Packet := ((1,0),(0,0),(0,1))
def d1 : Packet := ((0,1),(1,0),(0,0))
def d2 : Packet := ((0,1),(0,1),(0,0))
def raw : Packet := c1 - d1 - d2 + c2

def observe (w : Packet) : ℤ × ℤ :=
  (w.1.1 + w.2.1.1 + w.2.1.2, w.1.2 + w.2.2.1 + w.2.2.2)
def sw (w : Packet) : Packet := (w.1.swap,w.2.2,w.2.1)
def gate (f : ℤ × ℤ → ℤ) (w : Packet) : Packet :=
  let g := fun a => f (selectPair a)
  ((g w.1.1,g w.1.2),(g w.2.1.1,g w.2.1.2),(g w.2.2.1,g w.2.2.2))
def first : Packet := gate Prod.fst raw
def second : Packet := gate Prod.snd raw

theorem old_reads :
    observe c1 = (1,1) ∧ observe c2 = (1,1) ∧
    observe d1 = (1,1) ∧ observe d2 = (1,1) ∧
    observe raw = (0,0) ∧ sw raw = -raw := by decide +kernel

theorem born :
    first = ((1,0),(0,0),(0,0)) ∧ second = ((0,1),(0,0),(0,0)) ∧
    sw first = second ∧ sw second = first ∧
    observe first = (1,0) ∧ observe second = (0,1) := by decide +kernel

/-- Stronger than the failure of a linear rule on the old readings. -/
theorem no_read_function :
    ¬ ∃ f : (ℤ × ℤ) → (ℤ × ℤ), ∀ w, f (observe w) = observe (gate Prod.fst w) := by
  rintro ⟨f,h⟩
  have h0 := h ((0,0),(0,0),(0,0))
  have hw := h raw
  rw [old_reads.2.2.2.2.1] at hw
  have he : observe ((0,0),(0,0),(0,0)) = (0,0) := by decide +kernel
  rw [he] at h0
  have ne : observe (gate Prod.fst ((0,0),(0,0),(0,0))) ≠ observe (gate Prod.fst raw) :=
    by decide +kernel
  exact ne (h0.symm.trans hw)

def Qread (w : Packet) : ℚ × ℚ := ((observe w).1, (observe w).2)
theorem two_steps (a b : ℚ) :
    (a * (Qread first).1 + b * (Qread (sw first)).1,
     a * (Qread first).2 + b * (Qread (sw first)).2) = (a,b) := by
  obtain ⟨_,_,e,_,ha,hb⟩ := born
  simp [Qread,e,ha,hb]

end GSTSConstructionField.NullRulings
#print axioms GSTSConstructionField.NullRulings.selector
#print axioms GSTSConstructionField.NullRulings.polarity
#print axioms GSTSConstructionField.NullRulings.old_reads
#print axioms GSTSConstructionField.NullRulings.born
#print axioms GSTSConstructionField.NullRulings.no_read_function
#print axioms GSTSConstructionField.NullRulings.two_steps
#print axioms GSTSConstructionField.NullRulings.signed_exact
#print axioms GSTSConstructionField.NullRulings.signed_cut
