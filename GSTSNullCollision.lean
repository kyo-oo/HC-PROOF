module
public import GSTSConstructionField

/-!
Apply Equation III before the permanent address read. The address count
changes the exponent. No output pulse or class occurs in the gate.
In a balanced native packet a private residual address occurs with
multiplicity +1 or -1, while a shared address can occur more often.
-/
@[expose] public section
namespace GSTSConstructionField.NullCollision
open Pulse

def signal : Pulse → ℤ
  | minus => -1
  | idle => 0
  | plus => 1

/-- Row two exposes one double occurrence. -/
def doubleHit (w : ℤ) := signal (row ((8 + 4*w).toNat) 1)

theorem double_table :
    doubleHit (-1) = 0 ∧ doubleHit 0 = 0 ∧ doubleHit 1 = 0 ∧ doubleHit 2 = 1 := by
  decide +kernel

theorem double_exact (w : ℤ) (low : -1 ≤ w) (high : w ≤ 2) :
    doubleHit w = if w = 2 then 1 else 0 := by
  have hx : w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hx with h|h|h|h <;> subst w <;> decide +kernel

/-- Four separate physical trits, one positive intersection and
no multiplicities between different masks except the desired one. -/
theorem collision (a b c d : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (sep : c+d ≤ 1) (apart : 0 < c+d → a+b=0) :
    doubleHit (a+b-c-d) = a*b := by
  rw [double_exact _ (by omega) (by omega)]
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with ea|ea <;> rcases eb with eb|eb <;>
    subst a <;> subst b <;> split <;> omega

theorem stable_plus (K : ℕ) (small : K ≤ 2) (i : ℕ) (hi : 3 ≤ i) :
    row K i = plus := by
  let E := 4^K
  let D := 3^(i+1)
  have he : E ≤ 16 := by
    have h : K = 0 ∨ K = 1 ∨ K = 2 := by omega
    rcases h with h|h|h <;> subst K <;> unfold E <;> decide
  have hd : 81 ≤ D := by
    have h : ∀ n : ℕ, 81 ≤ 3^(n+4) := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show n+1+4=n+4+1 by omega, Nat.pow_succ]
        omega
    have e := h (i-3)
    rw [show i-3+4=i+1 by omega] at e
    exact e
  have ht : cell E D < 16 := by
    unfold cell
    rw [Nat.mod_eq_of_lt (show E < D by omega)]
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega
  change emit (cell E D) (E / D % 3) = plus
  rw [Nat.div_eq_of_lt (show E < D by omega)]
  have h : ∀ t : Fin 16, emit t.val 0 = plus := by decide +kernel
  exact h ⟨cell E D,ht⟩

/-- The same reference row is used for every output. -/
def expose (w : ℤ) (j : ℕ) : ℤ :=
  signal (row (w+1).toNat (j+4)) - signal (row (w+1).toNat 3)

theorem private_zero (w : ℤ) (hw : -1 ≤ w ∧ w ≤ 1) (j : ℕ) :
    expose w j = 0 := by
  unfold expose
  rw [stable_plus _ (by omega) _ (by omega), stable_plus _ (by omega) _ (by omega)]
  exact sub_self _

/-- One count, independently prescribed output trits on all m channels.
The lower bound keeps the private addresses separate even for the zero word. -/
theorem shared_code (m : ℕ) (s : ℕ → Pulse) :
    ∃ w : ℕ, 2 ≤ w ∧ w+1 < 3^(m+4) ∧
      ∀ j < m, expose w j = signal (s j) := by
  let target : ℕ → Pulse := fun i => if i < 4 then idle else s (i-4)
  obtain ⟨K,hK,h⟩ := construct (m+4) target
  have h3 : row K 3 = idle := h 3 (by omega)
  have hb : 2 < K := by
    by_contra hle
    have := stable_plus K (by omega) 3 (by decide)
    rw [h3] at this
    contradiction
  refine ⟨K-1,by omega,by omega,?_⟩
  intro j hj
  have he : row K (j+4) = s j := by
    rw [h _ (by omega)]
    simp [target]
  unfold expose
  rw [show ((↑(K-1 : ℕ) : ℤ)+1).toNat = K by omega, h3, he]
  exact sub_zero _

end GSTSConstructionField.NullCollision
#print axioms GSTSConstructionField.NullCollision.double_table
#print axioms GSTSConstructionField.NullCollision.collision
#print axioms GSTSConstructionField.NullCollision.stable_plus
#print axioms GSTSConstructionField.NullCollision.private_zero
#print axioms GSTSConstructionField.NullCollision.shared_code
