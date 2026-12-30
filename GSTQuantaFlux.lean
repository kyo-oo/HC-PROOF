import GSTSWave
import Mathlib.Data.Nat.Pairing

/-! Quanta-Flux. One coherent Equation III exponent tower, fixed before
the scheme, the memory, the bank and the requested program. -/
namespace GSTSConstructionField.QuantaFlux
open Wave

def nextDigit (k n : ℕ) (p : Pulse) : ℕ :=
  if row k n = p then k else
  if row (k+3^n) n = p then k+3^n else k+3^n+3^n

def exponent (s : ℕ → Pulse) : ℕ → ℕ
  | 0 => 0
  | n+1 => nextDigit (exponent s n) n (s n)

theorem digit (k n : ℕ) (p : Pulse) :
    row (nextDigit k n p) n = p := by
  have h := choice_at k n p
  unfold nextDigit
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂
  · exact (h.resolve_left h₁).resolve_left h₂

theorem tower (s : ℕ → Pulse) (n : ℕ) :
    exponent s n < 3^n ∧ ∀ i < n, row (exponent s n) i = s i := by
  induction n with
  | zero => exact ⟨by simp [exponent],by intros; omega⟩
  | succ n ih =>
    obtain ⟨h,old⟩ := ih
    rw [exponent]
    constructor
    · rw [Nat.pow_succ]
      unfold nextDigit
      split_ifs <;> omega
    · intro i hi
      by_cases e : i = n
      · subst i
        exact digit _ _ _
      have lt : i < n := by omega
      unfold nextDigit
      split_ifs <;> simp only [stable _ n i lt,old i lt]

theorem coherent (s : ℕ → Pulse) (n m : ℕ) (le : n ≤ m) :
    exponent s m % 3^n = exponent s n := by
  induction m, le using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (tower s n).1
  | succ m le ih =>
    have dvd : 3^n ∣ (3:ℕ)^m := pow_dvd_pow 3 le
    obtain ⟨t,ht⟩ := dvd
    rw [exponent]
    unfold nextDigit
    split_ifs <;> simp only [ht,Nat.add_mul_mod_self_left,ih]

/-- The square numbered t contains the first 2t+1 pulses of the row
selected by the first coordinate of t. Each row occurs arbitrarily late. -/
def flux (i : ℕ) : Pulse :=
  let t := Nat.sqrt i
  row (Nat.unpair t).1 (i - t*t)

def S : ℕ → ℕ := exponent flux

theorem all_prefixes (n m : ℕ) (le : n ≤ m) :
    S n < 3^n ∧ S m % 3^n = S n ∧ ∀ i < n, row (S m) i = flux i :=
  ⟨(tower flux n).1,coherent flux n m le,
    fun i hi => (tower flux m).2 i (lt_of_lt_of_le hi le)⟩

/-- The quantifiers on the row and the waiting time are outside every
choice of a chart or carrier. No exponent is restarted at the block. -/
theorem recurrent (s : ℕ → Pulse) (n after : ℕ) :
    ∃ a ≥ after, ∀ m ≥ a+n, ∀ i < n, row (S m) (a+i) = s i := by
  obtain ⟨k,_,hs⟩ := construct n s
  let t := Nat.pair k (n + after)
  have big : n + after ≤ t := Nat.right_le_pair _ _
  have label : (Nat.unpair t).1 = k := by simp [t]
  have square : t ≤ t*t := by
    by_cases z : t = 0
    · simp [z]
    · exact Nat.le_mul_of_pos_left t (by omega)
  refine ⟨t*t,by omega,?_⟩
  intro m hm i hi
  rw [S,(tower flux m).2 (t*t+i) (by omega)]
  simp only [flux,Nat.sqrt_add_eq t (show i ≤ t+t by omega),label,Nat.add_sub_cancel_left]
  exact hs i hi

variable {I J : Type*}

/-- The same S carries all finite signed D-fold programs, including
arbitrarily deep words and arbitrarily large finite combinations.
The slot addresses come from the program. S supplies all their signs. -/
theorem total_program (w : Term I J) (after : ℕ) :
    ∃ a ≥ after, ∀ m ≥ a + (code w false true).length,
      ∀ (A : Type*) [AddCommGroup A] (z : I → A) (D : J → A →+ A) (x y : A),
      drive z D ((code w false true).map Prod.fst) (fun i => row (S m) (a+i)) (x,y) =
        (x,y + value z D w) := by
  let v := code w false true
  let s := fun i => if h : i < v.length then v[i].2 else Pulse.idle
  obtain ⟨a,ha,h⟩ := recurrent s v.length after
  refine ⟨a,ha,?_⟩
  intro m hm A inst z D x y
  have e : ∀ i, ∀ hi : i < v.length, row (S m) (a+i) = v[i].2 :=
    fun i hi => (h m hm i hi).trans (dif_pos hi)
  rw [replay z D v _ e]
  unfold v
  rw [translate]
  rfl

#print axioms all_prefixes
#print axioms recurrent
#print axioms total_program
end GSTSConstructionField.QuantaFlux
