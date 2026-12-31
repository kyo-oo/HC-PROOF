module
public import Mathlib.Tactic.Ring

/-! Two simultaneous Equation III jumps of a single power of four.
The selector sees only flux. No requested sign enters the read. -/
@[expose] public section
namespace GSTSConstructionField
set_option maxHeartbeats 3000000
inductive Pulse where
  | minus | idle | plus
deriving DecidableEq, Repr

def charge (c : ℕ) : ℤ := if c = 0 then 5 else if c = 3 then 21 else 15
def jump (c d : ℕ) : ℤ :=
  3 * charge ((c+4*d)/3) - charge c - 24 * (d : ℤ)
def u (t d : ℕ) : ℤ :=
  jump (t/4%4) ((t/16+4*d)%3) - 4 * jump (t/16) d
def v (t d : ℕ) : ℤ :=
  jump (t%4) ((t/4+16*d)%3) - 16 * jump (t/16) d

def read (x y : ℤ) : Pulse :=
  if y ≤ -200 ∨ (-120 ≤ y ∧ y < -40) then .idle
  else if y < -120 ∨ (-8 ≤ y ∧ y ≤ 24 ∧ (x = 16 ∨ x = 6 ∨ x = 24 ∨ x = -6))
      ∨ (88 ≤ y ∧ x = 18) then .plus
  else .minus

def emit (t d : ℕ) := read (u t d) (v t d)

theorem collision :
    u 44 1 = u 44 2 ∧ u 48 1 = u 48 2 ∧
    v 44 1 ≠ v 44 2 ∧ v 48 1 ≠ v 48 2 := by decide

def pattern (z : ℕ) : Pulse × Pulse × Pulse :=
  if z ≤ 6 ∨ z = 11 then (.plus, .idle, .minus)
  else if z ≤ 10 then (.minus, .idle, .plus)
  else if z ≤ 14 then (.idle, .plus, .minus)
  else (.idle, .minus, .plus)

theorem table : ∀ t : Fin 64,
    (emit t.val 0, emit t.val 1, emit t.val 2) = pattern (t.val / 4) := by
  decide +kernel

theorem local_all (t : ℕ) (ht : t < 64) (s : Pulse) :
    emit t 0 = s ∨ emit t 1 = s ∨ emit t 2 = s := by
  have e : (emit t 0, emit t 1, emit t 2) = pattern (t / 4) := table ⟨t,ht⟩
  unfold pattern at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;>
    rcases e with ⟨e0,e1,e2⟩ <;> cases s <;> simp [e0,e1,e2]

def cell (E D : ℕ) : ℕ := 64 * (E % D) / D
def field (E D : ℕ) : Pulse := emit (cell E D) (E / D % 3)
def row (K i : ℕ) := field (4^K) (3^(i+1))

theorem cell_lt (E D : ℕ) (h : 0 < D) : cell E D < 64 := by
  apply (Nat.div_lt_iff_lt_mul h).mpr
  have := Nat.mod_lt E h
  omega

theorem shift (E D m : ℕ) (h : 0 < D) :
    field (E+D*m) D = emit (cell E D) ((E/D+m)%3) := by
  unfold field cell
  rw [Nat.add_mul_div_left _ _ h, Nat.add_mul_mod_self_left]

theorem prefix_eq (E D m : ℕ) (h : 0 < D) :
    field (E+D*3*m) D = field E D := by
  rw [Nat.mul_assoc, shift _ _ _ h, Nat.add_mul_mod_self_left]
  rfl

theorem increment (n : ℕ) :
    ∃ l : ℕ, 4^(3^n) = 1 + 3^(n+1) * (1+3*l) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := ih
    let w := 1+3*l
    refine ⟨l + 3^n*w^2 + (3^n)^2*w^3, ?_⟩
    rw [Nat.pow_succ 3 n, Nat.pow_mul, hl]
    unfold w
    ring

theorem unit (K : ℕ) : ∃ a : ℕ, 4^K = 1+3*a := by
  induction K with
  | zero => exact ⟨0,rfl⟩
  | succ K ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨1+4*a, by rw [Nat.pow_succ,h]; ring⟩

theorem extend (K n : ℕ) :
    ∃ l : ℕ, 4^(K+3^n) = 4^K + 3^(n+1)*(1+3*l) := by
  obtain ⟨l,hl⟩ := increment n
  obtain ⟨a,ha⟩ := unit K
  refine ⟨a+l+3*a*l, ?_⟩
  rw [Nat.pow_add, hl, ha]
  ring

theorem stable (K n i : ℕ) (hi : i < n) :
    row (K+3^n) i = row K i := by
  obtain ⟨l,h⟩ := extend K n
  unfold row
  rw [h]
  have e : 3^(n+1)*(1+3*l) = 3^(i+1)*3*(3^(n-i-1)*(1+3*l)) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add,
      show i+1+1+(n-i-1) = n+1 by omega]
  rw [e, prefix_eq _ _ _ (Nat.pow_pos (by decide))]

theorem rotated (t z l r : ℕ) (s : Pulse) (ht : t < 64) :
    emit t (z%3) = s ∨ emit t ((z+(1+3*l))%3) = s ∨
    emit t ((z+(2+3*(l+r)))%3) = s := by
  have h := local_all t ht s
  have a : z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 := by omega
  rcases a with a|a|a
  · rw [a, show (z+(1+3*l))%3=1 by omega, show (z+(2+3*(l+r)))%3=2 by omega]
    exact h
  · rw [a, show (z+(1+3*l))%3=2 by omega, show (z+(2+3*(l+r)))%3=0 by omega]
    exact h.elim (fun e => Or.inr (Or.inr e)) (fun e => e.imp_right Or.inl)
  · rw [a, show (z+(1+3*l))%3=0 by omega, show (z+(2+3*(l+r)))%3=1 by omega]
    exact h.elim (fun e => Or.inr (Or.inl e)) (fun e => e.elim
      (fun f => Or.inr (Or.inr f)) Or.inl)

theorem choice_at (K n : ℕ) (s : Pulse) :
    row K n = s ∨ row (K+3^n) n = s ∨ row (K+3^n+3^n) n = s := by
  obtain ⟨l,hl⟩ := extend K n
  obtain ⟨r,hr⟩ := extend (K+3^n) n
  have hp : 0 < 3^(n+1) := Nat.pow_pos (by decide)
  have h2 : 4^(K+3^n+3^n) = 4^K + 3^(n+1)*(2+3*(l+r)) := by
    rw [hr, hl]
    ring
  unfold row
  rw [h2, hl, shift _ _ _ hp, shift _ _ _ hp]
  exact rotated _ _ l r s (cell_lt _ _ hp)

theorem construct (n : ℕ) (s : ℕ → Pulse) :
    ∃ K < 3^n, ∀ i < n, row K i = s i := by
  induction n with
  | zero => exact ⟨0, by decide, by intros; omega⟩
  | succ n ih =>
    obtain ⟨K,hK,h⟩ := ih
    rw [Nat.pow_succ]
    rcases choice_at K n (s n) with e|e|e
    · refine ⟨K, by omega, ?_⟩
      intro i hi
      by_cases eq : i = n
      · subst i; exact e
      exact h i (by omega)
    · refine ⟨K+3^n, by omega, ?_⟩
      intro i hi
      by_cases eq : i = n
      · subst i; exact e
      rw [stable _ _ _ (by omega)]
      exact h i (by omega)
    · refine ⟨K+3^n+3^n, by omega, ?_⟩
      intro i hi
      by_cases eq : i = n
      · subst i; exact e
      rw [stable _ _ _ (by omega), stable _ _ _ (by omega)]
      exact h i (by omega)

end GSTSConstructionField
#print axioms GSTSConstructionField.table
#print axioms GSTSConstructionField.choice_at
#print axioms GSTSConstructionField.stable
#print axioms GSTSConstructionField.construct
