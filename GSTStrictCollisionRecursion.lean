import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
The purely algebraic termination and invariant of strict collision recycling.
A geometric step places finitely many pending carriers and replaces their
overlaps by a strictly smaller-rank list, preserving every point score.
The finite projection, transversality and geometric realization are proved
separately in the research note.
-/

namespace GSTStrictCollisionRecursion

variable {Carrier Atom M : Type*} [AddCommMonoid M]

def pendingScore (score : Carrier → Atom → M) (todo : List Carrier) (w : Atom) : M :=
  (todo.map fun C => score C w).sum

theorem compile (score : Carrier → Atom → M) (rank : List Carrier → ℕ)
    (zeroScore : ∀ t, rank t = 0 → ∀ w, pendingScore score t w = 0)
    (step : ∀ L t, 0 < rank t → ∃ (L' : Carrier) (t' : List Carrier),
      rank t' < rank t ∧ ∀ w,
        score L' w + pendingScore score t' w = score L w + pendingScore score t w)
    (L : Carrier) (t : List Carrier) :
    ∃ K : Carrier, ∀ w, score K w = score L w + pendingScore score t w := by
  suffices h : ∀ k (todo : List Carrier), rank todo ≤ k → ∀ base : Carrier,
      ∃ K : Carrier, ∀ w, score K w = score base w + pendingScore score todo w from
    h (rank t) t (Nat.le_refl _) L
  intro k
  induction k with
  | zero =>
    intro todo ht base
    refine ⟨base, fun w => ?_⟩
    rw [zeroScore todo (Nat.eq_zero_of_le_zero ht) w, add_zero]
  | succ k ih =>
    intro todo ht base
    by_cases hz : rank todo = 0
    · refine ⟨base, fun w => ?_⟩
      rw [zeroScore todo hz w, add_zero]
    · obtain ⟨base', todo', hlt, heq⟩ := step base todo (Nat.pos_of_ne_zero hz)
      have hb : rank todo' ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt ht)
      obtain ⟨K, hK⟩ := ih todo' hb base'
      exact ⟨K, fun w => (hK w).trans (heq w)⟩

#print axioms compile

end GSTStrictCollisionRecursion
