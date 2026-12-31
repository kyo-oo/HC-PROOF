module
public import Init

/-! Response to the December 29 reservoir test. Work pointwise with the
entries of the owner's finitely supported jets. No class injectivity. -/
@[expose] public section
namespace GSTSConstructionField.Jet
universe u v
variable {A : Type u} {H : Type v}

def back (j : Nat → A) (i : Nat) := j (i+1)

def trace (N : A → A) (a : A) : Nat → A
  | 0 => a
  | k+1 => N (trace N a k)

def finite [Zero A] (j : Nat → A) := ∃ k, ∀ i, k ≤ i → j i = 0

theorem shift (N : A → A) (a : A) :
    back (trace N a) = trace N (N a) := by
  funext i
  unfold back
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg N ih

theorem termination [Zero A] (N : A → A) (hn : N 0 = 0) (a : A) :
    finite (trace N a) ↔ ∃ k, trace N a k = 0 := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,h k (Nat.le_refl k)⟩
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    intro i hi
    induction hi with
    | refl => exact h
    | step _ ih => rw [trace,ih,hn]

/-- Largest shift-stable sector on which the depth-zero read intertwines
with a specified operator. Works for the support read and for the class read. -/
theorem maximal (cl : A → H) (T : H → H) (V : (Nat → A) → Prop)
    (stable : ∀ j, V j → V (back j))
    (desc : ∀ j, V j → cl (j 1) = T (cl (j 0))) (j : Nat → A) (hj : V j) :
    ∀ i, cl (j i) = trace T (cl (j 0)) i := by
  intro i
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    change cl (back j i) = _
    rw [ih _ (stable j hj)]
    change trace T (cl (j 1)) i = _
    rw [desc j hj, ← shift]
    rfl

def compatible (cl : A → H) (T : H → H) (j : Nat → A) :=
  ∀ i, cl (j i) = trace T (cl (j 0)) i

theorem stable_read (cl : A → H) (T : H → H) (j : Nat → A)
    (h : compatible cl T j) : compatible cl T (back j) := by
  intro i
  unfold back
  rw [h (i+1),h 1]
  change _ = trace T (T (cl (j 0))) i
  rw [← shift]
  rfl

theorem generate (N : A → A) (T : H → H) (cl : A → H)
    (square : ∀ a, cl (N a) = T (cl a)) (a : A) :
    compatible cl T (trace N a) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact (square (trace N a i)).trans (congrArg T ih)

theorem no_finite_read [Zero A] [Zero H] (cl : A → H) (hz : cl 0 = 0) (T : H → H)
    (j : Nat → A) (h : compatible cl T j)
    (live : ∀ k, trace T (cl (j 0)) k ≠ 0) : ¬ finite j := by
  rintro ⟨k,hk⟩
  apply live k
  rw [← h k,hk k (Nat.le_refl k),hz]

end GSTSConstructionField.Jet
#print axioms GSTSConstructionField.Jet.shift
#print axioms GSTSConstructionField.Jet.termination
#print axioms GSTSConstructionField.Jet.maximal
#print axioms GSTSConstructionField.Jet.stable_read
#print axioms GSTSConstructionField.Jet.generate
#print axioms GSTSConstructionField.Jet.no_finite_read
