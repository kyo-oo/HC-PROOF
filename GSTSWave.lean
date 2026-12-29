module
public import GSTSConstructionField
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
Compile formal additive expressions in raw births and ordered D-folds.
Each instruction has exactly two native memory steps. The emitted list
of slots contains only raw addresses and individual D letters.
-/
public section
namespace GSTSConstructionField.Wave
variable {I J A : Type*} [AddCommGroup A]

inductive Term (I J : Type*) where
  | seed (i : I)
  | add (x y : Term I J)
  | neg (x : Term I J)
  | act (j : J) (x : Term I J)

variable (z : I → A) (D : J → A →+ A)
def value : Term I J → A
  | .seed i => z i
  | .add x y => value x + value y
  | .neg x => -value x
  | .act j x => D j (value x)

abbrev Slot (I J : Type*) := Bool × (I ⊕ J)
abbrev Line (I J : Type*) := Slot I J × Pulse

def evalSlot (k : I ⊕ J) (y : A) : A :=
  match k with
  | .inl i => z i
  | .inr j => D j y

def sign (s : Pulse) (y : A) : A :=
  match s with
  | .plus => y
  | .idle => 0
  | .minus => -y

def step (k : I ⊕ J) (s : Pulse) (m : A × A) : A × A :=
  (m.2, m.1 + sign s (evalSlot z D k m.2))

def fire (l : Line I J) (m : A × A) : A × A :=
  if l.1.1 then step z D l.1.2 .idle (step z D l.1.2 l.2 m)
  else step z D l.1.2 l.2 (step z D l.1.2 .idle m)

def run : List (Line I J) → A × A → A × A
  | [], m => m
  | l :: ls, m => run ls (fire z D l m)

theorem append (w v : List (Line I J)) (m : A × A) :
    run z D (w++v) m = run z D v (run z D w m) := by
  induction w generalizing m with
  | nil => rfl
  | cons l ls ih => exact ih _

def move (left : Bool) (a : A) (m : A × A) : A × A :=
  if left then (m.1+a,m.2) else (m.1,m.2+a)

def pol (b : Bool) (a : A) := if b then a else -a

def code : Term I J → Bool → Bool → List (Line I J)
  | .seed i, left, b => [((left,.inl i), if b then .plus else .minus)]
  | .add x y, left, b => code x left b ++ code y left b
  | .neg x, left, b => code x left (!b)
  | .act j x, left, b =>
    code x (!left) b ++ [((left,.inr j),.plus)] ++
    code x (!left) (!b) ++ [((left,.inr j),.minus)]

theorem translate (t : Term I J) (left b : Bool) (m : A × A) :
    run z D (code t left b) m = move left (pol b (value z D t)) m := by
  induction t generalizing left b m with
  | seed i =>
    cases left <;> cases b <;> simp [code, run, fire, step, sign, evalSlot, value, move, pol]
  | add x y ih ig =>
    rw [code, append, ih, ig, value]
    cases left <;> cases b <;> simp [move, pol] <;> abel
  | neg x ih =>
    rw [code, ih, value]
    cases b <;> simp [pol]
  | act j x ih =>
    rw [code, append, append, append, ih, ih, value]
    cases left <;> cases b <;>
      simp [move, pol, run, fire, step, sign, evalSlot, map_add, map_neg] <;> abel

def drive : List (Slot I J) → (ℕ → Pulse) → A × A → A × A
  | [], _, m => m
  | k :: ks, s, m => drive ks (fun i => s (i+1)) (fire z D (k,s 0) m)

theorem replay (w : List (Line I J)) (s : ℕ → Pulse)
    (h : ∀ i, ∀ hi : i < w.length, s i = (w[i]).2) (m : A × A) :
    drive z D (w.map Prod.fst) s m = run z D w m := by
  induction w generalizing m s with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, drive, run, h 0 (by simp)]
    apply ih
    intro i hi
    exact h (i+1) (by simp [hi])

/-- A single bounded exponent drives the translation simultaneously
for every interpretation and for every initial memory. -/
theorem wave (t : Term I J) :
    ∃ K < 3^(code t false true).length,
      ∀ (A : Type) [AddCommGroup A] (z : I → A) (D : J → A →+ A) (x y : A),
      drive z D ((code t false true).map Prod.fst) (row K) (x,y) =
        (x,y+value z D t) := by
  let w := code t false true
  let s : ℕ → Pulse := fun i => if h : i < w.length then w[i].2 else .idle
  obtain ⟨K,hK,h⟩ := construct w.length s
  refine ⟨K,hK,?_⟩
  intro A inst z D x y
  have hr : ∀ i, ∀ hi : i < w.length, row K i = w[i].2 := by
    intro i hi
    rw [h i hi]
    exact dif_pos hi
  rw [replay z D w (row K) hr]
  unfold w
  rw [translate]
  rfl

/-- Place a fixed four-event contrast in front of any signed D-fold word.
The same graph determines the orientation and the entire execution. -/
theorem with_front (t : Term I J) (k : ℕ) :
    ∃ K < 3^((code t false true).length+4),
      (∀ i < 4, row K i = row k i) ∧
      ∀ (A : Type*) [AddCommGroup A] (z : I → A) (D : J → A →+ A),
      drive z D ((code t false true).map Prod.fst) (fun i => row K (i+4)) (0,0) =
        (0,value z D t) := by
  let w := code t false true
  let s : ℕ → Pulse := fun i => if i < 4 then row k i else
    if h : i-4 < w.length then w[i-4].2 else .idle
  obtain ⟨K,hK,h⟩ := construct (w.length+4) s
  refine ⟨K,hK,?_,?_⟩
  · intro i hi
    rw [h i (by omega)]
    exact if_pos hi
  · intro A inst z D
    have hr : ∀ i, ∀ hi : i < w.length, row K (i+4) = w[i].2 := by
      intro i hi
      rw [h _ (by omega)]
      simp [s,hi]
    rw [replay z D w (fun i => row K (i+4)) hr]
    unfold w
    rw [translate]
    simp [move,pol]

end GSTSConstructionField.Wave
#print axioms GSTSConstructionField.Wave.translate
#print axioms GSTSConstructionField.Wave.wave
#print axioms GSTSConstructionField.Wave.with_front
