module
public import GSTSClosedBirth
public import Mathlib.Data.Finset.Basic

/-! Alternating copy graphs. The empty subset represents the collapsed
image, which has zero push in positive dimension. -/
@[expose] public section
namespace GSTSConstructionField.Copy
open scoped Classical
variable {I A : Type*} [DecidableEq I] [AddCommGroup A]

/-- One plus and one minus per output slot, including every subgraph. -/
def contrast (f : Finset I → A) : List I → Finset I → A
  | [], u => f u
  | i :: l, u => contrast f l (insert i u) - contrast f l u

def mask (f : Finset I → A) (l : List I) := contrast f l ∅

/-- On a diagonal with moving coordinates s, a chosen output i moves
exactly when the input slot read by i moves. -/
def graph (f : Finset I → A) (read : I → I) (s d : Finset I) :=
  f (d.filter (fun i => read i ∈ s))

theorem transfer (f : Finset I → A) (read : I → I) (s u : Finset I) (b : List I) :
    contrast (graph f read s) b u =
      if ∀ i ∈ b, read i ∈ s then
        contrast f b (u.filter (fun i => read i ∈ s)) else 0 := by
  induction b generalizing u with
  | nil => simp [contrast, graph]
  | cons i b ih =>
    simp only [contrast, ih, Finset.filter_insert, List.forall_mem_cons]
    split_ifs <;> simp_all

def probe (s : Finset I) (z : A) (u : Finset I) :=
  if s ⊆ u then z else 0

theorem cancel (s : Finset I) (z : A) (l : List I) (hl : l.Nodup) (u : Finset I) :
    contrast (probe s z) l u =
      if ∀ i, (i ∈ s ∧ i ∉ u) ↔ i ∈ l then z else 0 := by
  induction l generalizing u with
  | nil =>
    simp only [contrast,probe]
    have e : s ⊆ u ↔ ∀ i, (i ∈ s ∧ i ∉ u) ↔ i ∈ ([] : List I) := by
      change (∀ ⦃i⦄, i ∈ s → i ∈ u) ↔ _
      simp only [List.not_mem_nil]
      grind
    exact ite_cond_congr (propext e)
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    rw [contrast, ih ht, ih ht]
    by_cases h : i ∈ s ∧ i ∉ u
    · have ne : ¬ (∀ j, (j ∈ s ∧ j ∉ u) ↔ j ∈ l) :=
        fun he => hi ((he i).mp h)
      have e : (∀ j, (j ∈ s ∧ j ∉ insert i u) ↔ j ∈ l) ↔
          (∀ j, (j ∈ s ∧ j ∉ u) ↔ j ∈ i :: l) := by
        simp only [Finset.mem_insert,List.mem_cons]
        grind
      rw [if_neg ne, sub_zero]
      exact ite_cond_congr (propext e)
    · have ne : ¬ (∀ j, (j ∈ s ∧ j ∉ u) ↔ j ∈ i :: l) :=
        fun he => h ((he i).mpr (List.mem_cons_self ..))
      have e : (∀ j, (j ∈ s ∧ j ∉ insert i u) ↔ j ∈ l) ↔
          (∀ j, (j ∈ s ∧ j ∉ u) ↔ j ∈ l) := by
        simp only [Finset.mem_insert]
        grind
      rw [if_neg ne, sub_eq_zero]
      exact ite_cond_congr (propext e)

/-- Signed sums taken first over the input mask and then over actual
copy/reset outputs. No assumed input-to-output class equalities. -/
theorem matrix_unit (f : Finset I → A) (read : I → I) (a : Finset I)
    (b l : List I) (hl : l.Nodup) (onto : ∀ j, j ∈ a ↔ ∃ i ∈ b, read i = j) :
    mask (fun s => mask (graph f read s) b) l =
      if ∀ j, j ∈ a ↔ j ∈ l then mask f b else 0 := by
  have e : (fun s => mask (graph f read s) b) = probe a (mask f b) := by
    funext s
    have h : (∀ i ∈ b, read i ∈ s) ↔ a ⊆ s := by
      constructor
      · intro h j hj
        obtain ⟨i,hi,rfl⟩ := (onto j).mp hj
        exact h i hi
      · exact fun h i hi => h ((onto _).mpr ⟨i,hi,rfl⟩)
    unfold mask probe
    rw [transfer]
    exact ite_congr (propext h) (by intros; simp) (fun _ => rfl)
  rw [e]
  unfold mask
  rw [cancel a _ l hl]
  simp

variable {Y : Type*}

/-- Keep these coordinates, reset all others to the fixed point o. -/
def reset (o : Y) (x : I → Y) (s : Finset I) (i : I) :=
  if i ∈ s then x i else o

def edge (o : Y) (read : I → I) (b : List I) (F : (I → Y) → A) (x : I → Y) :=
  mask (fun d => F (reset o (x ∘ read) d)) b

/-- The whole pair of graph sums on an arbitrary input tuple.
F may read a formal graph, so this check does not use rational equivalence. -/
theorem composition (o : Y) (f g : I → I) (a : Finset I)
    (b l : List I) (hl : l.Nodup) (onto : ∀ j, j ∈ a ↔ ∃ i ∈ b, f i = j)
    (F : (I → Y) → A) (x : I → Y) :
    edge o g l (edge o f b F) x =
      if ∀ j, j ∈ a ↔ j ∈ l then edge o (g ∘ f) b F x else 0 := by
  let z := fun d => F (reset o (x ∘ (g ∘ f)) d)
  have e : (fun s => edge o f b F (reset o (x ∘ g) s)) =
      (fun s => mask (graph z f s) b) := by
    funext s
    unfold edge
    apply congrArg (fun t => mask t b)
    funext d
    unfold graph z
    apply congrArg F
    funext i
    simp only [reset, Function.comp_apply, Finset.mem_filter]
    split_ifs <;> simp_all
  change mask (fun s => edge o f b F (reset o (x ∘ g) s)) l = _
  rw [e]
  exact matrix_unit z f a b l hl onto

end GSTSConstructionField.Copy
#print axioms GSTSConstructionField.Copy.composition
#print axioms GSTSConstructionField.Copy.transfer
#print axioms GSTSConstructionField.Copy.cancel
#print axioms GSTSConstructionField.Copy.matrix_unit
