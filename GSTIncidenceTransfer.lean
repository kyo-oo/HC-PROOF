module

public import GSTIncidenceFold
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card

/-!
# Exact coefficients of a connected chain of sheet choices

Labels are additive. They can be binary, ternary, mixed, or any finite
abelian group. This file proves the coefficient identities. The claim
about cycles additionally uses the geometric construction in the note.
-/

public section
namespace GSTIncidenceFold

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem shift_sum (a : G) (w : G → ℚ) :
    (∑ u : G, w (a - u)) = ∑ u : G, w u := by
  have inv : Function.Involutive (fun u : G => a - u) := fun u => sub_sub_cancel a u
  exact Fintype.sum_bijective _ inv.bijective _ w (fun _ => rfl)

variable [DecidableEq G]

/-- Subtract the average of the sheets from the neutral sheet. -/
def centered (u : G) : ℚ :=
  (if u = 0 then 1 else 0) - (Fintype.card G : ℚ)⁻¹

theorem centered_zero : (∑ u : G, centered u) = 0 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  simp

/-- The two adjacent edge labels add to the requested endpoint. -/
def join (f g : G → ℚ) (a : G) : ℚ := ∑ u : G, f (a - u) * g u

theorem join_centered (w : G → ℚ) (hw : ∑ u, w u = 0) :
    join w centered = w := by
  funext a
  simp only [join, centered, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    shift_sum, hw, zero_mul, sub_zero]
  simp

/-- The sum over intermediate sheets for n+1 edges. -/
def transfer (w : G → ℚ) : ℕ → G → ℚ
  | 0 => w
  | n+1 => join (transfer w n) centered

theorem transfer_exact (w : G → ℚ) (hw : ∑ u, w u = 0) (n : ℕ) :
    transfer w n = w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [transfer, ih, join_centered w hw]

/-- Put the balancing value on one label absent from the input. -/
def balance (w : G → ℚ) (spare u : G) : ℚ :=
  w u - if u = spare then ∑ v, w v else 0

omit [AddCommGroup G] in
theorem balance_zero (w : G → ℚ) (spare : G) :
    (∑ u, balance w spare u) = 0 := by
  simp [balance, Finset.sum_sub_distrib]

theorem arbitrary_coefficients (w : G → ℚ) (spare : G) (n : ℕ)
    (u : G) (hu : u ≠ spare) :
    transfer (balance w spare) n u = w u := by
  rw [transfer_exact _ (balance_zero w spare)]
  simp [balance, hu]

omit [DecidableEq G] in
/-- Removing a neighboring factor leaves an exposed vertex. Summing
over its deck action gives zero at either orientation of that vertex. -/
theorem exposed_vertex (w : G → ℚ) (hw : ∑ u, w u = 0) (a : G) (rest : ℚ) :
    (∑ u, w (a - u) * rest) = 0 ∧ (∑ u, w (a + u) * rest) = 0 := by
  have plus : (∑ u : G, w (a + u)) = ∑ u : G, w u :=
    Fintype.sum_bijective (fun u => a + u)
      ⟨fun _ _ h => add_left_cancel h, fun v => ⟨v - a, by change a + (v - a) = v; rw [add_comm, sub_add_cancel]⟩⟩
      _ w (fun _ => rfl)
  rw [← Finset.sum_mul, ← Finset.sum_mul, shift_sum, plus, hw, zero_mul]
  exact ⟨rfl,rfl⟩

/-- A nonconstant mask on a finite path must change at an interior
vertex. This includes a nonempty disconnected selection of edges. -/
theorem boundary_vertex (mask : ℕ → Bool) {n : ℕ}
    (hon : ∃ i ≤ n, mask i = true) (hoff : ∃ i ≤ n, mask i = false) :
    ∃ i < n, mask i ≠ mask (i+1) := by
  by_contra h
  have same (j : ℕ) (hj : j ≤ n) : mask 0 = mask j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (ih (Nat.le_of_succ_le hj)).trans
        (Classical.byContradiction fun ne => h ⟨j,hj,ne⟩)
  obtain ⟨i,hi,on'⟩ := hon
  obtain ⟨j,hj,off'⟩ := hoff
  have he := (same i hi).symm.trans (same j hj)
  rw [on',off'] at he
  contradiction

/-- One sheet alphabet and a single balanced first edge realize every
rational coefficient of a finite component list simultaneously. -/
theorem simultaneous_weights {J : Type*} [Fintype J] (tag : J → G)
    (hinj : Function.Injective tag) (spare : G) (free : ∀ j, tag j ≠ spare)
    (weight : J → ℚ) :
    ∃ w : G → ℚ, (∑ u, w u) = 0 ∧ ∀ n j, transfer w n (tag j) = weight j := by
  classical
  let v : G → ℚ := fun u => ∑ j, if tag j = u then weight j else 0
  refine ⟨balance v spare, balance_zero v spare, ?_⟩
  intro n j
  rw [arbitrary_coefficients v spare n _ (free j)]
  simp [v, hinj.eq_iff]

#print axioms simultaneous_weights
#print axioms centered_zero
#print axioms transfer_exact
#print axioms arbitrary_coefficients
#print axioms exposed_vertex
#print axioms boundary_vertex
end GSTIncidenceFold
