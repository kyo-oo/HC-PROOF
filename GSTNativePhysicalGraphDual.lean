import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace GSTNativePhysicalGraphDual
open scoped BigOperators

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- Signed actual face coefficients for a genuine directed two-face packet bank. -/
noncomputable def divergence (h t : E → V) (f : E → ℝ) (v : V) : ℝ :=
  ∑ e, f e * ((if h e = v then 1 else 0) - (if t e = v then 1 else 0))

/-- The pairing against a face potential is exactly the packet sum against its difference,
rather than a mere conservation of abstract labels. -/
theorem potential_pairing (h t : E → V) (f : E → ℝ) (u : V → ℝ) :
    (∑ v, divergence h t f v * u v) = ∑ e, f e * (u (h e) - u (t e)) := by
  classical
  unfold divergence
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ v : V, f e * ((if h e = v then 1 else 0)*u v -
        (if t e = v then 1 else 0)*u v) := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = f e * ((∑ v : V, (if h e = v then 1 else 0)*u v) -
        ∑ v : V, (if t e = v then 1 else 0)*u v) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = _ := by
      simp [ite_mul, eq_comm]

theorem divergence_conserved (h t : E → V) (f : E → ℝ) :
    ∑ v, divergence h t f v = 0 := by
  simpa using potential_pairing h t f (fun _ => 1)

/-- Sharp no-positive-cycle certificate: any bounded face potential majorizing each packet
read by its oriented potential difference bounds the total read by true defect. -/
theorem read_le_half_defect (h t : E → V) (f r : E → ℝ) (u : V → ℝ)
    (D : ℝ) (hf : ∀ e, 0 ≤ f e) (hu0 : ∀ v, 0 ≤ u v) (huD : ∀ v, u v ≤ D)
    (hr : ∀ e, r e ≤ u (h e) - u (t e)) :
    ∑ e, f e*r e ≤ D/2 * (∑ v, |divergence h t f v|) := by
  classical
  let w : V → ℝ := fun v => u v-D/2
  have hw (v : V) : |w v| ≤ D/2 := by
    rw [abs_le]
    dsimp [w]
    constructor <;> linarith [hu0 v,huD v]
  have hpot (e : E) : r e ≤ w (h e)-w (t e) := by
    dsimp [w]
    linarith [hr e]
  calc
    _ ≤ ∑ e, f e*(w (h e)-w (t e)) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hpot e) (hf e))
    _ = ∑ v, divergence h t f v*w v := (potential_pairing h t f w).symm
    _ ≤ ∑ v, |divergence h t f v| * (D/2) := by
      apply Finset.sum_le_sum
      intro v _
      calc
        _ ≤ |divergence h t f v * w v| := le_abs_self _
        _ = |divergence h t f v| * |w v| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hw v) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- A detector with a strict gap defeats every potential of the claimed width. -/
theorem no_bounded_potential (h t : E → V) (f r : E → ℝ)
    (D : ℝ) (hf : ∀ e, 0 ≤ f e)
    (hread : D/2 * (∑ v, |divergence h t f v|) < ∑ e, f e*r e) :
    ¬ ∃ u : V → ℝ, (∀ v, 0 ≤ u v) ∧ (∀ v, u v ≤ D) ∧
        ∀ e, r e ≤ u (h e)-u (t e) := by
  rintro ⟨u,h0,hD,hr⟩
  exact (not_lt_of_ge (read_le_half_defect h t f r u D hf h0 hD hr)) hread

/-- An actually matched walk carries its endpoint data in the type. -/
inductive Walk (h t : E → V) : V → V → Type _
  | nil (v : V) : Walk h t v v
  | step (e : E) {v : V} (w : Walk h t (h e) v) : Walk h t (t e) v

variable {C B : Type*} [AddCommGroup C] [AddCommGroup B]

/-- Genuine packets are added with integral multiplicity one, preserving the actual support. -/
def walkPacket {h t : E → V} (P : E → C) {u v : V} : Walk h t u v → C
    | .nil _ => 0
    | .step e w => P e + walkPacket P w

/-- Actual two-face identities telescope for an arbitrary walk, not just a formal flow. -/
theorem actual_walk_boundary {h t : E → V} (d : C →+ B)
    (P : E → C) (F : V → B) (hp : ∀ e, d (P e) = F (h e)-F (t e))
    {u v : V} (w : Walk h t u v) :
    d (walkPacket P w) = F v - F u := by
  induction w with
  | nil u => simp [walkPacket]
  | step e w ih =>
    simp only [walkPacket, map_add, hp, ih]
    abel

theorem actual_closed_walk {h t : E → V} (d : C →+ B)
    (P : E → C) (F : V → B) (hp : ∀ e, d (P e) = F (h e)-F (t e))
    {u : V} (w : Walk h t u u) : d (walkPacket P w) = 0 := by
  rw [actual_walk_boundary d P F hp, sub_self]

end GSTNativePhysicalGraphDual
