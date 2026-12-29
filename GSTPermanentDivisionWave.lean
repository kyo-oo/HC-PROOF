module

public import GSTPermanentDivision

/-!
# A stationary wave built from the actual permanent-reserve pulses

At an extension, the new pulse carries a normalized read on the new
channel and zero on all previously pinned channels. Freeze each pulse
at its birth. Drive all of them by the current observations simultaneously.
The single resulting operator, iterated for the length of the run,
returns exactly the remainder of sequential navigation.
-/

public noncomputable section
namespace GSTPermanentDivision

universe u v w
variable {D : Type u} {H : Type v} {I : Type w}
  [AddCommGroup H] [Module ℚ H]

variable (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ)
  (L B : H →ₗ[ℚ] Packet D)

def freeze (i : I) (d : D) : H →ₗ[ℚ] Packet D :=
  B + (q i).smulRight ((q i (C (pulse C L d)))⁻¹ • pulse C L d)

theorem freeze_apply (i : I) (d : D) (y : H) :
    freeze C q L B i d y =
      B y + (q i y / q i (C (pulse C L d))) • pulse C L d := by
  simp only [freeze, LinearMap.add_apply, LinearMap.smulRight_apply,
    smul_smul, div_eq_mul_inv]

theorem wave_step (i : I) (d : D) (y : H) :
    defect C (freeze C q L B i d) y =
      defect C B y - (q i y / q i (C (pulse C L d))) • C (pulse C L d) := by
  rw [defect_apply, freeze_apply, map_add, map_smul, ← sub_sub, defect_apply]

variable {C q L B} {S : Finset I} {x : H} {n : ℕ}

/-- The pulse schedule generates both the sequential controller L and
the frozen drive B. No relation on arbitrary endomorphisms is assumed. -/
inductive Wired (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ)
    (S : Finset I) (x : H) :
    ℕ → (H →ₗ[ℚ] Packet D) → (H →ₗ[ℚ] Packet D) → Prop
  | start : Wired C q S x 0 0 0
  | step {n L B i d} : Wired C q S x n L B → Request C q S x L i d →
      Wired C q S x (n+1) (extend C q L i d) (freeze C q L B i d)

theorem Run.wire (h : Run C q S x n L) : ∃ B, Wired C q S x n L B := by
  induction h with
  | start => exact ⟨0,.start⟩
  | step _ r ih =>
    obtain ⟨B,hB⟩ := ih
    exact ⟨_,.step hB r⟩

theorem last_pulse (f g : H →ₗ[ℚ] H) (h : ∀ y, g (g y) = g (f y)) (k : ℕ) (y : H) :
    g^[k+1] y = g (f^[k] y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, h, Function.iterate_succ_apply']

theorem Wired.wave (hw : Wired C q S x n L B) :
    (∀ y, B (defect C L y) = 0) ∧
    (∀ y, (defect C B)^[n] y = defect C L y) := by
  induction hw with
  | start => exact ⟨by simp, fun y => by simp [defect_apply]⟩
  | @step n L B i d old r ih =>
    have live := r.2.2
    have zero : B (C (pulse C L d)) = 0 := by
      rw [pulse_read, ih.1]
    let B' := freeze C q L B i d
    have die : defect C B' (C (pulse C L d)) = 0 := by
      dsimp only [B']
      rw [wave_step, defect_apply, zero, map_zero, sub_zero,
        div_self live, one_smul, sub_self]
    have merge : ∀ y, defect C B' (defect C B' y) = defect C B' (defect C B y) := by
      intro y
      rw [show defect C B' y = _ from wave_step C q L B i d y,
        map_sub, map_smul, die, smul_zero, sub_zero]
    have next (y : H) : defect C (extend C q L i d) y =
        defect C L y - (q i (defect C L y) / q i (C (pulse C L d))) • C (pulse C L d) := by
      rw [defect_apply, extend_apply, map_add, map_smul, ← sub_sub, defect_apply]
    constructor
    · intro y
      have quiet : B (defect C (extend C q L i d) y) = 0 := by
        rw [next, map_sub, map_smul, zero, ih.1, smul_zero, sub_zero]
      have pin : q i (defect C (extend C q L i d) y) = 0 := by
        rw [next, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ live, sub_self]
      rw [freeze_apply, quiet, pin, zero_div, zero_smul, add_zero]
    · intro y
      rw [last_pulse _ _ merge, ih.2, wave_step, next,
        defect_apply C B, ih.1, map_zero, sub_zero]

theorem Wired.stable (hw : Wired C q S x n L B) (y : H) (k : ℕ) :
    (defect C B)^[n+k] y = defect C L y := by
  induction k with
  | zero => exact hw.wave.2 y
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, defect_apply C B,
      hw.wave.1, map_zero, sub_zero]

/-- This is the actual packet accumulated by the wave, one pulse per tick. -/
def jet (C : Packet D →ₗ[ℚ] H) (B : H →ₗ[ℚ] Packet D) (y : H) : ℕ → Packet D
  | 0 => 0
  | k+1 => jet C B y k + B ((defect C B)^[k] y)

theorem jet_read (y : H) (k : ℕ) :
    C (jet C B y k) = y - (defect C B)^[k] y := by
  induction k with
  | zero => simp [jet]
  | succ k ih =>
    rw [jet, map_add, ih, Function.iterate_succ_apply', defect_apply, sub_sub_eq_add_sub, sub_add_eq_add_sub]

theorem Wired.jet_lands (hw : Wired C q S x n L B) (y : H) :
    C (jet C B y n) = C (L y) := by
  rw [jet_read, hw.wave.2, defect_apply, sub_sub_cancel]

#print axioms Run.wire
#print axioms Wired.wave
#print axioms Wired.stable
#print axioms Wired.jet_lands
end GSTPermanentDivision
