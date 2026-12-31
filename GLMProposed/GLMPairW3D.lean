/-
GLM-PROPOSED — Wave 3, pair D.  UNCHECKED: this file has NOT been elaborated
against the pinned toolchain (Mathlib 4.33.0-rc2); it must be checked before
any use.  Mathlib-only: no HC-PROOF import.  No proof placeholders, no new
axioms, no kernel-reduction decision tactic; the target is unchanged.

Purpose.  Astra's S-field flux layer (GSTSPhysicalFlux.lean @ c4196a3b) ends in
Pulse inequalities such as
  signal ((escape competitor).k m) n ≠ observe (competitor n) n   (escape_all, :239-241)
  signal (beyond.k m) k ≠ signal k k                               (beyond_every_power, :258-259)
where `Pulse` is the three-element enumeration `minus | idle | plus`
(GSTSConstructionField.lean:9-11).  In the repository the only way a Pulse
reaches a cycle-valued term is `Wave.sign` (GSTSWave.lean:36-40), which sends a
pulse and a vector to `+v`, `0` or `-v`.  The statements below isolate the
exact arithmetic reason a Pulse inequality is not a geometric separation of
the kind `q (A (cl z)) ≠ 0` demanded by `FinalPush`
(GSTQuantaFluxClosure.lean:141-145 at d3b23085):

  * a linear reading of `sign p v` is nonzero exactly when `p ≠ idle` and
    `q v ≠ 0`; so the three-element enumeration acts as the two-element
    partition `{idle} | {plus, minus}` for every reading `q (…) ≠ 0`, and
    the true Pulse inequality `plus ≠ minus` is invisible to every linear
    reading (sign_reading_ne_zero_iff, plus_minus_indistinguishable);
  * the stall that drives `escape`/`beyond` is forced by `spare` alone
    (`spare old old b ≠ old` for all `old b`), not by a failed geometric
    test (spare_self_ne_old);
  * the decoder `read` does separate an attained integer pair from its
    negative, yet no linear functional separates any vector from its
    negative (read_pair_and_negative, no_reading_separates_neg).

`Pulse`, `sign`, `spare`, `read` restate Astra's definitions verbatim in a
Mathlib-only namespace so the file is self-contained.  They are labelled
GLM-PROPOSED because they are restatements, not because their content is new.
-/
import Mathlib

namespace GLMPairW3D

/-- Restatement of `GSTSConstructionField.Pulse` (GSTSConstructionField.lean:9-11). -/
inductive Pulse where
  | minus | idle | plus
  deriving DecidableEq

/-- Restatement of `GSTSConstructionField.Wave.sign` (GSTSWave.lean:36-40). -/
def sign {A : Type*} [AddCommGroup A] : Pulse → A → A
  | .plus, v => v
  | .idle, _ => 0
  | .minus, v => -v

/-- Restatement of `GSTSConstructionField.QuantaFlux.spare` (GSTSPhysicalFlux.lean:206-210). -/
def spare (old a b : Pulse) : Pulse :=
  if old ≠ a ∧ old ≠ b then old
  else if a ≠ .idle ∧ b ≠ .idle then .idle
  else if a ≠ .plus ∧ b ≠ .plus then .plus
  else .minus

/-- Restatement of `GSTSConstructionField.read` (GSTSConstructionField.lean:21-25). -/
def read (x y : ℤ) : Pulse :=
  if y ≤ -200 ∨ (-120 ≤ y ∧ y < -40) then .idle
  else if y < -120 ∨ (-8 ≤ y ∧ y ≤ 24 ∧ (x = 16 ∨ x = 6 ∨ x = 24 ∨ x = -6))
      ∨ (88 ≤ y ∧ x = 18) then .plus
  else .minus

/-- **The abstract fact.** A linear reading of a signed vector is nonzero
exactly when the pulse is not `idle` and the vector itself reads nonzero. -/
theorem sign_reading_ne_zero_iff {M : Type*} [AddCommGroup M] [Module ℚ M]
    (q : M →ₗ[ℚ] ℚ) (v : M) (p : Pulse) :
    q (sign p v) ≠ 0 ↔ p ≠ .idle ∧ q v ≠ 0 := by
  cases p with
  | plus =>
    show q v ≠ 0 ↔ Pulse.plus ≠ Pulse.idle ∧ q v ≠ 0
    simp
  | idle =>
    show q (0 : M) ≠ 0 ↔ Pulse.idle ≠ Pulse.idle ∧ q v ≠ 0
    simp [LinearMap.map_zero]
  | minus =>
    show q (-v) ≠ 0 ↔ Pulse.minus ≠ Pulse.idle ∧ q v ≠ 0
    rw [LinearMap.map_neg]
    simp [neg_eq_zero]

/-- **Corollary.** `plus ≠ minus` is a true Pulse inequality, yet it is
invisible to every linear reading: no `q` vanishes on exactly one of
`sign .plus v` and `sign .minus v`. -/
theorem plus_minus_indistinguishable {M : Type*} [AddCommGroup M] [Module ℚ M]
    (q : M →ₗ[ℚ] ℚ) (v : M) : q (sign .plus v) ≠ 0 ↔ q (sign .minus v) ≠ 0 := by
  show q v ≠ 0 ↔ q (-v) ≠ 0
  rw [LinearMap.map_neg]
  simp [neg_eq_zero]

/-- **Forced stall.** In `escape` and `beyond` the first excluded reading is
the current reading itself (`A n k := signal k n`), so the requested pulse is
`spare old old b`.  It always differs from `old`: the read is unmet at every
depth by arithmetic alone. -/
theorem spare_self_ne_old (old b : Pulse) : spare old old b ≠ old := by
  cases old <;> cases b <;> decide

/-- **An attained pair that `read` separates from its negative.**
`(16, 6) = (derivative (4^2) 1 2, derivative (4^2) 2 2)` is the integer pair
behind `signal 2 1 = .plus` (GSTSPhysicalFlux.lean:70-73, 134-135); its
negative reads `.minus`. -/
theorem read_pair_and_negative : read 16 6 = .plus ∧ read (-16) (-6) = .minus := by
  decide

/-- **No linear reading separates a vector from its negative.** -/
theorem no_reading_separates_neg {M : Type*} [AddCommGroup M] [Module ℚ M]
    (q : M →ₗ[ℚ] ℚ) (v : M) : ¬ (q v = 0 ∧ q (-v) ≠ 0) := by
  intro h
  obtain ⟨h0, h1⟩ := h
  rw [LinearMap.map_neg, h0, neg_zero] at h1
  exact h1 rfl

end GLMPairW3D
