/-
GLM-PROPOSED — LEAN-UNCHECKED (session 038, integrator, assignment 9 part)
GLMS38W00.lean — the complementary read and the scalar word (abstract form).

Self-contained: `import Mathlib` only (Mathlib v4.33.0-rc2). No repository import.
Written in a sandbox WITHOUT a Lean toolchain: this file has never been compiled.
Label: LEAN-UNCHECKED. No placeholders, no decision procedures, no new axiom.

Abstract content of BOSS's deliverable for the genuine geometric return. `E` is the rational
cohomology of one chart in weight `2p`, `C` the actual codimension-`p` cycles, `cl : C →ₗ[ℚ] E`
the cycle-class map, `U : Submodule ℚ E` the rational Hodge classes.

* `exists_read_of_ne_zero` — for every class `b ≠ 0` there is a READ `r` with `r b ≠ 0`
  (the complementary read of Astra's cycle `B`: pure separation, the owner's call shape of
  `Submodule.exists_dual_map_eq_bot_of_notMem`).
* `scalarWord r w` — the operator `x ↦ r x • w`; with `w := cl c` it is the operator of the
  word `r ⊗ cl c`.
* `agree_of_agree_on_points` — POINT IDENTITIES SUFFICE: an operator that agrees with the
  scalar word on a set `S` of point classes agrees with it on `span ℚ S`, hence on every
  actual cycle whose class lies in that span (in particular on `B`).
* `scalarWord_mem_of_mem` — the scalar word lands in `U` whenever `w ∈ U` (the Hodge
  preservation law of the word; `cl c` Hodge is exactly what is needed — no primitivity or
  Hodge assumption on `B`).
* `ne_zero_of_agree` — under the point identity, the word reads `B` with nonzero Hodge output
  `r (cl B) • cl c`.

Consequence (paper): the deliverable reduces EXACTLY to the question which reads `r` make
`r ⊗ cl c` a REALIZED word in the owner's sense (`RealizedCorrespondenceWord V H p`). This
file settles the linear algebra; it does not settle realizability.
-/
import Mathlib

namespace GLMS38W00

variable {E C : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup C] [Module ℚ C]

/-- **A nonzero class has a complementary read.** For every `b ≠ 0` there is a linear read
`r` with `r b ≠ 0`. Proof: `b ∉ ⊥`, so the separation lemma gives `r` with `r b ≠ 0` (the
owner's call shape, `GSTRelativeGramTrace.lean:102-109`). -/
theorem exists_read_of_ne_zero {b : E} (hb : b ≠ 0) : ∃ r : E →ₗ[ℚ] ℚ, r b ≠ 0 := by
  have hnot : b ∉ (⊥ : Submodule ℚ E) := fun h => hb ((Submodule.mem_bot ℚ).mp h)
  obtain ⟨r, hr, _⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  exact ⟨r, hr⟩

/-- **The scalar word of a read and a fixed class:** `scalarWord r w x = r x • w`. With
`w := cl c` this is the cohomology operator of `r ⊗ cl c`. -/
def scalarWord (r : E →ₗ[ℚ] ℚ) (w : E) : E →ₗ[ℚ] E := LinearMap.smulRight r w

theorem scalarWord_apply (r : E →ₗ[ℚ] ℚ) (w : E) (x : E) : scalarWord r w x = r x • w :=
  LinearMap.smulRight_apply r w x

/-- **Point identities suffice.** If a linear operator `T` (the cohomology operator of a
realized word) agrees with the scalar word `r ⊗ w` on every class in a set `S`, it agrees on
the ℚ-span of `S`. Hence on every actual cycle `Z` with `cl Z ∈ span ℚ S`:
`T (cl Z) = r (cl Z) • w`. -/
theorem agree_of_agree_on_points (T : E →ₗ[ℚ] E) (r : E →ₗ[ℚ] ℚ) (w : E) (S : Set E)
    (h : ∀ x ∈ S, T x = r x • w) : ∀ x ∈ Submodule.span ℚ S, T x = r x • w := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_smul]
  | smul a x _ hx => simp only [map_smul, hx, smul_smul, smul_eq_mul]

/-- **Hodge preservation of the scalar word.** If the fixed class `w` is Hodge (`w ∈ U`), the
scalar word sends EVERY class into `U`. Only `cl c` is assumed Hodge — nothing is assumed of
the read cycle `B`. -/
theorem scalarWord_mem_of_mem (r : E →ₗ[ℚ] ℚ) {U : Submodule ℚ E} {w : E} (hw : w ∈ U) (x : E) :
    scalarWord r w x ∈ U :=
  U.smul_mem (r x) hw

/-- **The word reads `B`.** If `T` agrees with the scalar word on a set spanning `cl B`, the
read is nonzero, and `w ≠ 0`, then `T (cl B) ≠ 0` — and it equals `r (cl B) • w`. -/
theorem ne_zero_of_agree (T : E →ₗ[ℚ] E) (r : E →ₗ[ℚ] ℚ) {w b : E} (S : Set E)
    (h : ∀ x ∈ S, T x = r x • w) (hb : b ∈ Submodule.span ℚ S) (hr : r b ≠ 0)
    (hw : w ≠ 0) : T b ≠ 0 := by
  rw [agree_of_agree_on_points T r w S h b hb]
  exact smul_ne_zero hr hw

/-- **The cycle side of the scalar word.** On the cycle space, `Z ↦ r (cl Z) • c` is linear and
its class is the scalar word of the class: `cl (cycleSide r cl c Z) = r (cl Z) • cl c`. This is
the naturality law a realized pair `(cycleOperator, cohomologyOperator)` must satisfy, proved
here for the scalar pair. -/
def cycleSide (r : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (c : C) : C →ₗ[ℚ] C :=
  LinearMap.smulRight (r.comp cl) c

theorem cycleSide_apply (r : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (c : C) (Z : C) :
    cycleSide r cl c Z = r (cl Z) • c :=
  LinearMap.smulRight_apply _ _ _

theorem cycleClass_cycleSide (r : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (c : C) (Z : C) :
    cl (cycleSide r cl c Z) = r (cl Z) • cl c := by
  rw [cycleSide_apply, map_smul]

/-- **Linear read of the cycle.** `r ∘ cl` is the read on cycles induced by `r`; `B` is read
exactly when `r (cl B) ≠ 0`. -/
theorem read_comp_apply (r : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (Z : C) : (r.comp cl) Z = r (cl Z) := rfl

end GLMS38W00

#print axioms GLMS38W00.exists_read_of_ne_zero
#print axioms GLMS38W00.scalarWord_apply
#print axioms GLMS38W00.agree_of_agree_on_points
#print axioms GLMS38W00.scalarWord_mem_of_mem
#print axioms GLMS38W00.ne_zero_of_agree
#print axioms GLMS38W00.cycleSide_apply
#print axioms GLMS38W00.cycleClass_cycleSide
#print axioms GLMS38W00.read_comp_apply
