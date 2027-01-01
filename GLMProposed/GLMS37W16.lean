/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W16)
B.16 — PAIRING-VISIBILITY WITNESS (audit of DOT's Čech–finite trace detector,
`research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md` §2).
DOT's `q_α(W) = c_{(−1,…,−1)}(Tr a) / c_{(−1,…,−1)}(H^p)` with `∫_{P^p} Tr(α_H) = ∫_W α_H`
(lines 16, 20) is the PAIRING `W ↦ ⟨α, [W]⟩` of the Hodge class `α` with the cycle `W`: the single
functional `B α` below, not an independent detector `q`.  A nonzero pairing of `α` with an
algebraic cycle certifies that `B α` sees the bank (a), (c); it does not meet the acceptance
target (BRIEF F1) `∀ q, q α ≠ 0 → ∃ Z, q (cl Z) ≠ 0`, which quantifies over EVERY independent
`q` (d), (e).  Nothing here constructs a cycle, a Hodge class, a pushforward or a trace.
-/
import Mathlib

namespace GLMS37W16

/-- The two-dimensional rational fibre; `![a, b]` is the vector `(a, b)`
(notation as in `GSTMathboxCMNumberBridge.lean:124`). -/
abbrev F : Type := Fin 2 → ℚ

/-- The symplectic (hyperbolic) pairing `B x y = x₀ y₁ − x₁ y₀` as a curried ℚ-linear map.
`B α` is the abstract form of DOT's trace detector `q_α`. -/
def B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ :=
  LinearMap.mk
    (fun x =>
      LinearMap.mk (fun y => x 0 * y 1 - x 1 * y 0)
        (by
          intro y z
          simp only [Pi.add_apply]
          ring)
        (by
          intro c y
          simp only [Pi.smul_apply, smul_eq_mul]
          ring))
    (by
      intro x z
      apply LinearMap.ext
      intro y
      show (x + z) 0 * y 1 - (x + z) 1 * y 0
          = (x 0 * y 1 - x 1 * y 0) + (z 0 * y 1 - z 1 * y 0)
      simp only [Pi.add_apply]
      ring)
    (by
      intro c x
      apply LinearMap.ext
      intro y
      show (c • x) 0 * y 1 - (c • x) 1 * y 0 = c • (x 0 * y 1 - x 1 * y 0)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

/-- The pairing, applied. -/
theorem B_apply (x y : F) : B x y = x 0 * y 1 - x 1 * y 0 := rfl
/-- Coordinates of `![a, b]` (owner lemmas `Matrix.cons_val_zero/succ`, `GSTCubicNilpotentDressing.lean:158`). -/
theorem vec_zero (a b : ℚ) : (![a, b] : Fin 2 → ℚ) 0 = a := by simp only [Matrix.cons_val_zero]
theorem vec_one (a b : ℚ) : (![a, b] : Fin 2 → ℚ) 1 = b := by
  show Matrix.cons a (![b] : Fin 1 → ℚ) (Fin.succ 0) = b
  rw [Matrix.cons_val_succ, Matrix.cons_val_zero]

/-- The class of the algebraic cycle: the only algebraic direction of the bank. -/
def β : F := ![0, 1]
/-- A rational Hodge class that is not algebraic. -/
def α : F := ![1, 0]
/-- The bank of cycle classes: exactly the multiples of `β`. -/
def A : Submodule ℚ F := Submodule.span ℚ {β}
/-- The cycle-class map (the identity here, so `range cl` spans everything; `cl Z = Z`). -/
def cl : F →ₗ[ℚ] F := LinearMap.id

theorem beta_def : β = (![0, 1] : Fin 2 → ℚ) := rfl
theorem alpha_def : α = (![1, 0] : Fin 2 → ℚ) := rfl
theorem cl_apply (Z : F) : cl Z = Z := rfl
theorem beta_zero : β 0 = 0 := by rw [beta_def, vec_zero]
theorem alpha_zero : α 0 = 1 := by rw [alpha_def, vec_zero]

/-- (a) The pairing detector `B α` reads the algebraic cycle `β`: `B α β = 1 ≠ 0`. -/
theorem pairing_sees : B α β = 1 := by
  simp only [B_apply, alpha_def, beta_def, vec_zero, vec_one]
  ring

/-- The alternating pairing does not detect algebraicity either way: the algebraic class `β`
is invisible to its own detector `B β` on the whole bank (`B β β = 0`). -/
theorem pairing_self_zero : B β β = 0 := by
  simp only [B_apply, beta_def, vec_zero, vec_one]
  ring

theorem algebraic_invisible : ∀ Z ∈ A, B β Z = 0 := by
  intro Z hZ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hZ
  rw [← hc, map_smul, pairing_self_zero, smul_zero]

/-- (b) `α` is not algebraic: every multiple of `β` has first coordinate `0`, but `α 0 = 1`. -/
theorem alpha_not_algebraic : α ∉ A := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have h0 : (0 : ℚ) = (1 : ℚ) := by
    rw [← alpha_zero, ← hc, Pi.smul_apply, beta_zero, smul_eq_mul, mul_zero]
  exact zero_ne_one h0

theorem beta_mem : β ∈ A := Submodule.subset_span (Set.mem_singleton β)

/-- (c) Pairing visibility holds for `α` (the detector `B α` reads the algebraic cycle), yet
`α` is not algebraic: pairing visibility is strictly weaker than algebraicity. -/
theorem pairing_visibility_is_weaker : (∃ Z ∈ A, B α Z ≠ 0) ∧ α ∉ A := by
  refine' ⟨⟨β, beta_mem, ?_⟩, alpha_not_algebraic⟩
  rw [pairing_sees]
  exact one_ne_zero

/-- (d) An independent detector `q = proj₀` reads `α` and is blind on the whole bank. -/
theorem proj_reads_alpha : (LinearMap.proj 0 : F →ₗ[ℚ] ℚ) α ≠ 0 := by
  rw [LinearMap.proj_apply, alpha_zero]
  exact one_ne_zero

theorem proj_blind {Z : F} (hZ : Z ∈ A) : (LinearMap.proj 0 : F →ₗ[ℚ] ℚ) Z = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hZ
  rw [← hc, LinearMap.proj_apply, Pi.smul_apply, beta_zero, smul_eq_mul, mul_zero]

theorem independent_detector_blind :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ Z ∈ A, q Z = 0 :=
  ⟨LinearMap.proj 0, proj_reads_alpha, fun Z hZ => proj_blind hZ⟩

/-- (e) Conclusion: the pairing hit (c) for `α`'s own detector does not meet the acceptance
target at `α` (through `cl` this is the BRIEF-F1 shape, since `cl Z = Z`). -/
theorem pairing_hit_does_not_pay :
    ¬ (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z ∈ A, q Z ≠ 0) := by
  intro h
  obtain ⟨Z, hZ, hq⟩ := h (LinearMap.proj 0 : F →ₗ[ℚ] ℚ) proj_reads_alpha
  rw [proj_blind hZ] at hq
  exact hq rfl

/-- Push side.  For ANY detector `q` the transported reading is `q ∘ π` (W15 `reading_transport`,
`GLMProposed/GLMS37W15.lean:21`).  The trace detector is `q = B α`: its transported reading is
the pairing of `α` with the pushed class — a pairing with `α` again, never an independent `q`. -/
theorem pushed_pairing (π : F →ₗ[ℚ] F) (Z : F) : B α (π Z) = ((B α).comp π) Z := rfl

/-- Even allowing every push `π`, a pairing hit never yields the acceptance target at `α`. -/
theorem pushed_pairing_hit_does_not_pay :
    ¬ (∀ π : F →ₗ[ℚ] F, (∃ Z ∈ A, B α (π Z) ≠ 0) →
        ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z ∈ A, q (π Z) ≠ 0) := by
  intro h
  have hex : ∃ Z ∈ A, B α (LinearMap.id Z) ≠ 0 := pairing_visibility_is_weaker.1
  exact pairing_hit_does_not_pay (h LinearMap.id hex)

#print axioms B_apply
#print axioms vec_zero
#print axioms vec_one
#print axioms beta_def
#print axioms alpha_def
#print axioms cl_apply
#print axioms beta_zero
#print axioms alpha_zero
#print axioms pairing_sees
#print axioms pairing_self_zero
#print axioms algebraic_invisible
#print axioms alpha_not_algebraic
#print axioms beta_mem
#print axioms pairing_visibility_is_weaker
#print axioms proj_reads_alpha
#print axioms proj_blind
#print axioms independent_detector_blind
#print axioms pairing_hit_does_not_pay
#print axioms pushed_pairing
#print axioms pushed_pairing_hit_does_not_pay

end GLMS37W16
