/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W20)
GLMS37W20.lean — THE RADICAL CASE of the pairing-probe strategy.
Boss's task C.20: "Identify the radical case and construct a separate probe or exact obstruction."
DOT's caveat (research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md, §1, last paragraph):
"Without this, genuine algebraic pairing radical may exist; no claim complementary probe for
arbitrary u."

Self-contained: `import Mathlib` only (Mathlib v4.33.0-rc2), no repository import. Never compiled
(no Lean toolchain in this sandbox). Label: ABSTRACT-LEAN-UNCHECKED; no placeholders, no new axiom.

Abstract content. `F` is a ℚ-vector space (the rational cohomology of one chart), `B` is a
curried bilinear form `F →ₗ[ℚ] F →ₗ[ℚ] ℚ` (the genuine pairing, e.g. the cup product) and
`u : F` is the trapped target class.
(a) `probe_iff_not_radical` — EXACT delimitation of the pairing-probe strategy: a pairing probe
    for `u` (some `v` with `B u v ≠ 0`) exists iff `u` is NOT in the (left) radical of `B`.
(b) `radical_witness` — an exact obstructed world: `F := Fin 2 → ℚ`, `B x y = x 0 * y 0`,
    `u = ![0, 1]` is nonzero and in the radical (NO pairing probe for `u`), yet `q = proj 1`
    has `q u ≠ 0`.
(c) `pairing_detectors_vanish_on_radical` — every detector `x ↦ B x w` with allowed partner `w`
    vanishes on `u` as soon as `B u w = 0` for all allowed `w`.
(d) a docstring remark on the separate detector (no theorem).
Every Mathlib identifier written below is attested by grep in a CI-compiled owner file
(see research/glm/session-037/W20-radical-case.md).
-/

import Mathlib

namespace GLMS37W20

/-! ### (a), (c): the general delimitation -/

section General

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- The (left) radical of a curried bilinear form `B`: `u` pairs to zero with EVERY `v`. -/
def InRadical (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (u : F) : Prop := ∀ v, B u v = 0

/-- (a) EXACT DELIMITATION of the pairing-probe strategy. A *pairing probe* for `u` is a class
`v` with `B u v ≠ 0`; one exists iff `u` is outside the radical of the genuine pairing, so the
strategy "read `u` through a detector `x ↦ B x v`" fails on exactly the radical. -/
theorem probe_iff_not_radical (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (u : F) :
    (∃ v, B u v ≠ 0) ↔ ¬ InRadical B u := by
  constructor
  · rintro ⟨v, hv⟩ h
    exact hv (h v)
  · intro h
    by_contra hc
    apply h
    intro v
    by_contra hv
    exact hc ⟨v, hv⟩

/-- Reformulation: `u` is in the radical iff NO pairing probe exists for `u`. -/
theorem radical_iff_no_probe (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (u : F) :
    InRadical B u ↔ ¬ ∃ v, B u v ≠ 0 := by
  constructor
  · rintro h ⟨v, hv⟩
    exact hv (h v)
  · intro h v
    by_contra hv
    exact h ⟨v, hv⟩

/-- A radical class pairs to zero with every `w` (the definition, spelled out for use). -/
theorem radical_pair_zero (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) {u : F} (hu : InRadical B u) (w : F) :
    B u w = 0 := hu w

/-- The curried section `x ↦ B x w` of the form, as a linear detector (partner `w`). -/
def pairSection (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (w : F) : F →ₗ[ℚ] ℚ where
  toFun x := B x w
  map_add' x y := by simp only [map_add, LinearMap.add_apply]
  map_smul' c x := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem pairSection_apply (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (w x : F) : pairSection B w x = B x w := rfl

/-- (c) `S` = the ALLOWED pairing partners (all classes, or only the actual cycle classes). If
`B u w = 0` for every allowed `w`, every detector `x ↦ B x w` with `w` allowed vanishes at `u`. -/
theorem pairing_detectors_vanish_on_radical (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (u : F) (S : Set F)
    (hS : ∀ w ∈ S, B u w = 0) {q : F →ₗ[ℚ] ℚ}
    (hq : q ∈ {r : F →ₗ[ℚ] ℚ | ∃ w ∈ S, ∀ x, r x = B x w}) : q u = 0 := by
  obtain ⟨w, hwS, hw⟩ := hq
  rw [hw u]
  exact hS w hwS

/-- (c, all classes allowed) On the radical of `B`, every detector `x ↦ B x w` vanishes. -/
theorem pairing_detectors_vanish (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (u : F) (hu : InRadical B u)
    {q : F →ₗ[ℚ] ℚ} (hq : q ∈ {r : F →ₗ[ℚ] ℚ | ∃ w : F, ∀ x, r x = B x w}) : q u = 0 := by
  obtain ⟨w, hw⟩ := hq
  exact pairing_detectors_vanish_on_radical B u Set.univ (fun v _ => hu v) (q := q)
    ⟨w, Set.mem_univ w, hw⟩

end General

/-! ### (b), (d): the exact obstructed world `F := Fin 2 → ℚ` -/

section Witness

/-- The zeroth coordinate functional (Mathlib's `LinearMap.proj 0`), read as a scalar. -/
theorem proj_zero_apply (z : Fin 2 → ℚ) :
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) z = z 0 := rfl

/-- The degenerate diagonal form `B x y = x 0 * y 0`: it drops the second coordinate. -/
def B : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := x 0 • (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
  map_add' x y := by
    refine LinearMap.ext (fun z => ?_)
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Pi.add_apply, proj_zero_apply, smul_add]
  map_smul' c x := by
    refine LinearMap.ext (fun z => ?_)
    simp only [LinearMap.smul_apply, Pi.smul_apply, proj_zero_apply, RingHom.id_apply,
      smul_eq_mul, mul_assoc]

theorem B_apply (x y : Fin 2 → ℚ) : B x y = x 0 * y 0 := by
  show (x 0 • (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)) y = x 0 * y 0
  rw [LinearMap.smul_apply, proj_zero_apply, smul_eq_mul]

/-- The radical of `B` is EXACTLY the second coordinate axis: `x` is radical iff `x 0 = 0`. -/
theorem radical_iff (x : Fin 2 → ℚ) : InRadical B x ↔ x 0 = 0 := by
  constructor
  · intro h
    have h1 := h (![1, 0] : Fin 2 → ℚ)
    rw [B_apply] at h1
    simp only [Matrix.cons_val_zero, mul_one] at h1
    exact h1
  · intro h v
    rw [B_apply, h]
    exact zero_mul (v 0)

/-- The trapped target class of the obstructed world: nonzero, but invisible to the pairing. -/
def u : Fin 2 → ℚ := ![0, 1]

/-- (d) THE SEPARATE DETECTOR — a remark only, no theorem. `q` reads `u`: `q u = 1 ≠ 0`. By
linear separation such a detector exists for EVERY nonzero `u` (extend `u` to a basis, take the
dual functional). But `q` is NOT a pairing with an actual class (not of the form `x ↦ B x w`),
so it is NOT a licensed geometric detector unless realised as a reading of the algebraic
geometry (a cup product with an actual cycle class); the radical is exactly where the pairing
strategy dies. -/
def q : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (1 : Fin 2)

theorem u_zero : u 0 = 0 := by simp only [u, Matrix.cons_val_zero]
theorem u_one : u 1 = 1 := by simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]

theorem u_ne_zero : u ≠ 0 := by
  intro h
  have h1 : u 1 = (0 : Fin 2 → ℚ) 1 := congrFun h 1
  rw [u_one, Pi.zero_apply] at h1
  exact one_ne_zero h1

theorem radical_u : InRadical B u := by
  intro v
  rw [B_apply, u_zero]
  exact zero_mul (v 0)

/-- (b) The exact obstructed world: a NONZERO class in the radical of the genuine pairing. -/
theorem radical_witness : u ≠ 0 ∧ InRadical B u :=
  ⟨u_ne_zero, radical_u⟩
theorem q_apply (z : Fin 2 → ℚ) : q z = z 1 := rfl

theorem q_u_ne_zero : q u ≠ 0 := by
  rw [q_apply, u_one]
  exact one_ne_zero

/-- (b) CONCLUSION: `u` is nonzero and radical, so NO pairing probe exists and no detector
`x ↦ B x w` reads `u`; yet the separate coordinate detector `q` reads `u`. -/
theorem radical_has_pairing_blindness_but_separate_detector :
    u ≠ 0 ∧ InRadical B u ∧ ¬ (∃ v, B u v ≠ 0) ∧ q u ≠ 0 ∧
      q ∉ {r : (Fin 2 → ℚ) →ₗ[ℚ] ℚ | ∃ w : Fin 2 → ℚ, ∀ x, r x = B x w} :=
  ⟨u_ne_zero, radical_u, (radical_iff_no_probe B u).mp radical_u, q_u_ne_zero,
    fun hq => q_u_ne_zero (pairing_detectors_vanish B u radical_u hq)⟩

end Witness

#print axioms probe_iff_not_radical
#print axioms radical_iff_no_probe
#print axioms radical_pair_zero
#print axioms pairSection_apply
#print axioms pairing_detectors_vanish_on_radical
#print axioms pairing_detectors_vanish
#print axioms proj_zero_apply
#print axioms B_apply
#print axioms radical_iff
#print axioms u_zero
#print axioms u_one
#print axioms u_ne_zero
#print axioms radical_u
#print axioms radical_witness
#print axioms q_apply
#print axioms q_u_ne_zero
#print axioms radical_has_pairing_blindness_but_separate_detector

end GLMS37W20
