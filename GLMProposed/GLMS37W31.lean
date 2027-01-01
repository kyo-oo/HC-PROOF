/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W31)
GLMS37W31.lean — the trace-transport law behind Boss's task D.31 (abstract form).
Self-contained (`import Mathlib` only, v4.33.0-rc2); written WITHOUT a Lean toolchain, so never
compiled. No placeholders, no decision procedures, no new assumption.

Geometric reading (DOT, `research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md` §5,
"Horizontal primitive variation"): a proper generically finite `π : Ȳ → X` of degree `deg ≠ 0`,
a detector `q : H^{2p}(X) → ℚ`, and a class `π*α` supported on SNC divisors `D_i`, i.e.
`π*α = ∑ i, i_{i*} (β i)` with `β i` a class on `D_i`.  Abstractly: `E F` are ℚ-vector spaces,
`π : E →ₗ[ℚ] F` is the linear pushforward (Gysin maps of the divisors followed by the trace),
`q : F →ₗ[ℚ] ℚ` is a detector, `s` is a finite index set, `β : ι → E` are the restrictions to the
divisors, and the total class is `∑ i ∈ s, β i`.

* `nonzero_pairing_gives_nonzero_component` (a): a nonzero total class has a nonzero component.
* `read_push_needs_read_component` (b): a nonzero READ of the pushed total class is witnessed by
  at least one read component (linearity, `map_sum`).  One-sided; this is the direction the
  route needs.
* `transport_lower_grade_source_is_false`, `not_transport_lower_grade_source` (c): the converse
  of (b) is FALSE.  Witness `s = {0, 1}`, `β 0 = v`, `β 1 = -v` with `v` read: the premise holds
  at `i = 0`, the total read is `0` (cancellation).
* `single_read_component` (c'): if `i₀` is read and every other component is unread, the total
  pushforward IS read (`Finset.sum_eq_single`).
* `trace_multiplies`, `deg_transport`, `deg_transport_ne_zero_iff` (d): the trace multiplies the
  read by `deg`; for `deg ≠ 0` visibility transports both ways (`mul_ne_zero`, `mul_eq_zero`).
-/

import Mathlib

namespace GLMS37W31

variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
variable {ι : Type*} [DecidableEq ι]

/-- Linear pushforward: on the geometry, the Gysin maps of the divisors followed by the trace. -/
variable (π : E →ₗ[ℚ] F)

/-- Detector: a linear read of the pushed class on the original space. -/
variable (q : F →ₗ[ℚ] ℚ)

/-- The components: restrictions of the class to the divisors `D_i`, `i ∈ s`. -/
variable (s : Finset ι) (β : ι → E)

/-- (a) A nonzero total class has at least one nonzero component. -/
theorem nonzero_pairing_gives_nonzero_component
    (h : ∑ i ∈ s, β i ≠ 0) : ∃ i ∈ s, β i ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact h (Finset.sum_eq_zero hcon)

/-- (b) ONE-SIDED TRANSPORT.  If the pushforward of the total class is read by `q`, at least one
component has a read pushforward. -/
theorem read_push_needs_read_component
    (h : q (π (∑ i ∈ s, β i)) ≠ 0) : ∃ i ∈ s, q (π (β i)) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply h
  simp only [map_sum]
  exact Finset.sum_eq_zero hcon

/-- (c) The naive law "a read lower-grade source forces a read total" is FALSE.  Witness
`s = {0, 1}`, `β 0 = v`, `β 1 = -v` with `v` read: the premise
`∃ i ∈ s, ∃ w, β i = (1 : ℚ) • w ∧ q (π w) ≠ 0` holds at `i = 0`, yet the total read is `0`. -/
theorem transport_lower_grade_source_is_false
    (v : E) (hv : q (π v) ≠ 0) :
    (∃ i ∈ ({0, 1} : Finset ℕ), ∃ w : E,
        (fun i => if i = 0 then v else -v) i = (1 : ℚ) • w ∧ q (π w) ≠ 0) ∧
      q (π (∑ i ∈ ({0, 1} : Finset ℕ), (fun i => if i = 0 then v else -v) i)) = 0 := by
  have hsum : ∑ i ∈ ({0, 1} : Finset ℕ), (fun i => if i = 0 then v else -v) i = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
  refine' ⟨⟨0, by decide, v, ?_, hv⟩, ?_⟩
  · simp
  · rw [hsum]
    simp

/-- (c) Restated: as soon as some vector is read, the implication
`(∃ i ∈ s, ∃ v, β i = c • v ∧ q (π v) ≠ 0) → q (π (∑ i ∈ s, β i)) ≠ 0` fails. -/
theorem not_transport_lower_grade_source
    (hv : ∃ v : E, q (π v) ≠ 0) :
    ¬ ∀ (s : Finset ℕ) (β : ℕ → E) (c : ℚ),
        (∃ i ∈ s, ∃ v, β i = c • v ∧ q (π v) ≠ 0) → q (π (∑ i ∈ s, β i)) ≠ 0 := by
  obtain ⟨v, hv⟩ := hv
  intro himp
  obtain ⟨⟨i, hi, w, hw, hwr⟩, hzero⟩ := transport_lower_grade_source_is_false π q v hv
  apply hzero
  exact himp {0, 1} (fun i => if i = 0 then v else -v) 1 ⟨i, hi, w, hw, hwr⟩

/-- (c') SUFFICIENT CONVERSE.  If `i₀ ∈ s` is read and every other component of `s` is unread,
the pushed total class is read. -/
theorem single_read_component {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hothers : ∀ i ∈ s, i ≠ i₀ → q (π (β i)) = 0)
    (hself : q (π (β i₀)) ≠ 0) :
    q (π (∑ i ∈ s, β i)) ≠ 0 := by
  have hsingle : ∑ i ∈ s, q (π (β i)) = q (π (β i₀)) :=
    Finset.sum_eq_single i₀ (fun b hb hba => hothers b hb hba) (fun habs => absurd hi₀ habs)
  simp only [map_sum]
  rw [hsingle]
  exact hself

/-- (d) The trace multiplies a scalar: `q (π (d • v)) = d * q (π v)`. -/
theorem trace_multiplies (d : ℚ) (v : E) :
    q (π ((d : ℚ) • v)) = d * q (π v) := by
  simp only [map_smul, smul_eq_mul]

/-- (d) The degree statement: if the class `b` is `deg` times `v`, its read is `deg` times the
read of `v` (projection formula `π_* π^* α = deg • α`). -/
theorem deg_transport (deg : ℚ) {b v : E} (h : b = (deg : ℚ) • v) :
    q (π b) = deg * q (π v) := by
  rw [h, trace_multiplies π q deg v]

/-- (d) For `deg ≠ 0` the trace transports visibility BOTH ways. -/
theorem deg_transport_ne_zero_iff (deg : ℚ) (hdeg : deg ≠ 0) {b v : E}
    (h : b = (deg : ℚ) • v) :
    q (π b) ≠ 0 ↔ q (π v) ≠ 0 := by
  rw [deg_transport π q deg h]
  constructor
  · intro hread hvzero
    exact hread (mul_eq_zero.mpr (Or.inr hvzero))
  · exact fun hv => mul_ne_zero hdeg hv

#print axioms nonzero_pairing_gives_nonzero_component
#print axioms read_push_needs_read_component
#print axioms transport_lower_grade_source_is_false
#print axioms not_transport_lower_grade_source
#print axioms single_read_component
#print axioms trace_multiplies
#print axioms deg_transport
#print axioms deg_transport_ne_zero_iff

end GLMS37W31
