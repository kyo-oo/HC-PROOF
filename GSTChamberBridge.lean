/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# THE CHAMBER BRIDGE — factorization schema behind the chamber rank inequality

R4-D-1r.  `GSTChamberRankInequality` proves the chamber rank bound
`rank Ω_J ≤ N_ch · ρ_max` from the chamber charge map
`Omega m B := B.comp (sumMap m)` (GSTChamberRankInequality.lean:22) and the
general spanning-family lemma.  What that module does NOT name is the
*shape* of the geometric identification the audit demands: that the true
(geometric) map be the composite of a compression with a charge.  This
module isolates that shape as an abstract algebraic schema, so the audit
obligation becomes the single named instance below.

## The identification demanded by the audit (comment-block, per task)

The geometric identification demanded by the audit IS the instance of
`ChamberFactorization` at (actual Bockstein, chamber compression,
compressed charge):  `β` = the actual (geometric) Bockstein map,
`compress` = the chamber compression, and `charge` = the compressed
charge — intended as the chamber charge (obstruction) map
`Omega m B := B.comp (sumMap m)` of `GSTChamberRankInequality.lean:22`
(the ONLY address of the coupling in the fold is the charge term
`B (∑ i, w i)`, a function of the total packet charge alone).

The corpus's `GSTChamberIdentification` proves the carry-law REPLACEMENT
(`carry_eq_chamber_coupling`: a geometric support carry satisfying the
corpus's integral carry law is identified with the chamber fold law's
coupling) — it does NOT discharge the composite.  The factorization
itself (the instance of `ChamberFactorization` at the triple above)
therefore remains THE NAMED INPUT; once given, the range transfer
`range_le_range_of_factorization` places the Bockstein range inside the
charge range, which is exactly the per-chamber rank bookkeeping
(`Omega_rank_le`, `chamber_rank_bound`) of `GSTChamberRankInequality`.

Abstract algebra only; Mathlib names grep-verified against
/tmp/mathlib-rc2/full (`AddMonoidHom.range` / `AddMonoidHom.mem_range`:
`Mathlib/Algebra/Group/Subgroup/Ker.lean:67,79`, the latter `@[simp]`,
proof `Iff.rfl`).  NO `sorry`, no new axioms, no kernel-bridging tactics.
-/

import Mathlib

/-- **The chamber factorization schema.**  A map `β` (the geometric map
being identified, e.g. the actual Bockstein) factors as the chamber
compression `compress` followed by the compressed charge `charge`:
`β a = charge (compress a)` for every `a`.  This is a Prop-structure
(one field) so that the audit's geometric obligation is the single named
instance of it at (actual Bockstein, chamber compression, compressed
charge). -/
structure ChamberFactorization {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (β : A →+ B) (compress : A →+ C) (charge : C →+ B) : Prop where
  /-- The factorization law: `β` is `charge ∘ compress` on the nose. -/
  factor : ∀ a, β a = charge (compress a)

/-- Range transfer along a chamber factorization: if `β = charge ∘ compress`
pointwise, then the range of `β` is contained in the range of the charge.
This is the abstract spine of `Omega_rank_le` / `chamber_rank_bound` in
`GSTChamberRankInequality`: the per-chamber rank of the identified map is
bounded by the rank of the charge through which it factors. -/
theorem range_le_range_of_factorization {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {β : A →+ B} {compress : A →+ C} {charge : C →+ B}
    (h : ChamberFactorization β compress charge) :
    AddMonoidHom.range β ≤ AddMonoidHom.range charge := by
  intro y hy
  rw [AddMonoidHom.mem_range] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [h.factor a]
  exact AddMonoidHom.mem_range.mpr ⟨compress a, rfl⟩

/-- The schema is nothing but its pointwise law: being a chamber
factorization is literally the statement `∀ a, β a = charge (compress a)`.
(`ChamberFactorization` is a single-field structure, so this holds by
`Iff.rfl` up to the constructor.) -/
theorem factorization_iff_pointwise {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {β : A →+ B} {compress : A →+ C} {charge : C →+ B} :
    ChamberFactorization β compress charge ↔ ∀ a, β a = charge (compress a) := by
  constructor
  · exact fun h => h.factor
  · exact fun hf => ⟨hf⟩
