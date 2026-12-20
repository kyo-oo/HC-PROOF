import Mathlib
import GSTQuadricRing

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE SEGRE BATTLE RECEIPT (P3 of the C10 keystone — the m=1 normalization)

THE RECEIPT MODULE of the two-pair battle (blueprint §5,
`strike-drops/wave27/K/GSTSegreProbe.lean`:167-186, residue P3 at :23):  the
frozen split-quadric form at the Segre member `m = 1` IS the explicit
hyperbolic polynomial

  quadricForm 1 = X 0 * X 3 + X 1 * X 2  :  quadRing 1 = MvPolynomial (Fin 4) ℂ

(`quadRing` is an `abbrev`, GSTQuadricRing.lean:93-94 — `Fin (2*1+2)` reduces
to `Fin 4`), and the frozen form-set/ideal it generates are the explicit
singleton/span

  quadFormSet 1 = {X 0 * X 3 + X 1 * X 2}          (GSTQuadricRing.lean:122-123)
  quadIdeal  1 = Ideal.span {X 0 * X 3 + X 1 * X 2} (GSTQuadricRing.lean:136-137).

Every P1/P2 proof of the C10 keystone leans on this normalization:  the K5
probe's §5 chase (the constant cascade, the two-linears split, the no-squares
kill) reads coefficients of the EXPLICIT polynomial; the §4 UFD transfer
quotients by the EXPLICIT span.  The receipts are COMPUTED, never assumed:

  `quadricForm 1` unfolds to the two-term `Fin 2` sum (`Fin.sum_univ_two`),
  and the four index atoms — the two `Fin.castLE` legs, the two `Fin.mk`
  antidiagonal tails — are each `rfl`-defeq to the literal indices.  The
  corpus's own `quadCastLE_val`/`quadTail_val` atoms
  (GSTHyperbolicPrimality.lean:51-58) certify exactly these casts'
  `rfl`-honesty.  The receipts' proof arguments are ABSTRACT (`∀ h, …`):  the
  definition's own elaborated `by omega` proofs are matched by UNIFICATION,
  never by proof-term comparison (the corpus's own recorded landmine —
  "rw's keyed matching chokes on proof-arg mismatches", GSTHyperbolicPrimality
  header :48-50).

Statements are frozen verbatim against the repo definitions
(`GSTQuadricRing.lean`:  `quadRing` :93-94, `quadricForm` :101-104,
`quadFormSet` :122-123, `quadIdeal` :136-137, `quadQuotient` abbrev
:155-156).  No new definitions; no statements changed; receipts only; the
definition order is preserved (the `i = 0` term is `X 0 * X 3`, the `i = 1`
term is `X 1 * X 2` — receipt order = definition order).

POSTURE: DRAFT-NOT-COMPILED (corpus convention).  No Lean toolchain exists in
this sandbox (CI owns compilation).  Zero sorry/admit/axiom/native_decide; not
registered in any lakefile (rc2-safe); zero repo writes, zero git, zero lake.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

namespace GSTQuadricRing

open MvPolynomial

/-! ## §1 The element receipt (P3, the battle receipt) -/

/-- **P3 — THE BATTLE RECEIPT.**  The frozen split-quadric form at the Segre
member `m = 1` is the explicit polynomial `X₀*X₃ + X₁*X₂` in
`quadRing 1 = MvPolynomial (Fin 4) ℂ`.  Computed by expansion at the frozen
definition:  `unfold quadricForm`, the `Fin 2` sum through `Fin.sum_univ_two`
(the corpus's own two-sum idiom, e.g. GSTQuadricSupplyDischarge.lean:93), then
four `rfl` index atoms — the cast legs carry the abstract-`h` pattern (the
`quadCastLE_val` idiom, GSTHyperbolicPrimality.lean:51-52), the antidiagonal
tails the `Fin.mk` analogue (`quadTail_val`, :56-58) — and the final rewrite
chain closes on the syntactic identity. -/
theorem quadricForm_one :
    quadricForm 1 = (X 0 * X 3 + X 1 * X 2 : quadRing 1) := by
  unfold quadricForm
  rw [Fin.sum_univ_two]
  have e0 : ∀ h : (1 : ℕ) + 1 ≤ 2 * 1 + 2,
      ((0 : Fin 2).castLE h : Fin (2 * 1 + 2)) = (0 : Fin (2 * 1 + 2)) := by
    intro h
    rfl
  have e1 : ∀ h : (1 : ℕ) + 1 ≤ 2 * 1 + 2,
      ((1 : Fin 2).castLE h : Fin (2 * 1 + 2)) = (1 : Fin (2 * 1 + 2)) := by
    intro h
    rfl
  have e2 : ∀ h : (2 * 1 + 1 - ((0 : Fin 2) : ℕ)) < 2 * 1 + 2,
      (Fin.mk (2 * 1 + 1 - ((0 : Fin 2) : ℕ)) h : Fin (2 * 1 + 2)) =
        (3 : Fin (2 * 1 + 2)) := by
    intro h
    rfl
  have e3 : ∀ h : (2 * 1 + 1 - ((1 : Fin 2) : ℕ)) < 2 * 1 + 2,
      (Fin.mk (2 * 1 + 1 - ((1 : Fin 2) : ℕ)) h : Fin (2 * 1 + 2)) =
        (2 : Fin (2 * 1 + 2)) := by
    intro h
    rfl
  rw [e0 _, e2 _, e1 _, e3 _]

/-! ## §2 The form-set receipt (against the frozen `quadFormSet`, :122-123) -/

/-- **THE FROZEN FORM-SET AT THE SEGRE MEMBER** — `quadFormSet 1` (the span
discipline's singleton carrier, the set the ideal construction reads) is the
explicit singleton of the battle polynomial.  Pure glue:  the singleton
unfold plus the §1 receipt. -/
theorem quadFormSet_one :
    quadFormSet 1 = {X 0 * X 3 + X 1 * X 2} := by
  unfold quadFormSet
  rw [quadricForm_one]

/-! ## §3 The ideal receipt (the P2 consumer's span) -/

/-- **THE FROZEN IDEAL AT THE SEGRE MEMBER** — the split-quadric ideal at
`m = 1` is the span of the explicit battle polynomial:  the P2 row's domain
`quadQuotient 1 = quadRing 1 ⧸ quadIdeal 1` (abbrev, :155-156) rides exactly
this span — the K5 probe's §2-§3 receipts quotient by `A ⧸ span {f}`; this
receipt names the `f`.  Pure glue:  the ideal unfold (the corpus's own
`rw [quadIdeal, …]` idiom, GSTQuadricKeptVariable.lean:175) plus the §2
receipt. -/
theorem quadIdeal_one :
    quadIdeal 1 = Ideal.span {X 0 * X 3 + X 1 * X 2} := by
  rw [quadIdeal, quadFormSet_one]

/-! ## §4 Receipts -/

#check GSTQuadricRing.quadricForm_one
#check GSTQuadricRing.quadFormSet_one
#check GSTQuadricRing.quadIdeal_one

#print axioms GSTQuadricRing.quadricForm_one
#print axioms GSTQuadricRing.quadFormSet_one
#print axioms GSTQuadricRing.quadIdeal_one

end GSTQuadricRing

end -- noncomputable section

/-! ## DRAFT STATUS

P3 minted against the frozen `GSTQuadricRing` definitions (the strike-125
quadric-ring module, CI lane `gst-quadric-ring.yml`):  the receipts are pure
kernel computations — `Fin.sum_univ_two` plus four `rfl` index atoms — zero
Mathlib coefficient machinery, zero new definitions, zero hypothesis imports.
Consumers:  K01/K02/K03 (P1's two-pair battle reads the explicit polynomial's
coefficients), K05 (P2's UFD transfer quotients by the explicit span), K07
(the discharge module's m=1 row respells through the receipt), K12/D02
(the audit rows check the frozen statement against GSTQuadricRing.lean:101-104).

Registration posture (next round, only after CI compiles):  a fresh ROOT
importing {Mathlib, GSTQuadricRing} — an acyclic leaf above `GSTQuadricRingLib`
(lakefile.toml:1861-1863); never a lane entry; never importing the probe
(the K5 probe carries P1's hypothesis-rows, a different module's war).
CI compiles BEFORE any registration; repo law: no local Lean, no lake.
-/
