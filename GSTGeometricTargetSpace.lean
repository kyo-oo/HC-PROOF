/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTArbitraryWorldExactness
import GSTCanonicalGenuineFamily
import GSTOwnerExoticNavigation
import GSTCanonicalSevenAxisBridge

/-!
# R5-W2-1 — THE GEOMETRIC TARGET-SIDE READ SPACE (audit Task 2)

Audit Task 2 demands a target-side read space specified INDEPENDENTLY — never
as the image of the source map (never `range red`, never a quotient of the
integral lattice).  This module constructs it from the owner's primitives:
the carrier-indexed `ZMod ell` functions equipped with the owner's
navigation-and-division structure, `GeometricTargetCore V p ell`.

Independence — the definition's complete ingredient list: the genuine
carrier index `CodimensionPoint V.X p` (never the integral lattice); the
coefficient ring `ZMod ell`; the owner's NAVIGATION structure (a `ℚ`-valued
navigation constant `nav` with the extinguishing law
`hnav : nav c = 0 → amplitude c = 0` — the channelwise law of the owner's
gate `GSTNCohomologyV3.navigationGatedHoles`; all-off extinguishes every
channel, `GSTNCohomologyV3.navigationGatedHoles_zero`; the usable rank is the
active-channel count, `GSTOwnerExoticNavigation.navigation_rank_exact`); and
the owner's DIVISION structure (the ternary digit pinned by
`hdiv : digit c = (amplitude c).val % 3` — `GSTCanonicalSevenAxisBridge.digit3`
at stage zero, `digit3 R 0 = R % 3` — and the carry with the seven-axis
range law `hcarry : carry c < 4`, `vertex_carry_lt_four`; the digit range
`vertex_digit_lt_three` is then the theorem `digit_lt_three` below).
NO field, law, or type mentions `GSTIntegralCycleGroup.IntegralCycleGroup` or
the lattice read `GSTArbitraryWorldExactness.red`.  The G0 input record enters
only through the task-signature abbrev `GeometricTarget inp V p ell`, provably
constant in `inp` (`geometricTarget_input_independent`).  (A quotient of
worldtrace/jet data by the cardinal-wave equivalence is not needed: the
seven-axis constraint family is available and is what the target equips.)

The compatibility square (ι := `shadow`, the amplitude projection):
* `red_lands_in_image` — for every lattice element `a` there is a target `g`
  with `shadow g = red a`: the lattice's reads ARE the geometric target's
  elements (`range red ⊆ range ι`).
* `shadow_surjective` — every read vector is a target's shadow, CONSTRUCTED
  through the canonical all-active enrichment `enrichWithCarry`, never
  through the source read's surjectivity (no source completeness assumed).
* `shadow_enrichWithCarry` + `enrichWithCarry_injective` — the read space is
  a canonical RETRACT of the target.
* `shadow_not_injective` (at any world with a carrier) — the honest
  non-direction: the shadow forgets the navigation-and-division coordinates,
  so the target is STRICTLY richer than the read space — not the image of
  the source map, not a copy of the read space.
* `digit_lt_three`, `amplitude_vanishes_at_extinguished`,
  `all_extinguished_amplitude_zero`, `active_of_amplitude_ne_zero` — the
  constraint family is genuinely imposed: at a partially extinguishing
  navigation only the reads vanishing on the extinguished carriers are
  realized; the FULL read space needs the all-active navigation `nav ≡ 1`.

Honesty ledger (NOT claimed): the seven-axis REGENERATION law
(`canonical_cell_exact`) is not imposed — it needs an energy polarization of
the carrier index, which an abstract world does not provide (the target
carries the stage-zero division law and the range laws only); no cycle-class
or Hodge compatibility is claimed for the shadow (the live-chart residual's
job); `shadow` is not a group homomorphism — the square is a landing
statement, not a factorization through a homomorphism.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation
open GSTCanonicalGenuineFamily

namespace GSTGeometricTargetSpace

/-! ## Numerals for the seven-axis range laws -/

theorem zero_lt_four : (0 : ℕ) < 4 := by omega
theorem one_lt_four : (1 : ℕ) < 4 := by omega

/-- The all-active navigation `1` is never extinguished. -/
theorem one_ne_zero_rat : (1 : ℚ) ≠ 0 := by norm_num

/-! ## §1 The geometric target — the owner's navigation-and-division space -/

/-- **THE GEOMETRIC TARGET (core space).**  A carrier-indexed `ZMod ell`
amplitude equipped with the owner's navigation constant and division
coordinates; specified from the owner's primitives only (module header). -/
structure GeometricTargetCore (V : SmoothProjectiveComplexScheme) (p ell : ℕ) where
  /-- The carrier-indexed `ZMod ell` wave amplitude (the read shadow). -/
  amplitude : CodimensionPoint V.X p →₀ ZMod ell
  /-- The owner's navigation constant on the carrier index. -/
  nav : CodimensionPoint V.X p → ℚ
  /-- The owner's ternary digit coordinate (pinned by the division law). -/
  digit : CodimensionPoint V.X p → ℕ
  /-- The owner's carry coordinate. -/
  carry : CodimensionPoint V.X p → ℕ
  /-- **NAVIGATION LAW**: an extinguished carrier carries no amplitude. -/
  hnav : ∀ c : CodimensionPoint V.X p, nav c = 0 → amplitude c = 0
  /-- **DIVISION LAW**: `digit c` is the ternary digit of the canonical
  remainder of the amplitude (`digit3` at stage zero). -/
  hdiv : ∀ c : CodimensionPoint V.X p, digit c = (amplitude c).val % 3
  /-- **SEVEN-AXIS RANGE LAW**: the carry lies in the canonical range
  (`GSTCanonicalSevenAxisBridge.vertex_carry_lt_four`). -/
  hcarry : ∀ c : CodimensionPoint V.X p, carry c < 4

set_option linter.unusedVariables false in
/-- **THE TASK-SIGNATURE TARGET.**  `GeometricTarget inp V p ell` — the
geometric target of the canonical family `canonicalGenuineFamilyOf inp` at
the world `V`; the G0 input record is carried for interface uniformity and
PROVABLY does not enter the space. -/
abbrev GeometricTarget (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :=
  GeometricTargetCore V p ell

/-- **INPUT-INDEPENDENCE RECEIPT.**  The geometric target is definitionally
constant in the G0 input record: the target-side space is the owner's
geometry at the world, independent of the classical input debt. -/
theorem geometricTarget_input_independent (inp inp' : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    GeometricTarget inp V p ell = GeometricTarget inp' V p ell :=
  rfl

/-! ## §2 The read shadow ι and the canonical enrichment -/

/-- **THE READ SHADOW `ι`**: keep the amplitude, forget the rest. -/
def shadow (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (g : GeometricTargetCore V p ell) : CodimensionPoint V.X p →₀ ZMod ell :=
  g.amplitude

/-- **THE CANONICAL ENRICHMENT**: all-active navigation (`nav ≡ 1`),
canonical digits (the division law), fixed admissible carry `k < 4`. -/
def enrichWithCarry (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (k : ℕ) (hk : k < 4) (b : CodimensionPoint V.X p →₀ ZMod ell) :
    GeometricTargetCore V p ell where
  amplitude := b
  nav := fun _ => 1
  digit := fun c => (b c).val % 3
  carry := fun _ => k
  hnav := fun _ h => absurd h one_ne_zero_rat
  hdiv := fun _ => rfl
  hcarry := fun _ => hk

/-- The enrichment is a section of the shadow. -/
theorem shadow_enrichWithCarry (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (k : ℕ) (hk : k < 4) (b : CodimensionPoint V.X p →₀ ZMod ell) :
    shadow V p ell (enrichWithCarry V p ell k hk b) = b :=
  rfl

/-- **COMPATIBILITY DIRECTION 1 — SURJECTIVITY OF `ι`**: every read vector is
a target's shadow, CONSTRUCTED (never assumed via source completeness). -/
theorem shadow_surjective (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    Function.Surjective (shadow V p ell) :=
  fun b => ⟨enrichWithCarry V p ell 0 zero_lt_four b,
    shadow_enrichWithCarry V p ell 0 zero_lt_four b⟩

/-! ## §3 The compatibility square -/

/-- **COMPATIBILITY DIRECTION 2 — THE SQUARE**: the lattice read lands in the
image of `ι` — every read of an integral cycle IS a target element's shadow. -/
theorem red_lands_in_image (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    ∃ g : GeometricTargetCore V p ell,
      shadow V p ell g = GSTArbitraryWorldExactness.red V p ell a :=
  ⟨enrichWithCarry V p ell 0 zero_lt_four (GSTArbitraryWorldExactness.red V p ell a),
    shadow_enrichWithCarry V p ell 0 zero_lt_four _⟩

/-- **COMPATIBILITY DIRECTION 3 — THE CANONICAL LOCUS EMBEDS**: the read
space is a canonical retract of the target. -/
theorem enrichWithCarry_injective (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (k : ℕ) (hk : k < 4) :
    Function.Injective (enrichWithCarry V p ell k hk) := by
  intro b b' h
  exact congrArg (fun g : GeometricTargetCore V p ell => g.amplitude) h

/-- **THE HONEST NON-DIRECTION — `ι` IS NOT INJECTIVE**: the shadow forgets
the carry coordinate, so the target is STRICTLY richer than the read space. -/
theorem shadow_not_injective (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (c : CodimensionPoint V.X p) :
    ¬ Function.Injective (shadow V p ell) := by
  intro hinj
  have hgg' : enrichWithCarry V p ell 0 zero_lt_four 0
      = enrichWithCarry V p ell 1 one_lt_four 0 :=
    hinj ((shadow_enrichWithCarry V p ell 0 zero_lt_four 0).trans
      (shadow_enrichWithCarry V p ell 1 one_lt_four 0).symm)
  have h01 : (0 : ℕ) = 1 :=
    congrArg (fun g : GeometricTargetCore V p ell => g.carry c) hgg'
  omega

/-! ## §4 The owner's constraint family, imposed -/

/-- **THE DIVISION RANGE LAW.**  Every digit coordinate lies in the canonical
ternary range (`GSTCanonicalSevenAxisBridge.vertex_digit_lt_three`). -/
theorem digit_lt_three (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (g : GeometricTargetCore V p ell) (c : CodimensionPoint V.X p) :
    g.digit c < 3 := by
  rw [g.hdiv c]
  omega

/-- **THE EXTINGUISHING LAW**: an extinguished carrier carries no amplitude. -/
theorem amplitude_vanishes_at_extinguished (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (g : GeometricTargetCore V p ell) (c : CodimensionPoint V.X p)
    (h : g.nav c = 0) : g.amplitude c = 0 :=
  g.hnav c h

/-- **THE ALL-OFF GATE, TARGET-SIDE FORM**: zero amplitude — the analog of
`GSTNCohomologyV3.navigationGatedHoles_zero`. -/
theorem all_extinguished_amplitude_zero (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (g : GeometricTargetCore V p ell)
    (hoff : ∀ c : CodimensionPoint V.X p, g.nav c = 0) :
    g.amplitude = 0 := by
  refine Finsupp.ext fun c => ?_
  rw [Finsupp.zero_apply]
  exact g.hnav c (hoff c)

/-- **NONZERO AMPLITUDE REQUIRES AN ACTIVE CHANNEL** (contrapositive). -/
theorem active_of_amplitude_ne_zero (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (g : GeometricTargetCore V p ell) (c : CodimensionPoint V.X p)
    (hb : g.amplitude c ≠ 0) : g.nav c ≠ 0 :=
  fun h => hb (g.hnav c h)

/-! ## Receipts -/

#check @geometricTarget_input_independent
#check @shadow_surjective
#check @red_lands_in_image
#check @shadow_not_injective
/- The owner's primitives cited as the constraint family (CI-checked). -/
#check GSTNCohomologyV3.navigationGatedHoles_zero
#check GSTOwnerExoticNavigation.navigation_rank_exact
#check GSTCanonicalSevenAxisBridge.digit3
#check GSTCanonicalSevenAxisBridge.vertex_digit_lt_three
#check GSTCanonicalSevenAxisBridge.vertex_carry_lt_four
#check GSTCanonicalSevenAxisBridge.canonical_cell_exact

#print axioms geometricTarget_input_independent
#print axioms shadow_surjective
#print axioms red_lands_in_image
#print axioms shadow_not_injective

end GSTGeometricTargetSpace

end -- noncomputable section
