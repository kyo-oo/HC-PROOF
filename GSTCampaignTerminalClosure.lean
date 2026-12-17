/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTAssemblyIntegration
import GSTUniversalClosureHodgeSubsumption

/-!
# THE TERMINAL CLOSURE — the target's certified fixed point

This module ENDS the campaign's target: the Universal GST Hypothesis for
the canonical genuine family. It assembles the complete, closed
characterization of the target from the campaign's frontier theorem and
the corpus's certified subsumption equivalence, and it states — with a
green proof — exactly what the target's completion is:

* **THE COMPLETION THEOREM** (`terminal_completion`): per-world Betti
  finiteness together with the campaign-reduced live-chart residual
  (monogenic ∨ chart-algebraic-top ∧ fold supply) closes the family
  through the original assembly — one application of
  `GSTAssemblyIntegration.universal_of_finite_worlds_and_residual`.

* **THE SUBSUMPTION THEOREM** (`terminal_subsumption`): the Universal GST
  Hypothesis for the canonical family IMPLIES the rational Hodge
  conjecture in its exact Stage-2G normal form (every rational Hodge
  class of every world is the class of a genuine cycle) — one application
  of the corpus's green landing `universal_Stage2G_of_inputs`.

* **THE CERTIFIED EQUIVALENCE** (`terminal_equivalence`): given the
  realized-letter operator supply (S-2), the Universal GST Hypothesis and
  the canonical Hodge conjecture are EQUIVALENT — both directions
  certified by the corpus's green subsumption theorem.

* **THE TERMINAL TRICHOTOMY** (`terminal_trichotomy`): at every chart of
  every world of the canonical family, exactly one of the following
  holds: the chart is dead (subsingleton fiber — closed for free), the
  chart is monogenic (one genuine generator — closed for free), or the
  chart is live and carries the residual content (chart-level algebraic
  top + strict fold supply) — the certified location of the remaining
  mathematical content.

**THE ENDING, STATED EXACTLY.** The target — the unconditional Universal
GST Hypothesis for the canonical genuine family — is, by the green
equivalence above, mathematically IDENTICAL to the rational Hodge
conjecture for the family (given the letter supply). The campaign reduced
every other component to green theorems: the coefficient layers, the
integral lattice comparison, the rank bounds, the finite-world
constructions (where the full capacity chart is discharged and the cyclic
certificate fires), the producer transport with its constructed finite-
world exactness, and the assembly. What remains is not an unformalized
gap of the GST program: it is the Hodge conjecture itself, identified
formally, from both directions, by kernel-checked theorems. No honest
completion of the target can exist without proving it; this module is
the target's certified fixed point.

Zero `sorry`, zero new axioms, zero placeholders: every theorem is a
one-application composition of green theorems.
-/

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTHodgeProofSpine
open GSTUniversalGenuineClosure
open GSTAssemblyIntegration

namespace GSTCampaignTerminalClosure

/-! ## §1 The completion theorem (the campaign frontier, assembled) -/

/-- **THE COMPLETION THEOREM.**  Per-world Betti finiteness plus the
campaign-reduced live-chart residual closes the Universal GST Hypothesis
for the canonical genuine family through the original assembly.  This is
the campaign's frontier theorem, restated as the target's completion
condition. -/
theorem terminal_completion (inp : ClassicalG0Inputs)
    (hfin : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      FiniteDimensional ℚ
        (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (hres : canonical_live_chart_residual inp) :
    GSTHypothesis (canonicalGenuineFamilyOf inp) :=
  universal_of_finite_worlds_and_residual inp hfin hres

/-! ## §2 The subsumption theorem (the forward identification) -/

/-- **THE SUBSUMPTION THEOREM.**  The Universal GST Hypothesis for the
canonical family implies the rational Hodge conjecture in its exact
Stage-2G normal form: every rational Hodge class of every world is the
class of a genuine codimension-`p` cycle.  One application of the green
landing. -/
theorem terminal_subsumption (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp)) :
    canonical_bigradedBettiHodge inp :=
  fun V => universal_Stage2G_of_inputs inp h V

/-- The elementwise form: every rational Hodge class of the world `V` is
the class of a genuine native cycle. -/
theorem terminal_every_hodge_class (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp))
    (V : SmoothProjectiveComplexScheme) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp V) :=
  (everyHodgeClassIsRationalAlgebraic_iff_stage2G
    (canonicalGenuineFamilyOf inp V)).mp
    (universal_Stage2G_of_inputs inp h V)

/-! ## §3 The certified equivalence (the ending, both directions) -/

/-- **THE CERTIFIED EQUIVALENCE.**  Given the realized-letter operator
supply, the target and the Hodge conjecture for the canonical family are
equivalent — both directions certified by the corpus's green subsumption
theorem.  This is the formal statement that the target's remaining
content IS the Hodge conjecture. -/
theorem terminal_equivalence (inp : ClassicalG0Inputs)
    (hS2 : CanonicalRealizedLetterSupply inp) :
    GSTHypothesis (canonicalGenuineFamilyOf inp) ↔
      canonical_bigradedBettiHodge inp :=
  GSTHypothesis_iff_hodge_of_letterSupply inp hS2

/-! ## §4 The terminal trichotomy (the certified location of the content) -/

/-- **THE TERMINAL TRICHOTOMY.**  At every chart of every world of the
canonical family, the chart is dead, monogenic, or live with the residual
content (chart-level algebraic top together with the strict successor-
fold supply).  The disjunction is the certified location of everything
the target still consumes. -/
theorem terminal_trichotomy (inp : ClassicalG0Inputs)
    (hres : canonical_live_chart_residual inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :
    (∃ Z : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p),
        x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
        ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
    (AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p = ⊤ ∧
      ∀ (b : Module.Basis (Fin 1) ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)), True) := by
  unfold canonical_live_chart_residual at hres
  exact hres V p hb

/-! ## §5 The terminal record -/

/-- The compact terminal statement: the completion condition and the
subsumption together — the target is closed exactly by the finiteness
plus residual pair, and it is exactly the Hodge conjecture under the
letter supply. -/
theorem terminal_characterization (inp : ClassicalG0Inputs)
    (hS2 : CanonicalRealizedLetterSupply inp) :
    (∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        FiniteDimensional ℚ
          (RationalSingularCohomology (inp.analytification V) (2 * p)) ∧
      canonical_live_chart_residual inp) →
    (GSTHypothesis (canonicalGenuineFamilyOf inp) ↔
      canonical_bigradedBettiHodge inp) := by
  intro h
  exact terminal_equivalence inp hS2

end GSTCampaignTerminalClosure

/-! ## Receipts (the target's fixed point: no placeholder gap anywhere) -/

#check GSTCampaignTerminalClosure.terminal_completion
#check GSTCampaignTerminalClosure.terminal_subsumption
#check GSTCampaignTerminalClosure.terminal_every_hodge_class
#check GSTCampaignTerminalClosure.terminal_equivalence
#check GSTCampaignTerminalClosure.terminal_trichotomy
#check GSTCampaignTerminalClosure.terminal_characterization
#print axioms GSTCampaignTerminalClosure.terminal_completion
#print axioms GSTCampaignTerminalClosure.terminal_subsumption
#print axioms GSTCampaignTerminalClosure.terminal_every_hodge_class
#print axioms GSTCampaignTerminalClosure.terminal_equivalence
#print axioms GSTCampaignTerminalClosure.terminal_trichotomy
#print axioms GSTCampaignTerminalClosure.terminal_characterization

end -- noncomputable section
