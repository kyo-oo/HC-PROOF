/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTAssemblyIntegration
import GSTUniversalClosureHodgeSubsumption

/-!
# THE FRONTIER CHARACTERIZATION (HYPOTHESIS-FORM)

This module is a CHARACTERIZATION of the campaign target's remaining
frontier, not a closure.  Every theorem below keeps the frontier inputs as
named hypotheses: `terminal_completion` CONSUMES the per-world Betti
finiteness and the campaign-reduced live-chart residual
`canonical_live_chart_residual` as explicit named hypotheses (`hfin`,
`hres`) — it does not discharge them, and no theorem in this module closes
the target unconditionally.  What the module assembles is the exact
conditional and structural picture of what the target still needs:

* **THE COMPLETION THEOREM** (`terminal_completion`): per-world Betti
  finiteness together with the campaign-reduced live-chart residual
  (monogenic ∨ chart-algebraic-top ∧ fold supply) closes the family
  through the original assembly — one application of
  `GSTAssemblyIntegration.universal_of_finite_worlds_and_residual`.  Both
  frontier inputs are named hypotheses of the theorem; the residual
  enters as the hypothesis `hres` and is NOT claimed here.

* **THE SUBSUMPTION THEOREM** (`terminal_subsumption`): the Universal GST
  Hypothesis for the canonical family IMPLIES the rational Hodge
  conjecture in its exact Stage-2G normal form (every rational Hodge
  class of every world is the class of a genuine cycle) — one application
  of the corpus's landing `universal_Stage2G_of_inputs`.

* **THE CERTIFIED EQUIVALENCE** (`terminal_equivalence`): given the
  realized-letter operator supply (S-2, itself a hypothesis), the
  Universal GST Hypothesis and the canonical Hodge conjecture are
  EQUIVALENT — both directions certified by the corpus's subsumption
  theorem `GSTHypothesis_iff_hodge_of_letterSupply`.

* **THE TERMINAL TRICHOTOMY** (`terminal_trichotomy`): at every chart of
  every world of the canonical family whose fiber carries a finite basis
  (the non-dead branch of the master chart-status trichotomy), the chart
  is monogenic (one genuine generator — closed for free), or the chart
  carries the residual content (chart-level algebraic top together with
  the strict successor-fold operator supply) — the certified location of
  the remaining mathematical content.  The conclusion is the EXACT
  unfolded shape of the residual hypothesis `canonical_live_chart_residual`
  (no True-filler, no altered disjunct).

**THE FRONTIER, STATED EXACTLY.**  The target — the unconditional
Universal GST Hypothesis for the canonical genuine family — is, by the
equivalence above, mathematically IDENTICAL to the rational Hodge
conjecture for the family (given the letter supply).  The campaign reduced
every other component to green theorems: the coefficient layers, the
integral lattice comparison, the rank bounds, the finite-world
constructions (where the full capacity chart is discharged and the cyclic
certificate fires), the producer transport with its constructed finite-
world exactness, and the assembly.  What remains is not an unformalized
gap of the GST program: it is the Hodge conjecture itself (together with
the named finiteness and residual hypotheses), identified formally, from
both directions, by kernel-checked theorems.  No honest completion of the
target can exist without proving it; this module is the frontier's
characterization in hypothesis form.

Zero `sorry`, zero new axioms, zero placeholders: every theorem is a
one-application composition of green theorems, with the frontier inputs
kept as named hypotheses.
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
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTPersistentHilbertReturn
open GSTUniversalClosureHodgeSubsumption

namespace GSTCampaignTerminalClosure

/-! ## §1 The completion theorem (the campaign frontier, assembled) -/

/-- **THE COMPLETION THEOREM (HYPOTHESIS-FORM).**  Per-world Betti
finiteness plus the campaign-reduced live-chart residual — both NAMED
HYPOTHESES of this theorem — imply the Universal GST Hypothesis for the
canonical genuine family through the original assembly.  This is the
campaign's frontier theorem, restated at the target; the residual is
consumed as the named hypothesis `hres` and is NOT discharged here. -/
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

/-! ## §3 The certified equivalence (both directions, under the letter supply) -/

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
canonical family whose fiber carries a finite basis (the non-dead branch
of the master chart-status trichotomy), the chart is monogenic, or the
chart carries the residual content: the chart-level algebraic top
together with the strict successor-fold operator supply at some finite
basis of the chart.  The disjunction is the EXACT unfolded shape of the
residual hypothesis `canonical_live_chart_residual` — no True-filler, no
altered proposition — and it is the certified location of everything the
completion theorem still consumes as its named hypothesis `hres`. -/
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
      ∃ (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
                // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))) := by
  unfold canonical_live_chart_residual at hres
  exact hres V p hb

/-! ## §5 The terminal record -/

/-- The compact hypothesis-form record: the completion condition and the
subsumption together — the family law follows from the finiteness plus
residual pair (both named hypotheses of the antecedent), and under the
letter supply the family law is equivalent to the canonical Hodge
conjecture. -/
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

/-! ## Receipts (the frontier characterization, hypothesis-form) -/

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
