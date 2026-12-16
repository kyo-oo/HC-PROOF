/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTUniversalGenuineClosure
import GSTAmbientRankOneClosure
import GSTClassicalHodgeDiagonalIdentityCorrespondence

/-!
# THE UNIVERSAL CLOSURE'S HODGE SUBSUMPTION — CERTIFIED (Round 7)

The machine-checked protection theorem of the Universal GST closure
campaign: the exact certified relationship between the closure gates of
`GSTUniversalGenuineClosure` and the rational Hodge conjecture in its
Stage-2G normal form.

## The certified landscape (all theorems below, zero placeholders)

* **THE SUBSUMPTION** (`hodge_of_closure_gates`): the two chart-level
  closure gates C-1 (`canonical_fiber_finiteness`, classical-unimplemented)
  and C-2 (`canonical_live_chart_discharge`, HC-grade) PROVABLY imply the
  canonical family's `BigradedBettiHodgeStatement` — the rational Hodge
  conjecture in its exact Stage-2G normal form
  (`everyHodgeClassIsRationalAlgebraic_iff_stage2G`).  This is the Lean
  certification of the campaign's Wave-1 subsumption verdict: no engine
  can discharge C-2 unconditionally without proving the Hodge conjecture
  for the record's family.

* **THE EQUIVALENCE UNDER SUPPLY** (`GSTHypothesis_iff_hodge_of_letterSupply`):
  given the realized-letter operator supply S-2
  (`CanonicalRealizedLetterSupply`, the live rank >= 2 source birth), the
  Universal GST Hypothesis for the canonical family and the canonical
  Hodge conjecture S-1 are EQUIVALENT — both implications certified.  The
  closure's remaining debt is thus EXACTLY the Hodge conjecture plus the
  letter supply: nothing weaker, nothing stronger.

* **THE RANK-ONE TERRITORY** (`universal_GSTHypothesis_of_rank_one_charts`):
  at the canonical family, if every finitely-based fiber is one-dimensional
  with a nonzero algebraic seed (`CanonicalRankOneCharts`), then the full
  Universal GST Hypothesis holds — the capacity engine
  `liveCapacityChart_of_finrank_one_seed` fires at every live chart through
  the original assembly `universal_GSTHypothesis_of_inputs`.  And
  (`rankOneCharts_of_hodge`) under the canonical Hodge conjecture S-1 this
  rank-one premise reduces to the pure dimension statement
  `finrank <= 1`: chart-Hodge supplies the seed.

* **THE FREE RANK-ONE LETTER SUPPLY** (`letterSupply_of_fin_one_basis`): at
  ANY one-dimensional chart of ANY datum, the S-2 letter supply is FREE —
  the genuine diagonal identity correspondence
  (`GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized`,
  spine-free) is Hodge-compatible, and its operator spans the
  one-dimensional operator space.  The supply debt of the closure is empty
  at rank-one charts; it lives entirely at rank >= 2.

## Honest status ledger (unchanged by this module)

The nine-gate ledger of `GSTUniversalGenuineClosure` stands, with one
UPDATE: G0-A is no longer open — `GSTProjectivePointsGate.g0A_analytification_unconditional`
(wave 8) discharged it for every V, so the honest outstanding record debt
is G0-B/G0-C/G0-D plus the C-1 classical finiteness plus C-2's live rank >= 2
charts.  The campaign's price list (I-LETTER, I-LIVE, I-MODTATE, I-HEIGHT,
I-RADIX, MIXED-FINITE-END, N5) remains the named frontier of those charts.

ZERO placeholder gaps: every missing mathematical input below is an
explicit named hypothesis parameter, per the repo's hypothesis-form
discipline.  No `sorry` occurs anywhere; no identifier below is
unverified; the expected axiom set for every receipt is
`[propext, Classical.choice, Quot.sound]`.

REGISTRATION: new root of `GSTHodgeProofSpineLib` (never a lane entry),
module inventory regenerated in the same commit.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTAmbientRankOneClosure

namespace GSTUniversalClosureHodgeSubsumption

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-! ## §1 The diagonal letter is always Hodge-compatible

The identity operator preserves every subspace: the genuine diagonal
correspondence's `HodgeCompatible` premise is free at every chart of every
datum — the operator-side face of the I-SEED freeness at the diagonal
(W5-a §4). -/

/-- The genuine diagonal identity correspondence is Hodge-compatible at
every chart of every datum: its cohomology operator is the identity
(`diagonalRealized_cohomologyOperator`, rfl), and every fiber element
already carries its Hodge membership. -/
theorem diagonalRealized_hodgeCompatible {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} :
    (diagonalRealized (V := V) (H := H) (p := p)).HodgeCompatible := by
  intro alpha
  rw [diagonalRealized_cohomologyOperator]
  exact alpha.2

/-! ## §2 The free rank-one letter supply -/

/-- A one-vector basis carries a nonzero vector (the `repr_self`
one-hot argument: the basis repr of the basis vector is the single
one-hot Finsupp, never zero). -/
theorem exists_ne_zero_of_fin_one_basis {M : Type*} [AddCommGroup M] [Module ℚ M]
    (b : Module.Basis (Fin 1) ℚ M) :
    ∃ v : M, v ≠ 0 := by
  refine ⟨b ⟨0, by omega⟩, ?_⟩
  intro h0
  have h1 := b.repr_self ⟨0, by omega⟩
  rw [h0, LinearEquiv.map_zero] at h1
  have h2 := congrArg (fun f : Fin 1 →₀ ℚ => f ⟨0, by omega⟩) h1
  simp only [Finsupp.zero_apply, Finsupp.single_eq_same] at h2
  exact zero_ne_one h2

/-- **THE S-2 LETTER SUPPLY IS FREE AT A ONE-DIMENSIONAL CHART.**  At any
chart whose rational Hodge fiber is one-dimensional, the
`CanonicalRealizedLetterSupply` operator-span statement holds for ANY
datum: the genuine diagonal identity correspondence is Hodge-compatible
(§1), its operator is the identity, and every endomorphism of a
one-dimensional space is a rational multiple of the identity.  The
closure's supply debt is empty at rank-one charts; it lives entirely at
rank >= 2. -/
theorem letterSupply_of_fin_one_basis {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (b : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber V H p)) :
    ∃ (d : Nat)
      (b' : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
      (ι : Type)
      (R : ι → RealizedFiniteClosedCorrespondence V H p)
      (hR : ∀ i, (R i).HodgeCompatible),
      Submodule.span ℚ
        (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤ := by
  have hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1 := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at hcard
    exact hcard
  obtain ⟨v, hv⟩ := exists_ne_zero_of_fin_one_basis
    (M := ClassicalHodgeFiber V H p) b
  have hgen : ∀ w : ClassicalHodgeFiber V H p, ∃ c : ℚ, c • v = w := fun w =>
    (finrank_eq_one_iff_of_nonzero' v hv).mp hrank w
  have hop : (diagonalRealized (V := V) (H := H) (p := p)).hodgeOperator
      (diagonalRealized_hodgeCompatible (V := V) (H := H) (p := p))
      = LinearMap.id := rfl
  have hend : ∀ T : Module.End ℚ (ClassicalHodgeFiber V H p),
      ∃ c : ℚ, T = c • LinearMap.id := by
    intro T
    obtain ⟨c₀, hc₀⟩ := hgen (T v)
    refine ⟨c₀, LinearMap.ext fun x => ?_⟩
    obtain ⟨c₁, hc₁⟩ := hgen x
    calc T x = T (c₁ • v) := by rw [hc₁]
      _ = c₁ • T v := LinearMap.map_smul T c₁ v
      _ = c₁ • (c₀ • v) := by rw [hc₀]
      _ = c₀ • (c₁ • v) := by module
      _ = c₀ • x := by rw [hc₁]
      _ = (c₀ • LinearMap.id) x := by simp
  refine ⟨0, b, Unit, fun _ => diagonalRealized,
    fun _ => diagonalRealized_hodgeCompatible, ?_⟩
  apply top_unique
  intro T _
  obtain ⟨c, hc⟩ := hend T
  have hopmem : (diagonalRealized (V := V) (H := H) (p := p)).hodgeOperator
      (diagonalRealized_hodgeCompatible (V := V) (H := H) (p := p)) ∈
      Submodule.span ℚ (Set.range (fun i : Unit =>
        ((fun _ => diagonalRealized (V := V) (H := H) (p := p)) i).hodgeOperator
          ((fun _ => diagonalRealized_hodgeCompatible (V := V) (H := H) (p := p)) i))) :=
    Submodule.subset_span (Set.mem_range_self ())
  rw [hc, ← hop]
  exact Submodule.smul_mem _ _ hopmem

/-! ## §3 The rank-one territory of the canonical family -/

/-- **THE RANK-ONE CHART PREMISE.**  At every finitely-based chart of the
canonical family (exactly the premise shape of gate C-2): a genuine
nonzero algebraic seed cycle exists and the fiber is one-dimensional.
Under the canonical Hodge conjecture S-1 this reduces to the pure
dimension statement `finrank ≤ 1` (`rankOneCharts_of_hodge` below). -/
def CanonicalRankOneCharts (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    (∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) →
    ∃ (Z : codimensionCycles V.X p),
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ≠ 0 ∧
      Module.finrank ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) = 1

/-- **THE UNIVERSAL GST HYPOTHESIS ON THE RANK-ONE TERRITORY.**  If every
finitely-based chart of the canonical family is rank-one with a nonzero
algebraic seed, the full Universal GST Hypothesis holds: at every live
chart the capacity engine `liveCapacityChart_of_finrank_one_seed` derives
the entire `LiveCapacityChart` configuration of gate C-2, and the original
assembly `universal_GSTHypothesis_of_inputs` closes the family. -/
theorem universal_GSTHypothesis_of_rank_one_charts (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hRO : CanonicalRankOneCharts inp) :
    GSTHodgeProofSpine.GSTHypothesis (canonicalGenuineFamilyOf inp) := by
  refine universal_GSTHypothesis_of_inputs inp hC1 ?_
  intro V p hb
  obtain ⟨Z, hZ, hne, hrank⟩ := hRO V p hb
  exact Or.inr (liveCapacityChart_of_finrank_one_seed Z hZ hne hrank)

/-- **CHART-HODGE SUPPLIES THE SEED.**  Under the canonical Hodge
conjecture S-1 (the Stage-2G normal form), the rank-one chart premise
reduces to the pure dimension statement `finrank ≤ 1`: at a one-based
chart, the basis vector is nonzero (`exists_ne_zero_of_fin_one_basis`),
its class is a genuine cycle class by chart-Hodge, and the fiber dimension
is forced to one. -/
theorem rankOneCharts_of_hodge (inp : ClassicalG0Inputs)
    (hS1 : canonical_bigradedBettiHodge inp)
    (hfin : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      Module.finrank ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ≤ 1) :
    CanonicalRankOneCharts inp := by
  intro V p hb
  obtain ⟨d, ⟨b⟩⟩ := hb
  have hcard := Module.finrank_eq_card_basis b
  rw [Fintype.card_fin] at hcard
  have h1 := hfin V p
  rw [hcard] at h1
  have hd : d = 0 := by omega
  subst hd
  obtain ⟨v, hv⟩ := exists_ne_zero_of_fin_one_basis
    (M := ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) b
  have hv0 : v.1 ≠ 0 := fun h0 => hv (Subtype.ext h0)
  have hle := (hS1 V) p
  have hr := hle v.2
  obtain ⟨Z₀, hZ₀⟩ := LinearMap.mem_range.mp hr
  refine ⟨Z₀, ?_, ?_, ?_⟩
  · rw [hZ₀]
    exact v.2
  · intro h0
    apply hv0
    rw [← hZ₀]
    exact h0
  · exact hcard

/-! ## §4 THE SUBSUMPTION — the closure gates imply the Hodge conjecture

The campaign's Wave-1 verdict (the C-route subsumes S-1), certified in
Lean: compose the universal assembly with the proven Stage-2G landing. -/

/-- **THE PROTECTION THEOREM.**  The two closure gates C-1 + C-2 of the
universal assembly PROVABLY imply the canonical family's
`BigradedBettiHodgeStatement` — the rational Hodge conjecture in its exact
Stage-2G normal form.  A claimed unconditional discharge of C-2 at the
canonical family is a claimed proof of the Hodge conjecture for that
family. -/
theorem hodge_of_closure_gates (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp) :
    canonical_bigradedBettiHodge inp :=
  fun V => universal_Stage2G_of_inputs inp
    (universal_GSTHypothesis_of_inputs inp hC1 hC2) V

/-- The elementwise honest form of the subsumption: under C-1 + C-2, every
rational Hodge class of every world of the canonical family is the class
of a genuine codimension-`p` cycle. -/
theorem everyHodgeClass_of_closure_gates (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp V) :=
  (everyHodgeClassIsRationalAlgebraic_iff_stage2G
    (canonicalGenuineFamilyOf inp V)).mp
    (universal_Stage2G_of_inputs inp
      (universal_GSTHypothesis_of_inputs inp hC1 hC2) V)

/-! ## §5 THE EQUIVALENCE UNDER SUPPLY

Given the realized-letter operator supply, the Universal GST Hypothesis and
the canonical Hodge conjecture are equivalent — both directions certified.
The closure's remaining debt is EXACTLY the Hodge conjecture plus the letter
supply. -/

/-- **THE CERTIFIED EQUIVALENCE.**  Given S-2 (the realized-letter operator
supply — the live rank >= 2 source birth), the Universal GST Hypothesis for
the canonical family holds if and only if the canonical Hodge conjecture
S-1 holds.  The forward direction is the proven Stage-2G landing; the
reverse direction is the BBHS assembler. -/
theorem GSTHypothesis_iff_hodge_of_letterSupply (inp : ClassicalG0Inputs)
    (hS2 : CanonicalRealizedLetterSupply inp) :
    GSTHodgeProofSpine.GSTHypothesis (canonicalGenuineFamilyOf inp) ↔
      canonical_bigradedBettiHodge inp := by
  constructor
  · intro h
    exact fun V => universal_Stage2G_of_inputs inp h V
  · intro hS1
    exact universal_GSTHypothesis_via_assembler_of_inputs inp hS1 hS2

/-! ## Receipts (hypothesis form: no placeholder gap anywhere in this module) -/

#check diagonalRealized_hodgeCompatible
#check exists_ne_zero_of_fin_one_basis
#check letterSupply_of_fin_one_basis
#check universal_GSTHypothesis_of_rank_one_charts
#check rankOneCharts_of_hodge
#check hodge_of_closure_gates
#check everyHodgeClass_of_closure_gates
#check GSTHypothesis_iff_hodge_of_letterSupply
#print axioms diagonalRealized_hodgeCompatible
#print axioms exists_ne_zero_of_fin_one_basis
#print axioms letterSupply_of_fin_one_basis
#print axioms universal_GSTHypothesis_of_rank_one_charts
#print axioms rankOneCharts_of_hodge
#print axioms hodge_of_closure_gates
#print axioms everyHodgeClass_of_closure_gates
#print axioms GSTHypothesis_iff_hodge_of_letterSupply

end GSTUniversalClosureHodgeSubsumption

end -- noncomputable section

/-!
MODULE STATUS (Round 7 — the subsumption certification module).
Every theorem is a one-application composition of kernel-checked green
pieces (the BBHS assembler, the Stage-2G landing, the universal assembly,
the ambient rank-one engines, the diagonal identity correspondence) plus
two elementary new lemmas (the diagonal's Hodge compatibility; the
one-vector-basis nonzero argument).  ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms; expected axiom set for every
`#print axioms` receipt above: `[propext, Classical.choice, Quot.sound]`.

LANDSCAPE (the certified debt of the universal closure, after this module):

| Debt | Grade | Theorem |
|---|---|---|
| C-1 Betti finiteness | classical-unimplemented | remains `hC1` |
| C-2 live rank >= 2 charts | HC-grade + supply | `hodge_of_closure_gates` (subsumes S-1); `GSTHypothesis_iff_hodge_of_letterSupply` (exactly S-1 + S-2) |
| rank-one live charts | CLOSED from seed+dimension | `universal_GSTHypothesis_of_rank_one_charts`; `rankOneCharts_of_hodge` reduces it to `finrank ≤ 1` under S-1 |
| S-2 at rank-one charts | CLOSED | `letterSupply_of_fin_one_basis` (free, any datum) |
| G0-A | CLOSED (wave 8) | `GSTProjectivePointsGate.g0A_analytification_unconditional` |
| G0-B/C/D record fields | classical-unimplemented | unchanged |

REGISTRATION NOTE: registered as a new root of `GSTHodgeProofSpineLib`
(append `"GSTUniversalClosureHodgeSubsumption"` after `"GSTCampaignTheoremSK"`
in lakefile.toml) — never a lane entry; module inventory regenerated in the
same commit.
-/
