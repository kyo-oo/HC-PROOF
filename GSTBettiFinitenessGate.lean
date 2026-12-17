/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTFiniteLineChartBasis
import GSTComponentCohomologyZero

/-!
# THE C-1 GATE: BETTI FINITENESS OF THE HONEST FIBERS (F-1)

`GSTUniversalGenuineClosure.canonical_fiber_finiteness` — the named
classical-unimplemented hypothesis C-1, consumed as `hC1` by the master
assembly `universal_GSTHypothesis_of_inputs` — says: for every smooth
projective complex scheme `V` and every weight `p`, the rational `(p,p)`
Hodge fiber of the canonical genuine datum at `V` is either a subsingleton
(a dead chart) or carries a finite rational basis indexed by `Fin (d+1)`.

This module discharges the maximal honest fragment of that gate from the
existing corpus and reduces the residual to one named per-world finiteness
statement:

* §1 the dead-chart leg: subsingleton degree-`2p` cohomology (in particular
  every empty chart, `GSTEmptyChartLaw`) makes the fiber subsingleton — for
  EVERY Hodge datum, unconditionally;
* §2 THE MASTER REDUCTION `fiber_finiteness_of_finite_cohomology`: if the
  degree-`2p` rational singular cohomology of the analytification is
  finite-dimensional, then the fiber is subsingleton or carries a finite
  basis (submodule finiteness + `Module.finrank_zero_iff` +
  `Module.finBasisOfFinrankEq`, all pinned-Mathlib v4.33.0-rc2 names);
* §3 the weight-`0` leg at any world with finitely many path components,
  through the corpus H⁰ machine `componentCohomologyZeroEquiv`
  (unconditional for ANY analytification);
* §4 the per-world discharges the corpus supports: the finite-point world
  (every weight: degree `0` is `Fin N → ℚ` via `finitePointCohomologyIso`,
  positive degrees vanish) and the finite-line world (weights `0` and `1`
  carry the corpus's explicit bases `lineZeroBasis`/`lineOneBasis` — the
  weight-`1` chart is a LIVE chart discharge);
* §5 THE RESIDUAL: `canonical_fiber_finiteness_of_per_world_finiteness`
  reduces the full gate to per-world degree-`2p` cohomology finiteness —
  at arbitrary `V` that statement is exactly the classical
  GAGA/coherence input `FiniteBettiNumbersOfSmoothProjectiveCarrier`, which
  is neither in the corpus nor provable from it.

Every theorem below is proved unconditionally from the corpus + pinned
Mathlib; the GitHub CI lane owns the kernel check.  No `sorry`, no new
axiom, no kernel bypass occurs.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTFinitePointWorldCarrier
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTEmptyChartLaw
open GSTComponentCohomologyZero

namespace GSTBettiFinitenessGate

/-! ## §1 The dead-chart leg -/

/-- Subsingleton degree-`2p` cohomology makes the rational `(p,p)` fiber a
subsingleton, for EVERY Hodge datum: the fiber is a submodule of the
cohomology (`GSTGeometricRealizationStage2G.lean:103-109`), and
subsingletonity propagates from the ambient module.  This is the fiber
step of `GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart`
(`GSTEmptyChartLaw.lean:199-207`), isolated from the empty-chart hypothesis
so that it applies at every world where the corpus proves vanishing. -/
theorem fiber_subsingleton_of_subsingleton_cohomology
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V H p) :=
  ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hsub a.1 b.1)⟩

/-- The dead-chart leg of the C-1 gate at the canonical family: an empty
chart (`IsEmpty (ComplexPoint V)`) has subsingleton rational Hodge fibers
at every weight, so hypothesis C-1 holds there UNCONDITIONALLY — the
left disjunct of `canonical_fiber_finiteness` needs no finiteness input on
empty charts. -/
theorem canonical_fiber_subsingleton_of_empty_chart
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (hV : IsEmpty (ComplexPoint V)) (p : Nat) :
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) :=
  classicalHodgeFiber_subsingleton_of_empty_chart hV (canonicalGenuineFamilyOf inp V) p

/-! ## §2 THE MASTER REDUCTION: finite cohomology ⇒ finite fiber -/

/-- **THE C-1 MASTER REDUCTION.**  If the degree-`2p` rational singular
cohomology of the analytification of a Hodge datum is finite-dimensional,
then the rational `(p,p)` fiber of that datum is either a subsingleton or
carries a rational basis indexed by `Fin (d+1)` — exactly the C-1 gate
disjunction, at that world and weight.

Proof engine (pinned Mathlib v4.33.0-rc2, curl-verified):

* the fiber is a submodule of the cohomology, hence finite-dimensional
  (`FiniteDimensional.finiteDimensional_submodule`,
  `Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean:132`);
* a finite-dimensional ℚ-vector space of `finrank` zero is a subsingleton
  (`Module.finrank_zero_iff`, `Mathlib/LinearAlgebra/Dimension/Finite.lean:407`;
  the `IsTorsionFree ℚ` side condition is discharged by the division-ring
  instance chain `GroupWithZero.toNoZeroSMulDivisors` →
  `NoZeroSMulDivisors/Defs.lean:56`);
* a finite-dimensional ℚ-vector space with `finrank = d+1` carries a basis
  indexed by `Fin (d+1)` (`Module.finBasisOfFinrankEq`,
  `Mathlib/LinearAlgebra/Dimension/Free.lean:340`). -/
theorem fiber_finiteness_of_finite_cohomology
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (hfin : FiniteDimensional ℚ
      (RationalSingularCohomology H.analytification (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p)) := by
  haveI hamb := hfin
  haveI hfib : FiniteDimensional ℚ (ClassicalHodgeFiber V H p) :=
    FiniteDimensional.finiteDimensional_submodule (rationalHodgeSubspace (H.hodgeBigrading p))
  by_cases h0 : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 0
  · exact Or.inl (Module.finrank_zero_iff.mp h0)
  · refine Or.inr ⟨Module.finrank ℚ (ClassicalHodgeFiber V H p) - 1, ?_⟩
    have hm : Module.finrank ℚ (ClassicalHodgeFiber V H p) =
        Module.finrank ℚ (ClassicalHodgeFiber V H p) - 1 + 1 := by omega
    exact ⟨Module.finBasisOfFinrankEq ℚ (ClassicalHodgeFiber V H p) hm⟩

/-! ## §3 The weight-0 leg: the component H⁰ machine -/

/-- **THE WEIGHT-ZERO LEG AT ANY WORLD WITH FINITELY MANY PATH COMPONENTS.**
The corpus H⁰ machine (`componentCohomologyZeroEquiv`,
`GSTComponentCohomologyZero.lean:492-494`) identifies the degree-`0`
rational singular cohomology of ANY analytification with the function space
on its path components — unconditionally, with no discreteness or dimension
assumption.  If the component set is finite, that function space is
finite-dimensional (`FiniteDimensional.finiteDimensional_pi`), so the C-1
gate disjunction holds at weight `0`.  For a connected carrier the component
set is a subsingleton and the machine exhibits the rank-`1` weight-`0`
fiber directly. -/
theorem fiber_finiteness_at_weight_zero_of_finite_components
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (hcomp : Finite (ZerothHomotopy ↥H.analytification.space)) :
    Subsingleton (ClassicalHodgeFiber V H 0) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H 0)) := by
  haveI := hcomp
  refine fiber_finiteness_of_finite_cohomology (p := 0) ?_
  exact LinearEquiv.finiteDimensional (componentCohomologyZeroEquiv H.analytification).symm

/-- The weight-`0` leg of the CANONICAL gate: if the honest analytification
of `V` (the G0-A field of the input record) has finitely many path
components — in particular if it is path-connected, the classical GAGA
connectedness input for smooth projective carriers — then hypothesis C-1
holds at weight `0` of the canonical chart at `V`, with no further input. -/
theorem canonical_fiber_finiteness_at_weight_zero_of_finite_components
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (hcomp : Finite (ZerothHomotopy ↥(inp.analytification V).space)) :
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) 0) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) 0)) := by
  haveI := hcomp
  refine fiber_finiteness_of_finite_cohomology
    (H := canonicalGenuineFamilyOf inp V) (p := 0) ?_
  rw [canonicalGenuineFamilyOf_analytification]
  exact LinearEquiv.finiteDimensional
    (componentCohomologyZeroEquiv (inp.analytification V)).symm

/-! ## §4 The per-world discharges the corpus supports -/

/-- **THE FINITE-POINT WORLD DISCHARGE (every weight).**  At the `N`-point
world with the corpus datum `finitePointHodgeData N`: weight `0` has
finite-dimensional cohomology (the corpus iso `finitePointCohomologyIso N`
against `Fin N → ℚ`, `GSTFinitePointCohomology.lean:477-480`, transported
by `LinearEquiv.finiteDimensional`), and every positive weight is dead
(`deadFiber_subsingleton`, `GSTFinitePointHodgeData.lean:426-430`).  Hence
the FULL C-1 gate disjunction holds at every weight of this world. -/
theorem fiber_finiteness_at_finite_point_world
    (N : ℕ) [NeZero N] (p : Nat) :
    Subsingleton (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) p)) := by
  rcases p with _ | q
  · refine fiber_finiteness_of_finite_cohomology (p := 0) ?_
    rw [finitePointHodgeData_analytification_eq]
    exact LinearEquiv.finiteDimensional (finitePointCohomologyIso N).symm
  · exact Or.inl (deadFiber_subsingleton N (q + 1) (Nat.succ_pos q))

/-- **THE FINITE-LINE WORLD DISCHARGE (weight `0`).**  The corpus's explicit
weight-`0` basis `lineZeroBasis M ω`
(`GSTFiniteLineChartBasis.lean:512-517`) is literally the C-1 gate's
finite-basis witness at weight `0` of the finite-line world — the gate's
right disjunct holds there by instantiation, with no finiteness derivation
needed. -/
theorem fiber_finiteness_at_finite_line_world_weight_zero
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0)) :=
  Or.inr ⟨M - 1, ⟨lineZeroBasis M ω⟩⟩

/-- **THE FINITE-LINE WORLD DISCHARGE (weight `1` — a LIVE chart).**  Under
the liveness fence `ω ≠ 0`, the corpus's weight-`1` point-class basis
`lineOneBasis M ω hω` (`GSTFiniteLineChartBasis.lean:482-488`) is the
gate's finite-basis witness at the first positive weight.  Unlike the
dead-chart legs, this is a discharge of the right disjunct at a
positive-dimensional world — the live-chart side of C-1. -/
theorem fiber_finiteness_at_finite_line_world_weight_one
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)) :=
  Or.inr ⟨M - 1, ⟨lineOneBasis M ω hω⟩⟩

/-! ## §5 THE RESIDUAL: reduction of the full gate to per-world finiteness -/

/-- **THE C-1 GATE REDUCED TO PER-WORLD BETTI FINITENESS.**  If the
degree-`2p` rational singular cohomology of `inp.analytification V` is
finite-dimensional for every smooth projective complex scheme `V` and
every weight `p`, then the full canonical gate
`canonical_fiber_finiteness inp` holds.

THE HONEST RESIDUAL.  The per-world finiteness hypothesis is exactly the
named classical input `FiniteBettiNumbersOfSmoothProjectiveCarrier` (GAGA +
a finite cell decomposition of the analytic space; or comparison with
algebraic de Rham cohomology, finite-dimensional by coherence of the
Hodge-to-de Rham spectral sequence for smooth projective carriers).  It is
NOT available in the corpus at arbitrary `V` — the corpus computes
cohomology only at the fixed model worlds discharged in §4 — and it is not
provable from the corpus at arbitrary `V`: `RationalSingularCohomology` is
the genuine homology of Mathlib's singular cochain complex of the
honest analytification (`GSTGeometricRealizationStage2F.lean:69-99`), whose
finite-dimensionality at an arbitrary smooth projective carrier IS the
classical theorem.  This reduction therefore converts hypothesis C-1 into
that single named classical statement; no additional geometry is assumed
anywhere in this module. -/
theorem canonical_fiber_finiteness_of_per_world_finiteness
    (inp : ClassicalG0Inputs)
    (hper : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      FiniteDimensional ℚ
        (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    canonical_fiber_finiteness inp := by
  intro V p
  refine fiber_finiteness_of_finite_cohomology
    (H := canonicalGenuineFamilyOf inp V) (p := p) ?_
  rw [canonicalGenuineFamilyOf_analytification]
  exact hper V p

/-! ## Receipts -/

#check fiber_subsingleton_of_subsingleton_cohomology
#check canonical_fiber_subsingleton_of_empty_chart
#check fiber_finiteness_of_finite_cohomology
#check fiber_finiteness_at_weight_zero_of_finite_components
#check canonical_fiber_finiteness_at_weight_zero_of_finite_components
#check fiber_finiteness_at_finite_point_world
#check fiber_finiteness_at_finite_line_world_weight_zero
#check fiber_finiteness_at_finite_line_world_weight_one
#check canonical_fiber_finiteness_of_per_world_finiteness

#print axioms fiber_subsingleton_of_subsingleton_cohomology
#print axioms canonical_fiber_subsingleton_of_empty_chart
#print axioms fiber_finiteness_of_finite_cohomology
#print axioms fiber_finiteness_at_weight_zero_of_finite_components
#print axioms canonical_fiber_finiteness_at_weight_zero_of_finite_components
#print axioms fiber_finiteness_at_finite_point_world
#print axioms fiber_finiteness_at_finite_line_world_weight_zero
#print axioms fiber_finiteness_at_finite_line_world_weight_one
#print axioms canonical_fiber_finiteness_of_per_world_finiteness

end GSTBettiFinitenessGate

end -- noncomputable section
