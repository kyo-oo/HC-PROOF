/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# SWARM W2-3 — THE CORRESPONDENCE COMPOSITION CLOSURE (the S1 seam)

THE SEAM.  `GSTQuadricCompositionSupply.quadric_offdiag_supply`
(GSTQuadricCompositionSupply.lean:249) lands the quadric successor fold in
`ComposedSupplySpan` — the rational span of PAIRWISE COMPOSITIONS of the Hodge
operators of Hodge-compatible realized closed correspondences
(GSTQuadricCompositionSupply.lean:171-176).  The terminal weapon
`GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:393-420, the supply conjunct at :402-405)
and the residual's SUPPLY conjunct
(`GSTQuadricSupplyDischarge.residual_supplySpan_iff`,
GSTQuadricSupplyDischarge.lean:51-56) instead consume
`SupplySpan` — the rational span of the SINGLE `hodgeOperator`s
(GSTQuadricSupplyDischarge.lean:44-48).  Closing S1 = the span inclusion

    ComposedSupplySpan V H p ≤ SupplySpan V H p.

THE INVENTORY THAT DECIDED THE ROUTE (all verified at HEAD c057eb4).

(a) `FiniteClosedCorrespondence` (GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78)
    is `carrier : Scheme` + `intoProduct : carrier ⟶ selfProduct V` (a CLOSED
    IMMERSION) + finite left fibers.  The corpus has NO composition/product API
    on it — the only constructions are the graph
    (`graphCorrespondence`, :231) and the transpose of the bi-finite refinement
    (`GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean:108`, which
    swaps through `selfProductSwap`).  The naive composite carrier (the scheme
    fiber product `K₂.carrier ×_{right₂ = left₁} K₁.carrier`, mapping into
    `X × X` by `(left₂ ∘ fst, right₁ ∘ snd)`) does NOT always give a
    `FiniteClosedCorrespondence`: the left fibers stay finite (a finite union of
    finite fibers), but the composite map into `X × X` need NOT be a closed
    immersion — e.g. on an elliptic curve with a translation `τ` of infinite
    order, `D := Δ ∪ Γ_τ` is a finite closed correspondence whose composite
    `D ×_X D → X × X` is two-to-one over general points of the composite
    relation `Δ ∪ Γ_τ ∪ Γ_{τ²}` (the point `(x, τx)` has the two preimages
    `((x,x),(x,τx))` and `((x,τx),(τx,τx))`).  So a TOTAL geometric `comp` at
    this structure CANNOT exist; the composite geometry must enter as a
    hypothesis (GAP G1/G2 below).

(b) `CycleClassOperatorPair.comp`
    (GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243-250) IS the
    pairing-level bridge: the composite of two exact cycle/cohomology squares
    is exact, and its `cohomologyOperator` is LITERALLY the composite operator
    (`rfl`, the §1 receipt `comp_operatorPair_cohomology`).  But the bridge is
    ONE-WAY: there is no constructor from a `CycleClassOperatorPair` back to a
    `RealizedFiniteClosedCorrespondence` (that would need a geometry plus its
    pointwise realization), and the composite pair's `cycleOperator` is the
    composite of the two native operators — the native operator of NO single
    correspondence in the corpus.  Hence the pairing algebra does NOT prove
    any composite operator EQUALS a single realized correspondence's operator,
    and the bare "range stability" laws
    (`cycleClass_range_stable`, `atomicSpan_stable`,
    GSTClassicalHodgeCycleOperatorNaturality.lean:80-98) say nothing about
    membership in a span of endomorphisms.  The unconditional span inclusion
    is therefore NOT corpus-provable today.

(c) `RealizesAmbientOnPoints K T`
    (GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237) is the
    pointwise class equation `∀ x, H.cycleClass p (K.nativePointImage p x) =
    T (H.cycleClass p (codimensionPointCycle V.X p x))`.  Transfer through the
    composite demands the composite geometry's point-transition identity with
    the MIDDLE residue weights — see GAP G3: the corpus's point-pushforward
    convention weights an atom by the residue degree of the correspondence's
    OWN right projection, and the residue degree of the composite right
    projection `right₁ ∘ pr₂` through the fiber product reproduces the middle
    weight only when the fiber product's residue field collapses (the graph
    sector: `left₁ = id`, tower law); in general it does not, and even the
    graph-sector case needs a `residueDegree` composition lemma that neither
    the corpus NOR the pinned Mathlib v4.33.0-rc2 has (research/pin only
    carries `residueDegree_id`).

THE HONEST CONSTRUCTION (this module, corpus-supported depth, no `sorry`):

* §1 the CONDITIONAL `RealizedFiniteClosedCorrespondence.comp` constructor —
  `comp R T K hK` with the composite geometry `K` and its pointwise
  realization `hK` as inputs — with `cohomologyOperator := R's ∘ T's` by
  `rfl`, `HodgeCompatible` transferred (composite of two fiber-preserving
  operators), the `hodgeOperator` law
  `(R.comp T K hK).hodgeOperator _ = (R.hodgeOperator hR).comp (T.hodgeOperator hT)`
  (the composite letter IS the composite of the letters), and the one-way
  pairing-level bridge receipt `comp_operatorPair_cohomology` (`rfl`);
* §2 the identity letter: the genuine diagonal correspondence supplies
  `LinearMap.id` in the SINGLE span at EVERY chart (the only unconditional
  new letter below);
* §3 the SPAN-INCLUSION REDUCTION: from the named input
  `PairwiseCompositeRealized` (every pairwise composition term is realized by
  a single correspondence) conclude `ComposedSupplySpan ≤ SupplySpan`;
* §4 THE QUADRIC SEAM, both routes: from the single-composite realization
  (equivalent, by an iff proved here, to the corpus's own named missing lemma
  `QuadricRulingLetterSupply`), and from `PairwiseCompositeRealized` +
  the existing `quadric_offdiag_supply` — the exact S1 seam closure modulo the
  named inputs;
* §5 the GAP LEDGER — the four exact remaining inputs, as comments.

ZERO `sorry`, ZERO placeholder tokens, ZERO new axioms, no `native_decide`;
the CI lane owns the kernel check (repo law: no local Lean).
-/

import GSTQuadricCompositionSupply

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTPersistentHilbertReturn
open GSTFinitePointWorldCarrier GSTFinitePointAnalytification GSTFinitePointHodgeData
open GSTFinitePointShiftWord GSTSurfaceAlgebraicProjectors GSTDiagonalSeedUnit
open GSTFinitePointCapacityAssembly GSTCanonicalGenuineFamily GSTAssemblyIntegration
open GSTQuadricWorld GSTQuadricRulingAction GSTQuadricRulingWordRouteC
open GSTQuadricSupplyDischarge
open GSTQuadricCompositionSupply

/-! ## §1 The conditional composition constructor

Re-entering the realized-correspondence algebra's namespace (the corpus's own
cross-file namespace pattern, cf.
`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:91`).  Everything
downstream of the composite geometry's pointwise realization theorem is
PROVED; the geometry itself is the named gap G1/G2/G3 of §5. -/

namespace GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
namespace RealizedFiniteClosedCorrespondence

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-- **THE CORRESPONDENCE-LEVEL COMPOSITION CONSTRUCTOR (conditional).**  Given
two realized closed correspondences `R` (outer) and `T` (inner), a genuine
finite closed correspondence `K` (the composite geometry — GAP G1/G2), and
`K`'s pointwise realization theorem for the COMPOSITE cohomological operator
(`R.cohomologyOperator ∘ T.cohomologyOperator` — GAP G3), the composite
realized correspondence: `K`'s geometry with literally the composite operator.

The geometric input is NOT constructible at the corpus's
`FiniteClosedCorrespondence` structure in general: the fiber-product composite
need not be a closed immersion into `X × X` (the `Δ ∪ Γ_τ` double-cover
example of the module header), so a total `comp` cannot exist — this is the
honest S1 seam's geometric face. -/
noncomputable def comp
    (R T : RealizedFiniteClosedCorrespondence V H p)
    (K : FiniteClosedCorrespondence V)
    (hK : K.RealizesAmbientOnPoints (H := H)
      (R.cohomologyOperator.comp T.cohomologyOperator)) :
    RealizedFiniteClosedCorrespondence V H p where
  geometry := K
  cohomologyOperator := R.cohomologyOperator.comp T.cohomologyOperator
  realizes_on_points := hK

@[simp]
theorem comp_cohomologyOperator
    (R T : RealizedFiniteClosedCorrespondence V H p)
    (K : FiniteClosedCorrespondence V)
    (hK : K.RealizesAmbientOnPoints (H := H)
      (R.cohomologyOperator.comp T.cohomologyOperator)) :
    (R.comp T K hK).cohomologyOperator =
      R.cohomologyOperator.comp T.cohomologyOperator := rfl

/-- **HODGE COMPATIBILITY TRANSFERS.**  The composite of two Hodge-compatible
realized correspondences is Hodge-compatible: the composite cohomological
operator preserves the rational Hodge fiber because the inner one lands in the
fiber (its own compatibility) and the outer one preserves it.  No geometry
beyond `hK` is involved — this transfer is pure operator algebra. -/
theorem comp_HodgeCompatible
    (R T : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible) (hT : T.HodgeCompatible)
    (K : FiniteClosedCorrespondence V)
    (hK : K.RealizesAmbientOnPoints (H := H)
      (R.cohomologyOperator.comp T.cohomologyOperator)) :
    (R.comp T K hK).HodgeCompatible := by
  intro alpha
  exact hR ⟨T.cohomologyOperator alpha.1, hT alpha⟩

/-- **THE COMPOSITE LETTER IS THE COMPOSITE OF THE LETTERS.**  On the Hodge
fiber, the composite realized correspondence's `hodgeOperator` is exactly the
composition of the two `hodgeOperator`s — the fiber trace of
`CycleClassOperatorPair.comp`'s cohomological action, now anchored at a
genuine geometry through `hK`.  This is the lemma that converts every
pairwise-composition term of `ComposedSupplySpan` into a SINGLE
`hodgeOperator` term. -/
theorem comp_hodgeOperator
    (R T : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible) (hT : T.HodgeCompatible)
    (K : FiniteClosedCorrespondence V)
    (hK : K.RealizesAmbientOnPoints (H := H)
      (R.cohomologyOperator.comp T.cohomologyOperator)) :
    (R.comp T K hK).hodgeOperator (R.comp_HodgeCompatible T hR hT K hK) =
      (R.hodgeOperator hR).comp (T.hodgeOperator hT) := by
  apply LinearMap.ext
  intro alpha
  apply Subtype.ext
  show R.cohomologyOperator (T.cohomologyOperator alpha.1) = _
  rfl

/-- **THE PAIRING-LEVEL BRIDGE RECEIPT (one-way).**  The algebra's own
`CycleClassOperatorPair.comp`
(GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243) already
carries the composite cohomological operator — by `rfl`: the composite pair's
`cohomologyOperator` IS `R`'s composed after `T`'s.  What the pairing algebra
does NOT provide is the way back: the composite pair's `cycleOperator` is the
composite of the two native operators, the native operator of no single
`FiniteClosedCorrespondence` in the corpus, and no constructor from a pair to
a realized correspondence exists.  The bridge lands in §1's `comp` only through
the geometric hypothesis `hK`. -/
theorem comp_operatorPair_cohomology
    (R T : RealizedFiniteClosedCorrespondence V H p) :
    (CycleClassOperatorPair.comp R.operatorPair T.operatorPair).cohomologyOperator =
      R.cohomologyOperator.comp T.cohomologyOperator := rfl

end RealizedFiniteClosedCorrespondence
end GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

namespace GSTCorrespondenceComp

/-! ## §2 The identity letter (the one unconditional new supply letter) -/

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-- The genuine diagonal correspondence
(`GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized`, the graph
of the identity endomorphism) is Hodge-compatible: the identity operator
carries every fiber element to itself. -/
theorem diagonalRealized_hodgeCompatible :
    (GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized
      (V := V) (H := H) (p := p)).HodgeCompatible := by
  intro alpha
  show alpha.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  exact alpha.2

/-- The diagonal's Hodge operator is literally the identity. -/
theorem diagonalRealized_hodgeOperator_id
    (hD : (GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized
      (V := V) (H := H) (p := p)).HodgeCompatible) :
    (GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized
      (V := V) (H := H) (p := p)).hodgeOperator hD =
      (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber V H p)) := by
  apply LinearMap.ext
  intro alpha
  apply Subtype.ext
  rfl

/-- **THE IDENTITY IS IN THE SINGLE SUPPLY SPAN AT EVERY CHART.**  The
constant term of the correspondence calculus is genuinely supplied: no
projector decomposition, no composition, no hypothesis — the diagonal
correspondence's own Hodge operator. -/
theorem supplySpan_id (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) :
    (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber V H p)) ∈
      SupplySpan V H p :=
  SupplySpan_of_letter V H p
    ⟨GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized
        (V := V) (H := H) (p := p),
      diagonalRealized_hodgeCompatible (V := V) (H := H) (p := p),
      diagonalRealized_hodgeOperator_id (V := V) (H := H) (p := p)
        (diagonalRealized_hodgeCompatible (V := V) (H := H) (p := p))⟩

/-! ## §3 The span-inclusion reduction (the S1 seam, conditional half) -/

/-- One pair of Hodge-compatible realized closed correspondences is
compositely realized when SOME genuine finite closed correspondence realizes
their composite cohomological operator on points — exactly the two geometric
inputs of §1's `comp`. -/
def CompositeRealized (R T : RealizedFiniteClosedCorrespondence V H p) : Prop :=
  ∃ (K : FiniteClosedCorrespondence V),
    K.RealizesAmbientOnPoints (H := H)
      (R.cohomologyOperator.comp T.cohomologyOperator)

/-- **THE NAMED S1 INPUT.**  Every pairwise composition of Hodge-compatible
realized closed correspondences is compositely realized.  This is the
correspondence-level composition closure — the exact remaining geometric input
for the span inclusion (and the only one: see §5). -/
def PairwiseCompositeRealized (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}),
    CompositeRealized (H := H) r₁.1 r₂.1

/-- **THE SPAN-INCLUSION REDUCTION — `ComposedSupplySpan ≤ SupplySpan`.**
From the composition closure of the realized-correspondence layer, the
pairwise-composition generators of the composed span become SINGLE
`hodgeOperator`s (§1's `comp_hodgeOperator`), so the composition strike's
supply lands in the terminal weapon's supply span.  This closes the S1 seam
modulo the single named input `PairwiseCompositeRealized`. -/
theorem composedSupplySpan_le (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (h : PairwiseCompositeRealized V H p) :
    ComposedSupplySpan V H p ≤ SupplySpan V H p := by
  unfold GSTQuadricCompositionSupply.ComposedSupplySpan
  apply Submodule.span_le.mpr
  rintro L ⟨pair, rfl⟩
  obtain ⟨K, hK⟩ := h pair.1 pair.2
  exact SupplySpan_of_letter V H p
    ⟨RealizedFiniteClosedCorrespondence.comp pair.1.1 pair.2.1 K hK,
      RealizedFiniteClosedCorrespondence.comp_HodgeCompatible pair.1.1 pair.2.1
        pair.1.2 pair.2.2 K hK,
      RealizedFiniteClosedCorrespondence.comp_hodgeOperator pair.1.1 pair.2.1
        pair.1.2 pair.2.2 K hK⟩

/-- Element form of the reduction: the composition strike's supply membership
transfers to the terminal weapon's supply span. -/
theorem supplySpan_mem_of_composedSupplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (h : PairwiseCompositeRealized V H p)
    {L : Module.End ℚ (ClassicalHodgeFiber V H p)}
    (hL : L ∈ ComposedSupplySpan V H p) :
    L ∈ SupplySpan V H p :=
  composedSupplySpan_le V H p h hL

/-! ## §4 The quadric seam (both routes to the weapon's supply conjunct) -/

section Quadric
variable (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
  (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
  (α β : RationalSingularCohomology A (2 * m))
  (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
  (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
  (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
  (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
  (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
  (hswap : QuadricRulingSeedSwap m Z_A Z_B)

/-- **THE QUADRIC SEAM, ROUTE 1 — the single-composite input.**  If the
composite operator `E_{1,1} ∘ S` (the realized ruling projector composed with
the corpus's own realized ruling swap `quadricFiberSwap`) is realized by a
single Hodge-compatible correspondence, then the quadric successor fold is in
the terminal weapon's SINGLE supply span: by the off-diagonal letter law
`offdiag_projcomp` (`E_{1,1} ∘ S = E_{1,0}`, GSTQuadricCompositionSupply.lean:152)
that single correspondence is exactly a ruling-letter supply. -/
theorem quadric_supplySpan_of_singleComposite
    (hcomp : ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          (diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1).comp
            (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m := by
  rw [fold_two_eq]
  obtain ⟨R, hR, hRop⟩ := hcomp
  refine SupplySpan_of_letter _ _ _ ⟨R, hR, ?_⟩
  rw [hRop, quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
  exact offdiag_projcomp _

/-- **THE SEAM INPUT IS THE CORPUS'S OWN NAMED MISSING LEMMA.**  The
single-composite realization of route 1 is EQUIVALENT to
`QuadricRulingLetterSupply`
(GSTQuadricSupplyDischarge.lean:314-316): by the operator identity
`E_{1,1} ∘ S = E_{1,0}` (`offdiag_projcomp` through `quadricFiberSwap_eq`),
realizing the composite operator and realizing the fold letter are the same
demand on the correspondence layer. -/
theorem quadric_compositeRealized_iff_rulingLetterSupply :
    (∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          (diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1).comp
            (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)) ↔
      QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap := by
  constructor
  · rintro ⟨R, hR, hRop⟩
    exact ⟨R, hR, by
      rw [hRop, quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
      exact offdiag_projcomp _⟩
  · rintro ⟨R, hR, hRop⟩
    exact ⟨R, hR, by
      rw [hRop, quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
      exact (offdiag_projcomp _).symm⟩

/-- **THE S1 SEAM CLOSURE — route 2 (the general input).**  From the
pairwise composition closure at the quadric datum AND the composition
strike's existing theorem `quadric_offdiag_supply` (which needs the ruling
projector `E_{1,1}` realized — the corpus's own projector hypothesis
`quadric_identity_supply_of_projectors`'s conjunct), the quadric successor
fold crosses from `ComposedSupplySpan` into the terminal weapon's
`SupplySpan`: the two-span seam is closed by §3's reduction. -/
theorem quadric_supplySpan_of_pairwiseComposite
    (hpair : PairwiseCompositeRealized (quadricWorld m)
      (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (h₁ : ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  composedSupplySpan_le (quadricWorld m)
    (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m hpair
    (quadric_offdiag_supply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap h₁)

end Quadric

/-! ## §5 The gap ledger — the exact remaining inputs (no `sorry`, no stubs)

G1 — THE COMPOSITE GEOMETRY (construction).  The natural composite carrier is
the scheme fiber product `K₂.carrier ×_{right₂ = left₁} K₁.carrier` with
`intoProduct := (left₂ ∘ fst, right₁ ∘ snd)`.  Mathlib v4.33.0-rc2 HAS scheme
fiber products (the repo's own pinned research file
`research/pin/mathlib-51e6992/Restrict.lean:553` uses `pullback f U.ι`), but
the correspondence layer has never touched them: the file must build the
pullback, prove `leftFiber_finite` for the composite (a finite `bUnion` of
the inner correspondence's finite left fibers over the outer's finite left
fiber — routine), and prove `closedImmersion` — which is FALSE in general:

G2 — THE CLOSED IMMERSION (false in general).  On an elliptic curve `E` with a
translation `τ` of infinite order, `D := Δ ∪ Γ_τ` is a
`FiniteClosedCorrespondence` (left fibers have at most two points), but the
composite map `D ×_E D → E × E` is two-to-one over general points of
`Δ ∪ Γ_τ ∪ Γ_{τ²}` — see the module header.  Hence the composite geometry can
only ever be a HYPOTHESIS of a `comp` constructor (as in §1), or the corpus
must move to a correspondence structure carrying multiplicities
(`RationalClosedCorrespondenceCycle` is only a LINEAR cycle, not a composite)
or to scheme-theoretic images (projective image + finite descent — a whole
new geometric module).

G3 — THE TRANSITION BOOKKEEPING (the middle residue weights).  Even where the
composite IS a closed immersion, `realizes_on_points` transfer needs the
pointwise identity

    (composite).transition p x =
      ∑ z₂ ∈ leftFiber₂ x with coheight (right₂ z₂) = p,
        (pointResidueWeight right₂ z₂) • (K₁.transition p ⟨right₂ z₂, _⟩),

while the composite's own `targetAtomPresentation` weighs its atoms by the
residue degree of the composite right projection `right₁ ∘ pr₂`.  These agree
when the fiber product's residue field collapses (the graph sector: `left₁`
is the identity, tower law) and disagree in general (the fiber product's
residue field is a compositum, not `κ (z₂)`).  The needed
`residueDegree`-composition lemma exists in NEITHER the corpus NOR the
pinned Mathlib (only `residueDegree_id`,
research/pin/mathlib-51e6992/ResidueField.lean:152).  Related: the spine's
`GeometricPushforwardNaturality` (one independent
`cohomologyPushforward` per endomorphism, no composition law —
GSTClassicalHodgePrimitivePushforwardNaturality.lean:47-58) blocks even the
graph-sector cohomological transfer `P (g ∘ f) = P g ∘ P f`.

G4 — THE QUADRIC INPUT (the specific instance of G1-G3).  By §4's iff, the
seam's remaining input at the quadric IS the corpus's own named missing lemma
`QuadricRulingLetterSupply` (GSTQuadricSupplyDischarge.lean:308-316): the
self-paired ruling correspondence whose Hodge operator is the fold letter
`E_{1,0}` of the quadric ruling basis.  The corpus's own inventory note
(:308-313) confirms no ruling-letter or ruling-projector correspondence
exists in GSTQuadricSeeds / GSTQuadricRulingAction / GSTQuadricCarrierGrowth;
constructing one needs genuine incidence geometry on the quadric (a ruling
family's incidence correspondence, its closed immersion into `X × X`, its left
fibers, and its pointwise class action at the middle chart) — the same shape
of work as GSTQuadricRulingWordRouteC's σ-letter, one level deeper.

THE HONEST VERDICT.  The unconditional span inclusion
`ComposedSupplySpan ≤ SupplySpan` is NOT provable from the corpus's pairing
algebra alone (the bridge `CycleClassOperatorPair.comp` is one-way — §1's
`comp_operatorPair_cohomology` receipt); it closes exactly through §1's
conditional `comp` fed by G1+G2+G3 in general, or by G4 at the quadric. -/

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/
#check RealizedFiniteClosedCorrespondence.comp
#check RealizedFiniteClosedCorrespondence.comp_cohomologyOperator
#check RealizedFiniteClosedCorrespondence.comp_HodgeCompatible
#check RealizedFiniteClosedCorrespondence.comp_hodgeOperator
#check RealizedFiniteClosedCorrespondence.comp_operatorPair_cohomology
#check GSTCorrespondenceComp.diagonalRealized_hodgeCompatible
#check GSTCorrespondenceComp.diagonalRealized_hodgeOperator_id
#check GSTCorrespondenceComp.supplySpan_id
#check GSTCorrespondenceComp.CompositeRealized
#check GSTCorrespondenceComp.PairwiseCompositeRealized
#check GSTCorrespondenceComp.composedSupplySpan_le
#check GSTCorrespondenceComp.supplySpan_mem_of_composedSupplySpan
#check GSTCorrespondenceComp.quadric_supplySpan_of_singleComposite
#check GSTCorrespondenceComp.quadric_compositeRealized_iff_rulingLetterSupply
#check GSTCorrespondenceComp.quadric_supplySpan_of_pairwiseComposite

#print axioms RealizedFiniteClosedCorrespondence.comp_HodgeCompatible
#print axioms RealizedFiniteClosedCorrespondence.comp_hodgeOperator
#print axioms RealizedFiniteClosedCorrespondence.comp_operatorPair_cohomology
#print axioms GSTCorrespondenceComp.diagonalRealized_hodgeCompatible
#print axioms GSTCorrespondenceComp.diagonalRealized_hodgeOperator_id
#print axioms GSTCorrespondenceComp.supplySpan_id
#print axioms GSTCorrespondenceComp.composedSupplySpan_le
#print axioms GSTCorrespondenceComp.supplySpan_mem_of_composedSupplySpan
#print axioms GSTCorrespondenceComp.quadric_supplySpan_of_singleComposite
#print axioms GSTCorrespondenceComp.quadric_compositeRealized_iff_rulingLetterSupply
#print axioms GSTCorrespondenceComp.quadric_supplySpan_of_pairwiseComposite

end GSTCorrespondenceComp

end -- noncomputable section

/-!
REGISTRATION NOTE (the push protocol): when promoted out of the draft lane,
register as a NEW ROOT of the `HCProof` library in lakefile.toml AFTER
`"GSTQuadricCompositionSupply"` (the import cone: GSTQuadricCompositionSupply
+ the full realized-correspondence algebra cone it already carries) and
regenerate the module inventory (scripts/gst-proof/import-map.py) in the SAME
commit.  Expected CI repairs, if any, are naming/unfolding only: the two
deliberate style choices are (i) `unfold GSTQuadricCompositionSupply.ComposedSupplySpan`
before `Submodule.span_le.mpr` (the corpus's own named-span pattern,
GSTResearchUniversalOrbitClosureLaw.lean:64-66) and (ii) the `rfl`-level
`Subtype.ext` proofs of `comp_hodgeOperator`/`diagonalRealized_hodgeOperator_id`
(the `quadric_swapLetter_eq` show-pattern of GSTQuadricSupplyDischarge.lean:296-306
is the fallback spelling).
-/
