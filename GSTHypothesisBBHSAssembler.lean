import GSTHodgeOrbitFrontier

/-!
# THE STRICT-CONVERSE BBHS ASSEMBLER (WAVE 3, DELIVERABLE D5)

`GSTHypothesis_of_bigradedBetti_and_letter_supply` — the ⟸ half of the
acceptance contract's equivalence: the Stage-2G bigraded Betti-Hodge
statement (BBHS) for a family, together with a per-chart realized-letter
operator supply, assembles the full `GSTHypothesis` for that family.

Consumption contract (every piece kernel-checked in the active cone):

* `GSTHodgeProofSpine.weight_of_full_realized_span`
  (GSTHodgeOrbitFrontier.lean:452-488): a family of Hodge-compatible
  realized letters whose `hodgeOperator`s span `⊤` in
  `Module.End ℚ (ClassicalHodgeFiber V H p)`, plus a finite basis
  `b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber V H p)` and a native
  seed cycle `Z` with `b 0 = ⟨H.cycleClass p Z, hZ⟩`, produces a cyclic
  `RealizedCorrespondenceKrylovCertificate` at that weight.
* `GSTHodgeProofSpine.zeroWordCertificate`
  (GSTHodgeTriangularDischarge.lean:56-71): the empty word with the zero
  seed is always a genuine certificate.
* The subsingleton cyclicity body
  (GSTHodgeTriangularDischarge.lean:85-90, the dead branch of
  `GSTTriangularAt.native`) — restated locally as
  `exists_cyclic_certificate_of_subsingleton_fiber` because
  `GSTNativeSingleFoldOrbitLawLanding` sits OUTSIDE the active import cone
  (it imports `GSTHypothesisSpanningCompilerFace`, hard-banned by
  scripts/gst-proof/import-map.py).
* `BigradedBettiHodgeStatement`
  (GSTGeometricRealizationStage2G.lean:152-157) is literally
  `rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range
  (H.cycleClass p)`, so membership of the first basis vector in the fiber
  yields the native seed cycle directly — no `bigradedCycleSelector`
  needed (the pattern of `bigradedBettiHodgeStatement_iff_explicit_witness`,
  GSTGeometricRealizationStage2G.lean:176-183).

Two honest deviations from the Wave-2 §D5 sketch, both forced and both
recorded in the campaign report:

1. `hsupply` carries the finite basis at live weights. The fiber is a
   submodule of `RationalSingularCohomology` — the homology of an arbitrary
   analytification's singular cochain complex (GSTGeometricRealizationStage2F.lean:89-99)
   — and no `Module.Finite ℚ` instance for it exists anywhere in the corpus,
   so a `Fin (d+1)` basis cannot be produced from the other premises; it
   must be supplied. This is the established per-chart basis-hypothesis
   shape of `GST_of_native_worldtrace_iterates`
   (GSTHodgeNativeWorldtraceOrbit.lean:225-233) and
   `GSTHypothesis_of_prime_recurrent_capacity`
   (GSTCardinalTernaryGeometryReturn.lean:393-406).
2. Dead weights are an explicit disjunct. At a subsingleton fiber no
   `Basis (Fin (d+1))` exists (rank 0 < 1), and the law is free there
   anyway; the per-p disjunction covers every chart of every weight with no
   hidden finiteness assumption on `p` or on the letter index.

The letter index `ι` carries no `Fintype`: `weight_of_full_realized_span`
binds `ι : Type*` with no finiteness, so dropping the D5 sketch's
`Fintype ι` only weakens the hypothesis. Per the orbit-trap verdict
(WAVE2_SYNTHESIS §1), the full-realized-span premise is where all the
Hodge content hides: every span element preserves the algebraic Hodge
subspace, so `span = ⊤` forces `AlgebraicHodgeSubspace = fiber`. This
assembler is pure glue over green pieces; it creates no sources and hides
no content.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

namespace GSTHypothesisBBHSAssembler

/-- **CYCLICITY IS FREE AT A DEAD WEIGHT.** On a subsingleton rational Hodge
fiber, the empty-word zero-seed certificate is Krylov-cyclic. This is the
kernel-checked dead branch of `GSTHodgeProofSpine.GSTTriangularAt.native`
(GSTHodgeTriangularDischarge.lean:85-90), restated as a standalone
certificate existence so the assembler's dead charts cite it directly;
the body is identical to
`GSTNativeSingleFoldOrbitLawLanding.isKrylovCyclic_of_subsingleton`
(GSTNativeSingleFoldOrbitLawLanding.lean:193-200), which cannot be imported
here because that module sits outside the active import cone. -/
theorem exists_cyclic_certificate_of_subsingleton_fiber
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (hsub : Subsingleton (ClassicalHodgeFiber V H p)) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  letI := hsub
  refine ⟨GSTHodgeProofSpine.zeroWordCertificate V H p, ?_⟩
  apply top_unique
  intro x _
  rw [Subsingleton.elim x 0]
  exact Submodule.zero_mem _

/-- **THE STRICT-CONVERSE ASSEMBLER (D5).** If every world of the family
satisfies the Stage-2G bigraded Betti-Hodge statement, and every chart
`(V, p)` is either dead (subsingleton rational Hodge fiber) or live with a
finite fiber basis and a Hodge-compatible realized-letter family whose
cohomological operators span the whole endomorphism algebra of the fiber,
then the full `GSTHypothesis` holds for the family — one genuine realized
correspondence word with a cyclic Krylov orbit at every weight of every
world.

This is exactly the ⟸ half of the contract's equivalence: the two
mathematical premises are BBHS (the Hodge statement) and the operator
supply (the realized-letter span), with the per-chart dead/live split
carrying no additional mathematical content. Composing with
`GSTHodgeProofSpine.stage2G_of_GST` shows the letter supply is the only
content beyond BBHS; per the orbit-trap verdict the supply premise is
equivalent in strength to source population. -/
theorem GSTHypothesis_of_bigradedBetti_and_letter_supply
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (hbbh : ∀ V, BigradedBettiHodgeStatement V (data V))
    (hsupply : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      ∃ (d : ℕ)
        (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V (data V) p))
        (ι : Type)
        (R : ι → RealizedFiniteClosedCorrespondence V (data V) p)
        (hR : ∀ i, (R i).HodgeCompatible),
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤) :
    GSTHodgeProofSpine.GSTHypothesis data := by
  intro V p
  rcases hsupply V p with hsub | ⟨d, b, ι, R, hR, hfull⟩
  · -- DEAD WEIGHT: the law is free; the empty word with the zero seed
    -- is cyclic because a subsingleton module is spanned by zero.
    exact exists_cyclic_certificate_of_subsingleton_fiber hsub
  · -- LIVE WEIGHT: BBHS turns the first basis vector into an actual
    -- native seed cycle (BigradedBettiHodgeStatement is literally
    -- `rationalHodgeSubspace ≤ range (cycleClass)`), and the full
    -- realized endomorphism span closes the weight.
    rcases hbbh V p (b 0).2 with ⟨Z, hZ⟩
    have hmem : (data V).cycleClass p Z ∈
        rationalHodgeSubspace ((data V).hodgeBigrading p) := by
      rw [hZ]
      exact (b 0).2
    have hseed : b 0 = ⟨(data V).cycleClass p Z, hmem⟩ :=
      Subtype.ext hZ.symm
    exact GSTHodgeProofSpine.weight_of_full_realized_span R hR hfull Z hmem d b hseed

#print axioms exists_cyclic_certificate_of_subsingleton_fiber
#print axioms GSTHypothesis_of_bigradedBetti_and_letter_supply

end GSTHypothesisBBHSAssembler
