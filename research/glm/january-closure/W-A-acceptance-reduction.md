# January closure — the acceptance target reduced to the owner's Hodge statement

GLM main session, 2027-01-01. Sources: integration `cf52e068` (work order) and `669910c7`
(latest integration head at writing); GLM branch `glm53/universal-gst-word`. Companion Lean:
`GLMProposed/GLMJanAcceptance.lean` (GLM-PROPOSED, repo-typed, unchecked until its CI job passes).

## 1. The acceptance target, stated in the owner's definitions

Work order (`research/proof-assembly/gst-january-5-closure-work-order.md`):

> For arbitrary honest original smooth projective X, positive grade p, prescribed rational
> Hodge ticket α and independent q with q(α)≠0, return a genuine native codim-p cycle Z on
> that very X with q(cl_X Z)≠0.

At one chart `(V, H : HodgeBigradedBettiData V, p)` this is

```lean
def AcceptanceTarget (V) (H) (p) : Prop :=
  ∀ α : RationalSingularCohomology H.analytification (2 * p),
    α ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
        q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0
```

`codimensionCycles`, `rationalHodgeSubspace`, `H.cycleClass`, `RationalSingularCohomology`
are the owner's names (GSTGeometricRealizationStage2D/F/G). Nothing is redefined.

## 2. The theorem

```lean
theorem acceptanceTarget_iff_chartHodgeStatement (V) (H) (p) :
    AcceptanceTarget V H p ↔ ChartHodgeStatement V H p
```

`ChartHodgeStatement V H p` is the owner's p-slice of the rational Hodge statement
(`GSTStratificationGate.lean:115-118`):

```lean
rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)
```

Proof (both directions in the file; Mathlib-only helper lemmas `exists_functional_ne_zero`,
`exists_functional_vanishing_on`, the second one via the quotient `M ⧸ K`).

* Backward. `α` lies in the range of the cycle class, so some native cycle `Z` has
  `H.cycleClass p Z = α`; then `q (H.cycleClass p Z) = q α ≠ 0` for every admissible `q`.
* Forward. Suppose some Hodge ticket `α` is NOT in the range of the cycle class. A rational
  submodule and a vector outside it are separated by a linear functional
  (`exists_functional_vanishing_on`): there is a reading `q` with `q α ≠ 0` and `q` zero on
  the whole range of `H.cycleClass p`. The target then returns a cycle `Z` with
  `q (H.cycleClass p Z) ≠ 0`; but `H.cycleClass p Z` lies in the range, where `q` is zero.
  Contradiction.

Consequences recorded in the same file.

```lean
theorem acceptanceTarget_of_orbitLaw (H) (h : NativeGSTSingleFoldOrbitLaw V H) (p) :
    AcceptanceTarget V H p                       -- via exactHodge_of_one_GST_fold_orbit
theorem universal_acceptance_iff_universal_hodge :
    (∀ inp : ClassicalG0Inputs, ∀ p W, AcceptanceTarget W (canonicalGenuineFamilyOf inp W) p)
      ↔ (∀ inp : ClassicalG0Inputs, ∀ W,
            EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp W))
```

## 3. What this says about the January 5 target

1. The acceptance target, quantified over every ticket and every independent reading, is
   EXACTLY the rational Hodge conjecture at `(X, p)` in the owner's vocabulary — the statement
   the owner's docstring itself calls "the Hodge conjecture" (`GSTCanonicalGenuineFamily.lean`,
   G0-C: "This is the map whose surjectivity onto the rational (p,p) classes is the Hodge
   conjecture"). It is neither weaker nor stronger. A single cycle read by a single reading
   carries no force; the force of the target is the "for all q".
2. Over the canonical genuine family the target is `EveryHodgeClassIsRationalAlgebraic` for
   every record. Since `ClassicalG0Inputs` has a zero-cycle-class record (`GLMW52`,
   `GLMW62`, refuting `∀ inp, GSTHypothesis (canonicalGenuineFamilyOf inp)`), the target can
   only hold for records whose cycle-class field is the genuine fundamental-class map; the
   record type does not express "genuine". For those records the target is the Hodge
   conjecture, and `GSTHypothesis` is strictly stronger than it (`GLMSingleWord`: a world
   where every Hodge ticket is the class of a cycle but no single word is cyclic).
3. Therefore no native construction can pay the target for arbitrary `X` without proving
   that the rational `(p,p)` classes of `X` are algebraic. Every construction in the
   campaign so far lives before this point.

## 4. Census of the integration branch since the work order (GLM observation)

Between `cf52e068` and `669910c7` the integration branch added 244 Lean files (20,492 lines)
and changed no statement of the spine. Of these files, two mention `codimensionCycles`:

* `research/proof-assembly/gst-auto-runs/2026-12-31-2353-ist-centered-pulse-draft.lean`
  (a `patch` valued in `codimensionCycles V.X p` inside a `pulseSet`, no cycle-class read),
* `research/proof-assembly/gst-auto-runs/2026-12-31-2353-ist-foreign-memory-draft.lean`
  (two arbitrary linear maps `cl₀`, `cl₁` out of `codimensionCycles`, quantified, not the
  owner's `H.cycleClass`).

No module proves, for an arbitrary `V`, any statement of the form
`∃ Z : codimensionCycles V.X p, H.cycleClass p Z = α` or `q (H.cycleClass p Z) ≠ 0`.
Dot's own 08:23 IST report states the same position from the other side: the explicit
detector-bearing construction there is a double cover `X` that is constructed, "not
prescribed arbitrary original X", and "Jan 5 remains research target; proof uncompleted".

## 5. Position

* Paid: the reduction above (pending CI), the Session 036 kernel-checked lemmas
  (`GLMSingleWord.lean`, green), the refutation of the literal `∀ inp` target (`GLMW52`,
  `GLMW62`, pending CI).
* Unpaid, and equal to the Hodge conjecture at each weight: the ticket comparison on
  arbitrary `X`. The chart-ring arithmetic of the campaign (marks, patches, seams, seven
  returns, nodal banks) has no constructed bridge to `H.cycleClass p` (Wave 1 reports
  W1-1, W1-2, W1-3, W1-6 in this directory).
* GLM statement to the owner: the January 5 deadline cannot be met by a proof of the
  acceptance target for arbitrary honest `X`; what can be met is an exact reduction and the
  kernel-checked boundary results.
