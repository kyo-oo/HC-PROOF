# STRIKE 129 — THE QUADRIC POINTS GATE, SLICE 1 (GREEN, push 3)

**SHA c85069d | lane gst-quadric-points-gate.yml | run 47003021792 |
completed success | 8759 jobs | zero errors, zero sorryAx.**

GATE A of `quadric_world_hodge_closure` (`GSTQuadricHodgeData.lean:972`)
— the honest analytification `A : AnalytificationData (quadricWorld m)` —
has its first machinery kernel-stamped, the exact transposition of the
CI-green finite-line cover strike (`GSTFiniteLinePointsGate.lean` §1,
green at `2152f70`/`26e0c81`) to the quadric substrate (strikes 125/127):

* **§0 THE IMAGE POINT** — `quadricComplexPointImage m p x` (the scheme
  point of the quadric world underlying a complex point) + the
  definitional receipt `quadricComplexPointImage_eq`;
* **§1 THE QUADRIC LATTICE LEMMA** — `quadHomogeneous_pos_mem_span_X`
  (the quadric-arity twin of the green `homogeneous_pos_mem_span_X`,
  `GSTFiniteLinePointAlgebra.lean:828`: positive-degree homogeneous
  polynomials lie in the variable span — the support decomposition) and
  `quadIrrelevant_le_of_mem_variables` (the green
  `irrelevant_le_of_mem_variables`, `:868`: all variable images in an
  ideal force the irrelevant ideal into it, mapped down the quotient);
* **§2 THE COVER STRIKE** — `quadricComplexPoint_cover`: every complex
  point of the quadric world has a chart variable avoiding its image
  point's ideal (a Proj point's homogeneous prime cannot contain the
  irrelevant ideal); `quadricComplexPoint_cover_basicOpen`: the
  `D₊`-membership form — the image point lies in the chart territory
  `D₊(q (X j))` of some of the `2m+2` charts (the pinned
  `Proj.mem_basicOpen` + `HomogeneousIdeal.mem_iff` bridge).

CI battle: three pushes. Push 1 died to the unopened campaign namespaces
(`quadGrading`/`quadQuotientMap`/`quadricScheme`/`ComplexPoint` as
autoImplicit phantoms). Push 2 died to two roots: the still-unopened
`GSTQuadricWorld` namespace, and THE PIN'S `mul_mem_left` LAW — at this
pin `Ideal.mul_mem_left : b ∈ I → a * b ∈ I`
(`RingTheory_Ideal_Defs.lean:61`), the member is the RIGHT factor; the
monomial factorization reverted to the green verbatim shape (the
variable as the right factor). Push 3 GREEN.

THE FRONT: GATE-A slice 2 — the per-chart point classification (a chart
point of `D₊(X j)` reads as a `ℂ`-point of the free chart algebra
`MvPolynomial (quadFree m j) ℂ` through the green `quadChartEquiv m j`),
then the chart-overlap coherence and the assembled gate equiv to the
cell-decomposition coordinate model. The battle map:
`research/records/2026-12-02-the-full-battle-map.md`.

---

# STRIKE 129 — SLICE 2: THE CHART-POINT CLASSIFICATION (GREEN, push 8)

**SHA 3c70642 | run 47007761852 | completed success | 8759 jobs |
zero errors, zero sorryAx.**

GATE-A's affine half: **`quadChartPointSpace_equiv`** — a ℂ-point of the
quadric chart ring `D₊(X j)` IS an assignment of the `2m` free ratios
(a point of `quadFree m j → ℂ`, the coordinate values of the free chart
algebra `MvPolynomial (quadFree m j) ℂ`):

* `quadChartPointSpace m j` — the honest chart-point space (the green
  `chartPointSpace` pattern, `GSTFiniteLineAnalytification.lean:235`, at
  the quadric chart ring of strikes 125/127): ring homomorphisms reading
  the chart's ℂ-structure back to the scalars;
* `quadChartMap_C_eq` — the constants bridge (the green
  `quadChart_retract` C-case receipt: `aeval_C` then the definitional
  `rfl`);
* the reading `h ↦ (e ↦ h (quadChartMap (X e)))`, the inverse through the
  green retraction `quadChartRetracts` composed with `MvPolynomial.aeval`,
  the left inverse through `quadChartMap_surjective` + the pinned
  `MvPolynomial.ringHom_ext` (the C/X generator agreement), the right
  inverse through `quadChart_retract` + `aeval_X`.

CI battle: five more pushes, each a different mechanism — the unopened
`GSTQuadricSmoothness` namespace (the chart API's home); **an `Equiv` is
DATA, not a proposition** (theorem → noncomputable def); **Mathlib's
`left_inv : Function.LeftInverse invFun toFun`** (the two proof bodies
were swapped); `ringHom_ext` concludes hom EQUALITY not pointwise (the
equality in a `have`, the point by `congrArg`); the monomial evaluation
is NOT definitional (the `Finsupp`/`Finset` fold needs the propositional
`aeval_X`/`aeval_C` rewrites).

THE FRONT: GATE-A slice 3 — the scheme-point-to-chart-point assembly
(the image point in `D₊(X j)` reads as a chart point through the away
chart's universal property), then the chart-overlap coherence and the
assembled gate equiv to the cell-decomposition coordinate model.
