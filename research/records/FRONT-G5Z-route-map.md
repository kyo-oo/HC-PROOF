# FRONT-G5Z ROUTE MAP — the ruling lattice + the Z-family successor (2026-12-04)

The agents failed (3 attempts, context-deadline); the front returned to the
orchestrator.  The analysis below is the design.

## G5 — `QuadricRulingLattice m` (`GSTQuadricSeeds.lean:428`)

`Order.coheight (quadricRulingPointA m) = m` (and B — the σ-symmetry or the
verbatim twin).  THE SIDE-RETRACTION ROUTE (the green bricks:
`quadSideRetraction_ker`, `quadComap_isPrime`, `quadComap_le_of_ruling` —
`GSTQuadricRulingLattice.lean:58-118`): the retraction
`quadSideRetraction : quadQuotient m → ℂ[side-vars]` has kernel = the ruling
ideal, so primes above the ruling ideal ↔ primes of the side ring ℂ[X₀..X_m].

* **THE LOWER BOUND** (coheight ≥ m): the explicit comap chain
  `(0) ⊂ (X_{i₁}) ⊂ … ⊂ (X_{i₁},…,X_{i_k})` in ℂ[X₀..X_m] — each step prime
  (variable ideals in a polynomial ring over a field), each comap STRICT
  (the retraction is surjective: `map_eq_top_iff` + the strictness via a
  non-member witness), each comap ≠ the irrelevant/maximal ideal.  Transport
  through `Order.coheight_le` style lemmas (the finite-line templates
  `lineGenericPoint_coheight`, `Order.coheight_eq_of_strictMono`).
* **THE UPPER BOUND** (coheight ≤ m): every strict chain above the ruling
  ideal comaps to a strict chain in the side ring strictly below the variable
  ideal (X₀..X_m); the polynomial-ring dimension engine bounds its length by
  m (the finite-line coheight corpus is the template).
* **The B-side**: same verbatim (or the σ-transport once W's
  `QuadricRulingPointSwap` lands).

## THE Z-FAMILY — the low weights GREEN (`quadricZLinear`, p ≤ m, modulo the
lattice) + THE SUCCESSOR DESIGN (m < p ≤ 2m, p ≠ m)

The weight-p cycle is the unit cycle at a coheight-p point (the dimension
convention: `CodimensionPoint (quadricWorld m).X p` = the generic point of a
p-dimensional subvariety):

* **p ≤ m** (the linear family, GREEN modulo the lattice): the kept-set
  `quadLinearKept m p` = the first p+1 variables — pure-free (isotropic ✓) —
  the linear ℂP^p ⊂ the A-ruling.
* **p > m** (THE SUCCESSOR — the mixed-section family): the kept-set of size
  p + 2 containing r ≥ 2 hyperbolic PAIRS + f frees (2r + f = p + 2; e.g.
  r = 2, f = m − 1 for p = m + 1; r = m + 1, f = 0 for p = 2m = the whole
  quadric).  The section is the hypersurface {F|_K = 0} ⊂ ℙ(K) of dimension
  |K| − 2 = p, and it is IRREDUCIBLE when r ≥ 2 (the restricted form is the
  hyperbolic form on the paired variables — the cone over Q_{2r−2} × the
  free-ℙ; Q_{2r−2} is smooth and irreducible for r ≥ 2).  The generic point
  of the prime ideal (the killed variables + the restricted form) is the
  coheight-p point; the PRIMALITY route is the corpus keystone
  `GSTHyperbolicPrimality.lean` (the hyperbolic form restricted to a
  head-tail pair set is hyperbolic — §0-§3 GREEN).
  THE COHEIGHT: the mixed-section lattice chain war (the side-retraction
  route adapted: the section's coordinate ring is
  ℂ[X_K]/(F|_K) — a domain of dimension p + 1 — the chain war above the
  section ideal).

## THE FULL PICTURE (the quadric gates after this round)

| Gate | Status after the locked-in round |
|------|----------------------------------|
| G0 (QuadricPointsGate) | machinery GREEN (strikes 129/130); the assembly discharge = the F1-template mirror (unstarted — the agent fronts failed) |
| G2 (path-joinedness) | `quadricSpacePathJoined` in CI battle (repair 2 pushed) |
| G3 + QuadricMiddleHomology | route map banked (FRONT-G3-route-map.md) — the deep front, tools inventoried |
| α β hαβ | GREEN (ML-3 parts 1+2, from QuadricMiddleHomology) |
| G5 (QuadricRulingLattice) | bricks GREEN; the chain war remains (this route map) |
| Z hZne | p ≤ m GREEN modulo G5; the p > m successor designed (this route map) |
| W W_hodge hconj | ROUTE C DRAFT banked (837 lines, one DRAFT-GAP: QuadricRulingPointSwap) |
