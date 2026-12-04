# BRIEF FRONT-ZMIX — the Z-family successor (the mixed sections, m < p ≤ 2m)

You are a Lean 4 strike agent in the HC-PROOF campaign (the Hodge conjecture
assault). Your Task ID: FRONT-ZMIX.

## LAWS (absolute)
- Repo: `/home/z/hc-repo`, branch `research/gpt6-gst-hypothesis-part1-chow-square-20261110` (already checked out). Work ONLY in this repo.
- CI-ONLY Lean law: NEVER run lake/lean locally, NEVER git push, NEVER create axioms, NEVER native_decide. You WRITE the .lean file; the commander pushes; CI (Lean 4.33.0-rc2 + Mathlib) owns compilation.
- ZERO `sorry` in your delivered file.
- CORPUS-COMPOSITION LAW: only names that exist in repo green files or Mathlib; cite file:line at each use.
- Deliverable: `/home/z/hc-repo/GSTQuadricMixedSections.lean` (complete, zero sorry). Final message returns: (1) the lakefile `[[lean_lib]]` block (name `GSTQuadricMixedSectionsLib`), (2) the CI watch-list, (3) risk sites.

## TARGET
The HIGH-weight half of the gate pair
`(Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)` + `(hZne : ∀ p ≤ 2*m → p ≠ m → Z p ≠ 0)`
of `quadric_world_hodge_closure` (`GSTQuadricHodgeData.lean:979-980`; the final assembly `GSTQuadricFinalAssembly.lean:196-197`).

The LOW weights (p ≤ m) are GREEN modulo the lattice gate: `GSTQuadricTruncationTower.lean` provides `quadricZLinear` (:100) and `quadricZLinear_ne_zero` (:109), both modulo `QuadricLinearLattice` (:93 — a PARALLEL agent discharges it in `GSTQuadricLatticeDischarge.lean`; do NOT depend on that file; take the lattice gate as an explicit hypothesis binder where needed).

YOUR deliverable: for `m < p ≤ 2m` (p ≠ m automatic), a codimension-p cycle `Z p` with `Z p ≠ 0`.

## READ FIRST
1. `research/records/FRONT-G5Z-route-map.md` — the successor design (the mixed-section family).
2. `GSTQuadricTruncationTower.lean` — the linear family pattern (your file's structural template).
3. `GSTHyperbolicPrimality.lean` — THE PRIMALITY KEYSTONE (§0-§3 GREEN): the hyperbolic form restricted to a head-tail pair set is hyperbolic; primality of the restricted form. READ THE WHOLE FILE.
4. `GSTQuadricSeeds.lean` — `quadSidePoint` (:325-403, the Proj point of a side ideal), `quadSideIdeal_isPrime`, the `codimensionPointCycle` pattern (:455-492), `CodimensionPoint`, `quadricScheme`.
5. `GSTFiniteLinePointAlgebra.lean` — `codimensionPointCycle_ne_zero` (:1401-1408, the green nonvanishing receipt), `CodimensionPoint`, the coheight templates.

## THE DESIGN (from the route map)
For `m < p ≤ 2m`: the kept-set K ⊆ Fin(2m+2) of size p + 2 containing r ≥ 2 complete hyperbolic PAIRS {j, 2m+1−j} plus f free singletons (2r + f = p + 2; e.g. r = 2, f = m − 1 for p = m + 1; r = m + 1, f = 0 for p = 2m = the whole quadric). Kill the variables outside K; the section is the hypersurface {F|_K = 0} ⊂ ℙ(K) of dimension |K| − 2 = p. The generic point of the prime ideal (killed variables + the restricted form) is the coheight-p point; the unit cycle at it is Z p.

- CONSTRUCTIVE kept-set: define it by explicit Fin-arithmetic, uniformly in p (e.g. keep complete pairs {j, 2m+1−j} for the first r indices plus the first f free head variables). Verify against the form: `quadricForm m = Σ_{j=0}^m X_j * X_{2m+1−j}` (`GSTQuadricAnalytification.lean:89-92`, `GSTQuadricRing.lean`) — cross terms with killed partners read 0, so the restricted form is the hyperbolic form on the kept pairs.
- PRIMALITY: the section ideal (killed variables + the restricted form) is prime — via `GSTHyperbolicPrimality`'s machinery (the restricted form on ≥ 2 complete pairs is prime in the kept polynomial ring). Mirror how `quadSideIdeal_isPrime` handles the side ideal if the ideal must be a homogeneous ideal of the quadric quotient.
- COHEIGHT = p: the chain war — the same side-retraction route as the lattice battle (a PARALLEL agent discharges the ruling/linear lattices; do NOT depend on that file). Take whatever lattice/coheight fact you need as an explicit named Prop-gate binder (mirror how `GSTQuadricTruncationTower` takes `QuadricLinearLattice` as a gate), and ALSO attempt the direct discharge via the same finite-line templates if you can close it.
- THE CYCLE: `quadricZMixed (m : ℕ) [NeZero m] {p : ℕ} (hp : m < p) (hp2 : p ≤ 2 * m) (…coheight gate…) : codimensionCycles (quadricWorld m).X p` — the unit cycle at the section's generic point (the `quadricZLinear` pattern verbatim: `codimensionPointCycle (quadricWorld m).X p ⟨point, coheight-proof⟩`).
- NONVANISHING: `quadricZMixed_ne_zero` — the `codimensionPointCycle_ne_zero` receipt verbatim.

The commander will assemble the full Z-family by case-split (`Z p := if h : p ≤ m then quadricZLinear m Q h else quadricZMixed m …`).

## STYLE LAWS
Full spellings, no `set`; the banked elaborator laws (`Ideal.mul_mem_left` right-factor; `Fin.ext` + val-rw beats simp; `omega`; show-bridges for defeq; `dif_pos`/`dif_neg` not `split`; local instance (priority := high+1) bridges for Module at variable indices); module docstring (Copyright (c) 2026. The HC-PROOF campaign; target; route with file:line citations; honesty ledger); `set_option maxHeartbeats 10000000`; `set_option maxRecDepth 1000000`; `noncomputable section`; opens mirroring `GSTQuadricTruncationTower.lean`; namespace `GSTQuadricMixedSections`; receipts (`#check` + `#print axioms`) at the end.

If a brick is genuinely missing: exhaust the corpus first (grep `coheight`, `IsPrime`, `span`, `HyperbolicPrimality`, `CodimensionPoint` patterns); then report it as a NAMED GAP with the exact blocker — never a silent sorry.
