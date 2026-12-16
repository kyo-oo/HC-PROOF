# BRIEF FRONT-G5Z — the lattice chain war (the ruling + linear lattices)

You are a Lean 4 strike agent in the HC-PROOF campaign (the Hodge conjecture
assault). Your Task ID: FRONT-G5Z.

## LAWS (absolute)
- Repo: `/home/z/hc-repo`, branch `research/gpt6-gst-hypothesis-part1-chow-square-20261110` (already checked out). Work ONLY in this repo.
- CI-ONLY Lean law: NEVER run lake/lean locally, NEVER git push, NEVER create axioms, NEVER use native_decide. You WRITE the .lean file; the commander pushes; GitHub Actions CI (Lean 4.33.0-rc2 + Mathlib) owns compilation.
- ZERO `sorry` in your delivered file. Every declaration fully proved.
- CORPUS-COMPOSITION LAW: only use names that exist in the repo's green files or Mathlib — every proof is a mapped composition of existing lemmas. Cite file:line at each use.
- Deliverable: `/home/z/hc-repo/GSTQuadricLatticeDischarge.lean` (complete, zero sorry). Your final message must return: (1) the lakefile.toml `[[lean_lib]]` block to append (name `GSTQuadricLatticeDischargeLib`), (2) the list of files your CI lane must watch, (3) risk sites.

## TARGET
(A) `quadricRulingLattice (m : ℕ) [NeZero m] : GSTQuadricSeeds.QuadricRulingLattice m` — the discharge of the coheight of both ruling points (= m).
(B) `quadricLinearLattice (m : ℕ) : GSTQuadricTruncationTower.QuadricLinearLattice m` — the coheight of every linear point (= p, p ≤ m).

Read the EXACT defs first and match them EXACTLY:
- `GSTQuadricSeeds.QuadricRulingLattice` (`GSTQuadricSeeds.lean:428`-ish — read the real file).
- `GSTQuadricTruncationTower.QuadricLinearLattice` (`GSTQuadricTruncationTower.lean:93`).

## READ FIRST (in this order)
1. `research/records/FRONT-G5Z-route-map.md` — the route map for this exact battle.
2. `GSTQuadricSeeds.lean` — the ruling points (`quadricRulingPointA/B` ~:325-428), the ideals (`quadricRulingIdealA`, `quadSideHomogeneousIdeal`, `quadSideIdeal`, `mem_quadSideIdeal_iff` :236, `quadSideRetraction` :220, `quadSidePoint` :325-403, the gate def :428, the seeds :455-492).
3. `GSTQuadricRulingLattice.lean` — the three GREEN BRICKS you build on: `quadSideRetraction_ker` (:58, the retraction's kernel IS the ruling ideal), `quadComap_isPrime` (:76, comap of a side prime is prime), `quadComap_le_of_ruling` (:105, every comap contains the ruling ideal).
4. `GSTQuadricTruncationTower.lean` — the linear family pattern: `quadLinearKept` :58, `quadLinearKept_isotropic` :70, `quadLinearPoint` :80, `QuadricLinearLattice` :93, `quadricZLinear` :100, `quadricZLinear_ne_zero` :109, `quadLinearKept_top` :65 (`quadLinearKept m m = quadSideA m`, rfl).
5. `GSTFiniteLinePointAlgebra.lean` — THE FINITE-LINE TEMPLATES: grep for `lineGenericPoint_coheight`, `coheight`, `strictMono`, `span`, `IsPrime`, chain lemmas — the line world solved the SAME coheight-chain problem; mirror its lemmas.
6. `GSTQuadricSmoothness.lean` — `quadPartner`/`quadPairIndex` machinery if needed.

## THE ROUTE (from the route map, commander-verified)
- THE LOWER BOUND (coheight ≥ m): build the explicit comap chain `(0) ⊂ (X_{i₁}) ⊂ … ⊂ (X_{i₁},…,X_{i_k})` in the side polynomial ring `MvPolynomial {k : Fin (2*m+2) // quadSideA m k} ℂ`. Each step prime (variable ideals in a polynomial ring over a field — find the green corpus lemma; if absent, compose it: a principal ideal of a variable is prime because the quotient is again a polynomial ring over a field — grep Mathlib `Ideal.isPrime_of_isDomain` / `MvPolynomial` quotients, and the corpus for any primality-of-variable-ideal receipt the line world used). Each comap STRICT: the retraction `quadSideRetraction` is SURJECTIVE (find the receipt — grep `quadSideRetraction` in `GSTQuadricSeeds.lean`; if surjectivity is not stated, prove it: the side variables map back — check the def) and for surjective ring homs strictness reflects through comap (Ideal.map_comap_of_surjective + `quadComap_le_of_ruling` + `quadSideRetraction_ker`). Transport through the finite-line coheight lemmas (the `lineGenericPoint_coheight` pattern verbatim).
- THE UPPER BOUND (coheight ≤ m): every strict chain of primes above the ruling ideal comaps (through the surjective retraction) to a strict chain of primes in the side ring strictly below the maximal variable ideal; the polynomial-ring dimension engine (the finite-line corpus — grep its dimension/Krull bound lemmas; the line world bounded chain length by the variable count) bounds its length by m.
- THE B-SIDE: either the verbatim twin at `quadSideB`, or the σ-transport: strike-140 GREEN `GSTQuadricRulingPointSwap.lean` has `quadricRulingPointSwap` (the involution σ : X_j ↦ X_{2m+1−j} exchanges the ruling points), and `GSTQuadricRulingAction.lean` has `quadricRulingInvolution_coheight` (:142-153, σ preserves coheight) — so coheight(A) = coheight(σ(A)) = coheight(B). VERIFY the names exist before using.
- THE LINEAR LATTICE: the same chain war at the general kept-set: `quadLinearPoint m p hp` is `quadSidePoint m (quadLinearKept m p) (quadLinearKept_isotropic m hp) …` — read `quadSidePoint`'s def in `GSTQuadricSeeds.lean` and mirror the ruling proof at the general kept-family (the ruling is the top case `quadLinearKept_top`). The coheight of the linear point at kept-set `quadLinearKept m p` is p by the SAME lower/upper route at the truncated variable family (the chain in the sub-side-ring ℂ[X₀..X_p]-ish).

## STYLE LAWS (banked elaborator laws — obey)
- Full spellings everywhere; no `set`-replacements; local instance bridges (`local instance (priority := high+1)`) when Module instances fail at variable indices.
- `Ideal.mul_mem_left`'s member is the RIGHT factor. `Fin.ext` + explicit val-rw BEATS simp for Fin equalities. `omega` for index arithmetic. `show`-bridges for defeq-crossings. `dif_pos`/`dif_neg` via simp only — never `split`.
- Module docstring: Copyright (c) 2026. The HC-PROOF campaign. The target, the route with file:line citations, the honesty ledger (zero sorry, zero new axioms, CI owns the kernel check).
- `set_option maxHeartbeats 10000000`, `set_option maxRecDepth 1000000`, `noncomputable section`, opens mirroring `GSTQuadricRulingLattice.lean`, namespace `GSTQuadricLatticeDischarge`, receipts (`#check` + `#print axioms`) at the end.

If a brick is genuinely missing: exhaust the corpus first (grep every lemma pattern); if truly stuck, report it as a NAMED GAP with the exact blocker in your final message — never a silent sorry.
