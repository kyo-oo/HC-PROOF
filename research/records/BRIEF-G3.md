# BRIEF FRONT-G3 — the honest homology of the quadric space (the war council)

You are the G3 war-council agent (Strategist disposition) in the HC-PROOF
campaign (the Hodge conjecture assault, Lean 4.33/Mathlib, CI-only).
Your Task ID: FRONT-G3.

## LAWS
Repo: `/home/z/hc-repo`, branch `research/gpt6-gst-hypothesis-part1-chow-square-20261110`. Read-only mission EXCEPT writing your design map + draft files. NEVER run lake/lean, NEVER git push. ZERO `sorry` in any .lean file you write (write only what you can fully prove; name the rest in the map).

## THE TARGET (the deepest front — the honest homology of the honest quadric space)
```
QuadricLiveHomology m : ∀ p, 0 < p → p ≤ 2*m → p ≠ m →
  Nontrivial ((singularChainsOf (quadricSpace m)).homology (2*p))
QuadricMiddleHomology m (GSTQuadricMiddlePair.lean:84-92) :
  ∃ zA zB : (singularChainsOf (quadricSpace m)).X (2*m), (closed zA) ∧ (closed zB) ∧
    (∀ r s w, f w = r•zA + s•zB → r = 0 ∧ s = 0)
```
where `quadricSpace m` (`GSTQuadricAnalytification.lean:147-169`) = the isotropic cone `{x : Fin(2m+2) → ℂ // aeval x (quadricForm m) = 0 ∧ x ≠ 0}` modulo the ℂ*-scaling setoid (`x ~ c•x`, `c ≠ 0`), with the QUOTIENT topology (`TopologicalSpace.coinduced` through `Quotient.mk`), packaged `TopCat.of`. The form: `quadricForm m = Σ_{j=0}^m X_j * X_{2m+1−j}` (the split hyperbolic form — `GSTQuadricAnalytification.lean:89-92`).

WHAT THE CONSUMERS NEED: ML-2 (`GSTNonzeroCohomologyOfHomology.lean:229`, `exists_nonzero_cohomology_of_nontrivial_homology`) turns Nontrivial homology into nonzero cohomology — G3 is the SUPPLY side. The gates feed `GSTQuadricFinalAssembly.lean` (`QuadricLiveHomology` :96, and the α β hαβ middle pair via `GSTQuadricMiddlePairPart2.lean` from `QuadricMiddleHomology`).

## READ FIRST
1. `research/records/FRONT-G3-route-map.md` — the previous council's map (5 routes with blockers; the commander's analysis below supersedes parts of it).
2. `GSTQuadricMiddlePair.lean` (the middle gate + separators, green) and `GSTNonzeroCohomologyOfHomology.lean` (ML-2).
3. The MV engine: grep `mvShortComplex_shortExact`, `mvHomologyIso`, `mvHomologyIso_succ` (HamSandwich/SphereOddDegree/... directories) — the engine is FULLY GENERIC (any space, any 2-open cover, ℚ). Read the exact interface (what shape of inputs it consumes: opens? maps? the SES?).
4. `HamSandwich/SphereOddDegree/AlgebraicTopology/SphereSuspensionTowerFromMVQ.lean` (:47-49 `sphereTopHomologyIso_unconditional_Q : H_n(S^n;ℚ) ≅ ℚ`) — HOW the tower was built (the MV step, the covers, the deformation retracts — the corpus's one successful homology computation; your route must clone its architecture).
5. `GSTQuadricPathJoined.lean` (the G2 file — GREEN `quadricSpacePathJoined`) — how continuity/paths on the QUOTIENT space were handled (the hub technique, Path-producing noncomputable defs, the homotopy-on-quotient discipline) — your MV route needs the same quotient-continuity discipline.
6. `GSTQuadricHodgeData.lean` §4 (what the closure does with the classes — the rank-one atlas pattern).

## THE COMMANDER'S ANALYSIS (verify, correct, build on it — do NOT re-derive from scratch)
- The classical answer: H_k(Q_{2m};ℚ) = ℚ for even k ∈ [0, 4m], k ≠ 2m; H_{2m} = ℚ²; 0 otherwise. (Cell structure: complex dims 0..m−1 one each, m TWO, m+1..2m one each.)
- THE COVER U_A ∪ U_B (head ≠ 0, tail ≠ 0 — both open in the quotient; they cover since x ≠ 0): U_A deformation-retracts to the A-ruling ℙ^m via the explicit slide [h : t] ↦ [h : s•t] (STAYS in the cone: the form is bilinear, q(h, s•t) = s·q(h,t) = 0; the homotopy must descend to the quotient — check how the G2 file handled quotient-homotopies). U_B mirror. U_A ∩ U_B = the MIXED LOCUS M = {h ≠ 0, t ≠ 0, Σ_j h_j·t_{m−j} = 0}.
- M's structure: the ℂ*-bundle over the incidence variety I = {(ℓ, m) ∈ ℙ^m × ℙ^m : ℓ ⊥ m} (fiber over (ℓ,m): the classes [λh : μt] ≅ ℂ*). For m = 1: Q_2 ≅ ℙ¹ × ℙ¹ (the twisted Segre [u,w] ↦ [u₀w₀ : u₀w₁ : u₁w₀ : −u₁w₁], form X₀X₃ + X₁X₂) and M ≅ (ℙ¹ ∖ {two points}) × ℙ¹ ≃ ℂ* × S² — the m=1 MV CLOSES with all maps explicit: U_A ≃ ℙ¹, U_B ≃ ℙ¹, M ≃ S¹ × S²; the LES gives H₂(Q₂) = ℚ² and H₄(Q₂) = ℚ.
- For general m: M is NOT a product — the U_A∪U_B route needs H_*(M) plus the inclusion maps — the commander's verdict: BLOCKED without a new idea.
- The sub-quadric induction (affine chart ℂ^{2m} ∪ the divisor C_proj(Q_{2m−2})): the divisor = the PROJECTIVE cone = (for m ≥ 2, Q' connected) the one-point compactification of Q' × ℂ ≅ Σ²(Q') (the double suspension). A neighborhood retraction V ≃ C_proj(Q') needs a tubular deformation that is NOT naive (scaling x_0 alone breaks the quadratic equation) — BLOCKED in general.
- The ℂP^m MV LADDER (clean, mapped): ℂP^m = U ∪ V with U := {z₀ ≠ 0} ≅ ℂ^m ≃ * (the chart) and V := {max_{i≥1} |z_i| > |z₀|/2} (open, contains the hyperplane {z₀ = 0}); V retracts to ℂP^{m−1} by the slide [t·z₀ : z₁ : … : z_m] (THIS slide preserves the projective class — the whole vector is scaled ✓); U ∩ V ≅ {w ∈ ℂ^m : max |w_i| > 1/2} ≃ S^{2m−1} (the radial retraction). The LES ⟹ H_{2p}(ℂP^m;ℚ) = ℚ by induction on m. This delivers H_*(ℙ^m) — needed for the U_A/U_B pieces — but the quadric step still needs M.
- YOUR JOB: find the route that closes H_{2p}(Q_{2m}) ≠ 0 for ALL m ≥ 1 (and the middle rank-2) inside Lean 4.33 + this corpus. Consider: (a) whether M has a cleaner description than the commander found (re-examine: M as an S¹-quotient, as a bundle, its retracts); (b) any 2-cover whose pieces are spaces with known homology; (c) proving the needed nontriviality via explicit cycles + separating functionals (the middle-pair separator pattern — GSTQuadricMiddlePair.lean §2 — needs non-boundary witnesses); (d) the MV engine's EXACT interface (what it consumes; maybe it takes a SES of chain complexes you can build differently than via opens); (e) any structure the commander missed (a clever self-map/fibration of Q with fibers ℂP^p; the eigen-decomposition; the ℂ*-moment structure; the graph parametrization [h : t] ↦ ([h], [t]) with fibers ℙ¹ over the incidence).
- ALSO evaluate: the QUOTIENT-SPACE CONTINUITY discipline (the MV engine needs opens + chain-level exactness — how did the sphere tower feed it? mirror that).

## YOUR DELIVERABLES (write these files)
1. `/home/z/hc-repo/research/records/FRONT-G3-execution-map.md` — the war map: the chosen route(s), the exact MV-engine interface quotes (file:line), the covers, the retracts, the LES bookkeeping plan, the induction design (the m=1 base vs the general-m step), the quotient-continuity lemmas needed (with the G2 file's patterns), the per-strike file plan (which Lean files, which declarations, in what order), the risk sites, and the honest verdict on the total strike count.
2. `/home/z/hc-repo/GSTQuadricSpaceMVPrep.lean` — the first executable phase that is route-independent: the explicit two-open cover of `QuadricSpace m` (U_A := the head-nonzero open, U_B := the tail-nonzero open — as `TopologicalSpace.Opens` of the quotient space: prove they are open, they cover, the membership receipts), the inclusion/retraction data, whatever the MV engine's interface demands as inputs — ALL FULLY PROVED (zero sorry, only existing corpus names + Mathlib; if you cannot prove something, leave it out and name it in the map).
3. Optionally `/home/z/hc-repo/GSTProjectiveSpaceHomology.lean` DRAFT (the ℂP^m MV ladder) IF the ladder is part of your chosen route — same zero-sorry discipline for what you include.

## FINAL MESSAGE
The chosen route in 10 lines, the MV engine's exact interface (quoted), the strike plan, the blockers that remain, the file inventory.
