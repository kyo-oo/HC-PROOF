# W4 — Independent audit of the DIRECT SOURCE ALTERNATIVE (session 039, wave 1, assignment 4)

## Assignment
Audit, against Astra's source `cad235bd:GSTSUniversalRead.lean` ("UR" below), the proposal: take a read `q` with `q (α) ≠ 0` on a
Hodge class `α` and `q (cl z i) = 0` on a `Bank`, and force a NEW native class seen by `q` without a matched column and without the
chart Hodge statement. Items (1) a/b/c verify Astra's facts, (2) decides alternative-vs-Hodge, (3) kills the mixed case,
(4) audits the scalar test, (5) lists hidden assumptions. Paper only; nothing was compiled (no toolchain in this sandbox).

## Answer in one sentence (Label)
**HODGE-STRENGTH**: a read that vanishes on a `Bank` vanishes on EVERY native cycle (`Bank.determines`), so "a native cycle seen by `q`"
exists for every blind-but-seeing `(q, α)` **iff** `rationalHodgeSubspace ≤ range cl` — i.e. iff the second disjunct of
`native_alternative` is empty; the direct source is not an alternative, it is that disjunct. The mixed case is impossible (3 lines), the
scalar test needs no matched column but is a faithful "does not kill `B`" test only for letters `r ⊗ y` (counterexample for general letters).

## Exact statements relied on (file:line, quoted)
* UR:28-31 `structure Bank {n : ℕ} (z : Fin n → Z) : Prop where physical : ∀ i, z i ∈ pulseSet V p ∧ ReducedPair V p (z i)` /
  `determines : ∀ P : Submodule ℚ E, (∀ i, H.cycleClass p (z i) ∈ P) → LinearMap.range (H.cycleClass p) ≤ P`.
* UR:33-35 `theorem build […] : ∃ z : Fin dA → Z, Bank H p z` (bank with exactly `dA = finrank ℚ (range cl)` entries).
* UR:90-97 `uniform (hz : Bank H p z) (D : Module.End ℚ E) (gap : ∀ W, ∃ y : Z, (realizedWordPair W).cohomologyOperator (H.cycleClass p y) ≠ D (H.cycleClass p y)) : ∃ F, F (readout H p z D) = 1 ∧ ∀ W, F (readout H p z (realizedWordPair W).cohomologyOperator) = 0`.
* UR:128-131 `theorem chart [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (hz : Bank H p z) : (∃ C, C.IsKrylovCyclic) ∨ (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)) ∨ ∃ b c g F, Blocked H p z b c g F`.
* UR:169-176 `whole_chart` (adds `[FiniteDimensional ℚ (range cl)]`, `obtain ⟨pulses,hp⟩ := build H p`), UR:298-311 `native_alternative`.
* UR:239-247 `structure SilentLine (B c : Z) (g : E →ₗ[ℚ] ℚ) : Prop where output : H.cycleClass p c ∈ U ∧ H.cycleClass p c ≠ 0; unitRead : g (H.cycleClass p B) = 1; zeroRead : g (H.cycleClass p c) = 0; outside : H.cycleClass p B ∉ Submodule.span ℚ {H.cycleClass p c}; killed : ∀ W : RealizedCorrespondenceWord V H p, (∀ i, (realizedWordPair W).cohomologyOperator (H.cycleClass p (z i)) ∈ Submodule.span ℚ {H.cycleClass p c}) → (realizedWordPair W).cohomologyOperator (H.cycleClass p B) = 0`.
* UR:223-234 `line_action … (line : ∀ i, A (H.cycleClass p (z i)) ∈ Submodule.span ℚ {y}) : A (H.cycleClass p (fluxCycle H p z F y)) = F (readout H p z A) • y`; UR:249-269 `extract_cycle`.
* `GSTClassicalHodgeFiberedCosmology.lean:44-47` `abbrev ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)`;
  `GSTStratificationGate.lean:115-118` `def ChartHodgeStatement V H p : Prop := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* `GSTGeometricRealizationStage2G.lean:126-137` `structure HodgeBigradedBettiData V where analytification; hodgeBigrading; cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)` — three fields, no axiom on `cycleClass`.
* `GSTClassicalHodgeAtomicAnnihilator.lean:36-40` `exists_linearFunctional_separating_submodule (W : Submodule ℚ M) (x : M) (hx : x ∉ W)`.
* `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:113-119` `nativeOperator K p := (compactCyclePresentationLinearEquiv V.X p).toLinearMap.comp ((K.presentationOperator p).comp (compactCyclePresentationLinearEquiv V.X p).symm.toLinearMap)`; `:231-237` `RealizesAmbientOnPoints K T : ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`.
* `GSTClassicalHodgeFiniteClosedCorrespondence.lean:120-148` `targetAtomPresentation K p z := if coheight (K.right z) = p then Finsupp.single ⟨K.right z, _⟩ (pointResidueWeight K.right z) else 0`; `transition K p x := (K.leftFiberFinset x.1).sum (K.targetAtomPresentation p)`; `nativePointImage K p x := realizeFiniteCodimensionPresentation V.X p (K.transition p x)`.
* `GLMProposed/GLMJanAcceptance.lean:67-78` `AcceptanceTarget H p := ∀ α ∈ U, ∀ q, q α ≠ 0 → ∃ Z, q (H.cycleClass p Z) ≠ 0` and `acceptanceTarget_iff_chartHodgeStatement` (session 037, CI green).
* `GSTSWordFusion.lean:626-641` `failure_split […] (a) (ha : cl a ∈ U) (hz : cl a ≠ 0) (fail : ¬ ∃ C, C.seedCycle = a ∧ C.IsKrylovCyclic) : (∃ α : ClassicalHodgeFiber, α.val ∉ range cl) ∨ ∃ b c g, cl b ∈ U ∧ cl b ≠ 0 ∧ cl c ∈ U ∧ cl c ≠ 0 ∧ … ∧ ∀ W, ∃ x : CodimensionPoint, …`.

## Result

### (1a) `Bank.determines` ⇒ the bank classes span `A := range (H.cycleClass p)` — CONFIRMED
Take `P := Submodule.span ℚ (Set.range (fun i => H.cycleClass p (z i)))`. Each `cl (z i) ∈ P` (`Submodule.subset_span ⟨i, rfl⟩`), so
`determines P` gives `A ≤ P`; each `cl (z i) ∈ A` and `A` is a submodule, so `P ≤ A`. Hence `A = span ℚ {cl (z i) | i}`. (`all_cycles`, UR:75-88, is
the same fact with `P := ker (A − B)`.) Extra finding: for the bank produced by `build` (`Fin dA → Z`, UR:33-51) the `dA` classes are automatically
LINEARLY INDEPENDENT — `dA` vectors spanning a space of rank `dA` — which closes W3's "unverified" row; a general `Bank` with `n > dA` entries may repeat classes.

### (1b) `native_alternative` is `whole_chart` + `extract_cycle`; disjunct 2 IS "a Hodge class outside `A`" — CONFIRMED
UR:302 `obtain ⟨pulses,hp,caseSplit⟩ := whole_chart H p`; UR:304 `rcases caseSplit with ok|miss|⟨b,c,g,F,h⟩`; UR:307
`exact Or.inr (Or.inr ⟨_,c,g,extract_cycle H p pulses b c g F h⟩)`. Disjunct 2 is `∃ α : ClassicalHodgeFiber V H p, α.val ∉ range cl`;
since `ClassicalHodgeFiber = rationalHodgeSubspace` it is literally `¬ ChartHodgeStatement V H p`, and `α.val ≠ 0` is automatic (`0 = cl 0 ∈ range cl`).
Hypotheses: `hz : Bank`, two finite-dimension instances. No disjunct assumes its own conclusion.

### (1c) `SilentLine.killed` is the only obstruction — CONFIRMED-WITH-CAVEAT
`killed` gives the NECESSARY condition: a word with `W.op (cl B) ≠ 0` has some bank response off the line `ℚ • cl c` (contrapositive). It is
not SUFFICIENT: an off-line response does not imply `W.op (cl B) ≠ 0` (explicit letter in (4)). Moreover `killed` is derived from the stronger
`Blocked.silent` (`F` vanishes on the readout of EVERY realized word) via `line_action`; `extract_cycle` then forgets `F`. The real content of
the third branch is therefore `gap` (UR:91-92): NO realized word agrees with `g ⊗ cl c` on native cycles — i.e. `¬ PointIdentityToWord` at `(g, c)` (W6).

### (2) The direct source is the Hodge statement — HODGE-STRENGTH (PROVED-PAPER, pure linear algebra)
Write `A := range cl`, `U := rationalHodgeSubspace (H.hodgeBigrading p)`, `E* := E →ₗ[ℚ] ℚ`, fix a `Bank z`.
**Lemma 1 (blindness spreads).** If `q (cl z i) = 0` for all `i` then `q (cl Z) = 0` for every native `Z`: `q` is linear, vanishes on the
generators of `span {cl z i} = A` (1a), hence on `A`. Consequently `α ∉ A` whenever `q (α) ≠ 0`: the blind-but-seeing case IS disjunct 2.
**(D)** "for every `q ∈ E*`, `α ∈ U` with `q (α) ≠ 0` and `q (cl z i) = 0 ∀ i`, there is a native `Z` with `q (cl Z) ≠ 0`."
By Lemma 1 the conclusion of (D) is false under its own hypothesis, so (D) holds **iff no such `(q, α)` exists**, i.e. iff there is no
`q ∈ E*` with `q|_A = 0` and `q (α) ≠ 0` for some `α ∈ U`, i.e. iff `U ≤ A` — `ChartHodgeStatement V H p`. (D) is not weaker; it is not even
a different statement.
**(D_S)** Drop the blindness clause and restrict the classes seen to `S ⊆ U`: "∀ q ∈ E*, ∀ α ∈ S, q (α) ≠ 0 → ∃ Z, q (cl Z) ≠ 0".
Claim: **(D_S) ⟺ `span ℚ S ≤ A`**, with NO bank needed. (⇐) `α ∈ S ⊆ A` gives `Z` with `cl Z = α`, so `q (cl Z) = q (α) ≠ 0`.
(⇒) If `α ∈ span S \ A`, pick `q` with `q|_A = 0`, `q (α) ≠ 0` (separating functional for the submodule `A`, or `Submodule.exists_dual_map_eq_bot_of_notMem`);
write `α = Σ_j s_j α_j`, `α_j ∈ S`; `Σ_j s_j q (α_j) = q (α) ≠ 0` so some `q (α_j) ≠ 0`, yet `q (cl Z) = 0 ∀ Z` — (D_S) fails.
With `S = U` this is exactly `GLMJanAcceptance.acceptanceTarget_iff_chartHodgeStatement` (re-derived; CI green in 037). The "bank" plays no role:
dropping `determines` (a known list that does not span) turns (D) into "grow the list until `α` is hit", which is what `build`/`saturate`
(`GSTSNativeFlux.lean:312-318`) do, and it succeeds iff `α ∈ A`.
**The only genuinely weaker statement** restricts the READS to a class `Q ⊆ E*`:
(D_S,Q) "∀ q ∈ Q, ∀ α ∈ S, q (α) ≠ 0 → ∃ Z, q (cl Z) ≠ 0" **⟺ `span S ≤ (Q ∩ A^⊥)^⊥`** (same two arguments; for `Q = E*` the right side is `A`
because the algebraic double annihilator of a subspace is itself). Every weaker "direct source" is of this shape: a claim that no `Q`-read
vanishing on `A` kills a Hodge class in `S`. For pairing reads `Q = {⟨·, cl Θ⟩}` it is a Hodge statement at the complementary grade (W7 (c)).
**Verdict:** forcing a new native class seen by a bank-blind `q` is IMPOSSIBLE without the chart Hodge statement; the "direct source
alternative" is that statement in disguise. Label: HODGE-STRENGTH.

### (3) The mixed case is impossible — CONFIRMED (3-line proof, PROVED-PAPER)
Suppose `q ∈ E*`, `α ∈ U ∩ A`, `q (α) ≠ 0`, `q (cl z i) = 0 ∀ i`.
1. By (1a), `A = span ℚ {cl (z i) | i}`.
2. `q` is linear and vanishes on those generators, so `q` vanishes on their span: `q|_A = 0`.
3. `α ∈ A`, so `q (α) = 0` — contradiction. ∎
(For a LIST `q : Fin n → E*` apply this to each `q i`: blind on the bank ⇒ blind on `A` ⇒ blind on every Hodge class inside `A`.)
Consequence: every Hodge class INSIDE `A` already has the form `Σ_i λ_i • cl (z i)`, so no "new native class" is needed or possible there;
the whole question lives on `U \ A`, where (2) applies. **Astra's `F`-separation confirms the slogan.** `uniform` (UR:90-97) assumes `gap`:
`D` disagrees with every realized word on some native cycle; then `readout D ∉ responses` (if it equalled `readout W`, `all_cycles` would give
agreement everywhere), and `exists_linearFunctional_separating_submodule` returns `F` with `F (readout D) = 1`, `F (readout W) = 0 ∀ W`.
Independence of the bank classes only makes the readout detect agreement ON `A`; it says nothing about which lists in `Fin n → E` are readouts
of realized words — `responses` (UR:60-73) is a proper submodule whenever `gap` holds. CONFIRMED: independence of bank inputs ≠ every response possible.

### (4) The scalar test — PROVED-PAPER for `r ⊗ y`; FALSE for general letters; no matched column needed
Setup (brief): `q : Fin n → E*`, `y = cl c ≠ 0`, `B := Σ_i (q i y) • z i`, so `cl B = Σ_i β_i • cl (z i)` with `β_i := q i (y)`. For ANY operator
`T`: `T (cl B) = Σ_i β_i • T (cl (z i))` (linearity — this is all `B` is). Scalar `σ(T) := Σ_i q i (T (cl (z i)))`.
**Rank-one case.** If `T = r ⊗ y` then `T (cl (z i)) = r (cl (z i)) • y`, so `σ(T) = Σ_i r (cl (z i)) • q i (y) = r (Σ_i β_i • cl (z i)) = r (cl B)`,
and `T (cl B) = r (cl B) • y = σ(T) • y`. Hence for `T = r ⊗ y`: **`σ(T) ≠ 0 ⟺ T (cl B) ≠ 0`**, and `σ(T)` is the coefficient of `T (cl B)` on `y`.
**On-line case.** If all `T (cl (z i)) ∈ ℚ • y`, say `= t_i • y`, then `T (cl B) = (Σ_i β_i t_i) • y` and `σ(T) = Σ_i t_i • q i (y) = Σ_i β_i t_i`:
again `σ(T) = coefficient`. So for a REALIZED word on the line, `killed` forces `σ = 0`; a realized letter with `σ ≠ 0` necessarily has an
off-line bank response.
**General letters: `σ(T) ≠ 0` does NOT imply `T (cl B) ≠ 0`.** Worked 2-dimensional example, `X = P¹×P¹`, `p = 1`, `E = ℚ h ⊕ ℚ v`
(`h = [{t}×P¹]`, `v = [P¹×{s}]`), bank `z 1 = H` (class `h`), `z 2 = V` (class `v`) (W3 §5: `determines` holds). Take `c = H`, `y = h`,
`q 1 = v*`, `q 2 = h*`. Then `β = (v* (h), h* (h)) = (0, 1)`, `cl B = 0·h + 1·v = v`, so `B = V` and `cl B = v ∉ ℚ h = ℚ y` ✓ (nondegeneracy supplied).
`σ(T) = v* (T h) + h* (T v)`.
* `R` = graph of `φ₂ : (x, y) ↦ (c, y)` (realized by `graphRealized`; point action `h ↦ 0, v ↦ h`, W3/W6): `T = v* ⊗ h = r ⊗ y` with `r = v*`.
  `σ = v* (0) + h* (h) = 0 + 1 = 1 ≠ 0`; `T (cl B) = T v = h ≠ 0`. A realized letter with nonzero scalar that does NOT kill `B`. ✓
* `R'` = graph of `φ₁ : (x, y) ↦ (x, c)` (point action `h ↦ v, v ↦ 0`): `T' = h* ⊗ v`. `σ' = v* (v) + h* (0) = 1 ≠ 0`, but
  `T' (cl B) = 0 • T' h + 1 • T' v = 0`. **Nonzero scalar, yet `B` is killed** (its first response is off the line, `killed` does not apply, and `B` dies anyway).
So the brief's sentence "a letter with nonzero scalar is a realized word that does NOT kill `B`" is TRUE for `T = r ⊗ y` and FALSE in general;
the scalar test certifies "not silent for `q`" (i.e. `q` is not an Astra-blocking `F`), and certifies "does not kill `B`" only when the letter is
rank-one along `y`.
**Matched column: NOT needed.** The bank is fixed before `R`; `R` is any realized carrier; its point action is whatever
`RealizesAmbientOnPoints` computes from `nativePointImage` (right residue weights over the left fibre), and `σ` is then computed, not prescribed.
In the example `σ` was evaluated from the geometry of two projections; nothing was assumed to be hit.
**What the test can and cannot escape.** If `gap` holds for some `D` then `uniform` produces `F` silent on all words, and for the list
`q i := F ∘ slot i` (which is exactly Astra's `B = fluxCycle F y`, UR:214-216) the scalar is `F (readout T) = 0` for EVERY realized `R`. The scalar test
therefore cannot succeed against an inhabited `Blocked`; succeeding for some other `q` only shows that `q` is not blocking. It is non-vacuous
exactly when some `r ⊗ y`-typed letter is realized at `(r, c)` — the `PointIdentityToWord` supply of W6 — and on `P¹×P¹`, `p = 1`, it succeeds for every `q`
because all four matrix units are realized (W3 §5).

### (5) Hidden assumptions found (file:line)
1. **`cycleClass` is a free field** — `GSTGeometricRealizationStage2G.lean:126-137`. Nothing ties `cl (codimensionPointCycle x)` to the honest
   `[W_x]`; `RealizesAmbientOnPoints` (`…Operator.lean:231-237`), `probe_zero`'s `atoms`, `failure_split`'s point gap and the scalar test are all
   relative to the free `cl`. "Honest `cl (pt x) = [W_x]`" is a G0-C input, not a theorem (W2 G8, W6 §4).
2. **Hodge-ness of cycle classes** — `range cl ≤ U` is NOT a field (`Stage2G.lean:126-137`). Astra never assumes it globally: `inside` (UR:144-145) is
   derived for the single `a` with `cl a = α ∈ U`, and `Blocked.input/output` (UR:114-115) inherit `cl b, cl c ∈ U` as DATA from `failure_split`
   (`GSTSWordFusion.lean:626-641`), which takes `ha : cl a ∈ U` as a hypothesis. `SilentLine` needs only `cl c ∈ U ∧ ≠ 0`. `licensed`
   (`GSTSOriginalWord.lean:19-21`: `∀ y ∈ U, A y ∈ U`) DOES assume Hodge preservation of the word — not used by `killed`.
3. **Point convention of `nativePointImage`** — `…FiniteClosedCorrespondence.lean:120-148`: one term per LEFT-FIBRE POINT weighted by the RIGHT residue
   degree only; no left multiplicity, no fibre length (W7 witness `{y² = x} ⊂ P¹×P¹`: true action `2·id`, owner's `1·id`). Exact for graph carriers.
   The brief's `R.geometry.nativeOperator p (z i)` (`…Operator.lean:113-119`, the presentation operator conjugated by
   `compactCyclePresentationLinearEquiv`) inherits this convention, so the scalar is computed in the owner's point-pushforward convention.
4. **Finite-dimension instances** — UR:128, 169, 298 and `GSTSWordFusion.lean:626` carry `[FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]` and
   `[FiniteDimensional ℚ (range cl)]`. Finite-dimensionality of `RationalSingularCohomology H.analytification (2 * p)` is a G0 input (the 037 record
   finding: `AnalytificationData` ties `space` to `X` only by a bijection).
5. **`Bank.physical`** (UR:29; `GSTSNativeFlux.lean:113-116`, `GSTNativeActualPulseRange.lean:24`): each entry is `0`, a point, or two points.
   Used by no algebraic step of `killed`/`line_action`; it only makes the bank "genuine pulses".
6. **Nondegeneracy of BOSS's `B`** — the brief ASSUMES `cl B ∉ ℚ • y`; for a general `q` this is `Σ_i (q i y) • cl (z i) ∉ ℚ y`, which is neither
   implied by `Bank` nor by `y ≠ 0` (e.g. `y`-dual `q` with `y ∈ A` gives `cl B = y`). Astra PROVES `outside` for her `B` from `unitRead`/`zeroRead`
   (UR:263-268). Also needed: `y ≠ 0` (else `r ⊗ y = 0` and `cl B = 0`).
7. **Forbidden token** — UR:18 `set_option maxHeartbeats 8000000` (BRIEF rule; GLM files may not carry it; Astra's file does).

## Lean file (if any)
None (paper audit). The 3-line proof of (3), Lemma 1 and (D_S) ⟺ `span S ≤ A` are Mathlib-only and would reuse
`GLMJanAcceptance.lean:50` `exists_functional_vanishing_on`; not written here (deadline).

## What remains (exact statement, every quantifier)
* Settled: (D) ⟺ (D_U) ⟺ `ChartHodgeStatement V H p`; mixed case impossible; scalar test faithful iff `T = r ⊗ y` or on-line.
* The only non-Hodge direct-source statements are (D_S,Q) for a proper read class `Q`, each equivalent to `∀ V H p, span S ≤ (Q ∩ (range cl)^⊥)^⊥`;
  for `Q` = pairing reads with Hodge classes of grade `n − p` this is Hodge at grade `n − p` (W7). OPEN: any `Q` for which this is provable without Hodge at some grade.
* The scalar test is non-vacuous at `(y, c)` iff `∃ r, r (cl B) ≠ 0 ∧ ∃ R : RealizedFiniteClosedCorrespondence V H p, ∀ x, cl (R.geometry.nativePointImage p x) = r (cl (pt x)) • y` — the carrier form of `PointIdentityToWord` (W6); OPEN on a general `V.X`.
