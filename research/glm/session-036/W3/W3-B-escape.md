# W3-B — Escape from an old orbit, and the source-window files

Wave 3, pair B. Integration head `d3b23085` on `glm53/universal-gst-word`; repo read only through `git`/`rg`/Read, no `lake`/`lean` run. Target (unchanged): `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` (GSTHodgeProofSpine.lean:15-16) for `canonicalGenuineFamilyOf inp` (GSTCanonicalGenuineFamily.lean:296-299); `NativeGSTSingleFoldOrbitLaw V H := ∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (GSTHodgeSingleHypothesisOrbitCore.lean:29-34); `IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123-125).
Scratch: `/tmp/w3b/w3b.py` (`python3 -I`, exact `Fraction` arithmetic, no repo code executed). GLM-PROPOSED Lean: `glm/lean/GLMPairW3B.lean` (header GLM-PROPOSED, UNCHECKED).

## 0. Answer

**The escape re-expresses a supplied nonzero commutator reading; it constructs nothing new.**

* `order_escape`/`native_escape` (GSTQuantaFluxEscape.lean:48-69, :76-98) take as hypotheses two challenger certificates `F`, `G`, the two commutation facts `f : Across C.hodgeOperator F.hodgeOperator`, `g : Across C.hodgeOperator G.hodgeOperator`, and the nonzero commutator reading `live : F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed)`. All five are SUPPLIED-NO-CONSTRUCTOR. No file in the repo produces a triple with `live`.
* The conclusion is an OR: `W = F ∨ W = G` with `W.hodgeOperator C.seed ∉ span ℚ (range C.hodgeOrbit)`. The escaped vector is the raw image of ONE supplied word at the OLD seed; it is not the commutator. The commutator only certifies that one of the two images is not a "central read" of the seed.
* The conclusion IS a statement about `codimensionCycles`/`cycleClass`: `H.cycleClass p ((realizedWordPair W.word).cycleOperator C.seedCycle) = (W.hodgeOperator C.seed).val` (:82-83). So a native codimension-p cycle is named whose class is outside the OLD span. Its class is still inside `range (H.cycleClass p)` (every native class is), so it is new relative to the old orbit, not relative to the algebraic part.
* The premise forces the old certificate to fail the target: `live` (with `f`, `g`) implies `¬ C.IsKrylovCyclic` (the escaped vector lies in the Hodge fibre outside the span). Nothing toward a cyclic certificate is produced.
* In the ℚ³ witness world with the licensed words `c•1 + a•X + b•Y`, the licensed algebra is commutative, so `live` is false for every pair at every vector: the test is vacuous there. An escape by another licensed letter exists (`Y 1 = y ∉ span{1,x}`) but `X` and `Y` commute, so the test cannot see it (§3).
* The owner's record says the same: "native_escape composes actual realized word with existing seed, separates old span; not a source outside A_alg" (research/proof-assembly/gst-auto-runs/2026-12-31-0523-ist.md:108) and "if old span=A_alg proper in true Hodge, every real native class-natural word preserves A_alg, so all genuine challenger outputs inside and central_read implies no order escape. No universal argument from iterative order tests alone." (same file, :123).

## 1. Every theorem, with every hypothesis classified

Legend. CONSTRUCTED = produced inside the proof, or a structural hypothesis discharged definitionally at the call site. SUPPLIED-NO-CONSTRUCTOR = hypothesis nothing in the file produces. TARGET-IN-DISGUISE = hypothesis equivalent to the target or to its Hodge conclusion (equivalence cited). Compiled roots at `d3b23085` (lakefile.toml `GSTQuantaFluxNativeResearchLib`): GSTQuantaFlux, GSTQuantaFluxSourceWindow, GSTQuantaFluxOrbit, GSTQuantaFluxEscape, GSTQuantaFluxPacketWindow. Not roots (headers say uncompiled): GSTQuantaFluxResidualOrder (:5), GSTQuantaFluxEndpoints (:5), GSTQuantaFluxActualPulseSource (:3-5).

### 1.1 GSTQuantaFluxEscape.lean

| line | name | statement | hypotheses |
|---|---|---|---|
| 17 | `Across` | `def Across (T U : Module.End ℚ A) : Prop := ∀ a, U (T a) = T (U a)` | — |
| 21-24 | `central_read` | `(T) (x : ℕ → A) (step : ∀ n, x (n+1) = T (x n)) (y) (hy : y ∈ Submodule.span ℚ (Set.range x)) : ∃ R : Module.End ℚ A, R (x 0) = y ∧ ∀ U, Across T U → Across R U` | `step` structural (instantiated `fun _ => rfl` at :90); `hy` CONSTRUCTED in use (from `by_cases` :54) |
| 48-69 | `order_escape` | `(T F G) (x) (step) (f : Across T F) (g : Across T G) (live : F (G (x 0)) ≠ G (F (x 0))) : F (x 0) ∉ Submodule.span ℚ (Set.range x) ∨ G (x 0) ∉ Submodule.span ℚ (Set.range x)` | `f`, `g` SUPPLIED-NO-CONSTRUCTOR (commutation with the old word); `live` SUPPLIED-NO-CONSTRUCTOR (nonzero commutator reading) |
| 76-98 | `native_escape` | `(C F G : RealizedCorrespondenceKrylovCertificate V H p) (f : Across C.hodgeOperator F.hodgeOperator) (g : Across C.hodgeOperator G.hodgeOperator) (live : F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed)) : ∃ W, (W = F ∨ W = G) ∧ H.cycleClass p ((realizedWordPair W.word).cycleOperator C.seedCycle) = (W.hodgeOperator C.seed).val ∧ (W.hodgeOperator C.seed ∉ Submodule.span ℚ (Set.range C.hodgeOrbit)) ∧ (∀ n, ¬ MatchAt C (W.hodgeOperator C.seed) n) ∧ ∃ q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ, q (W.hodgeOperator C.seed) ≠ 0 ∧ ∀ i, q (C.hodgeOrbit i) = 0` | `C F G` supplied data, no constructor in file; `f`, `g`, `live` SUPPLIED-NO-CONSTRUCTOR; `W` CONSTRUCTED (chosen from {F,G} at :88-93); `q` CONSTRUCTED (:94-95, `GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule`, GSTClassicalHodgeAtomicAnnihilator.lean:36-42) |

### 1.2 GSTQuantaFluxResidualOrder.lean (draft, :5 "full imported-dependency compile pending")

| line | name | statement | hypotheses |
|---|---|---|---|
| 28-32 | `orderedCycle` | `C F G ↦ (realizedWordPair F.word).cycleOperator ((realizedWordPair G.word).cycleOperator C.seedCycle)` : `codimensionCycles V.X p` | — |
| 34-41 | `orderedCycle_class` | `H.cycleClass p (orderedCycle C F G) = (F.hodgeOperator (G.hodgeOperator C.seed)).val` | none (two naturality rewrites) |
| 43-56 | `native_residual_order` | `(C F G) (ell : H^{2p} →ₗ[ℚ] ℚ) (live : ell ((F (G C.seed)).val − (G (F C.seed)).val) ≠ 0) : ell (H.cycleClass p (orderedCycle C F G)) ≠ 0 ∨ ell (H.cycleClass p (orderedCycle C G F)) ≠ 0` | `ell` supplied functional; `live` SUPPLIED-NO-CONSTRUCTOR |
| 60-73 | `residual_fiber_order` | `(C F G) (q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ) (live : q (F (G C.seed) − G (F C.seed)) ≠ 0) : ∃ ell : H^{2p} →ₗ[ℚ] ℚ, (∀ x, ell x.val = q x) ∧ (ell (cl (orderedCycle C F G)) ≠ 0 ∨ ell (cl (orderedCycle C G F)) ≠ 0)` | `live` SUPPLIED-NO-CONSTRUCTOR; `ell` CONSTRUCTED (:69 `LinearMap.exists_extend q`) |
| 78-99 | `residual_order_detects_atom` | `(C F G) (ell) (live) : ∃ x : CodimensionPoint V.X p, ell (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0` | `live` SUPPLIED-NO-CONSTRUCTOR |
| 103-136 | `native_cycle_support_read` | `(Z) (ell) (live : ell (H.cycleClass p Z) ≠ 0) : ∃ x, (Z.1 : AlgebraicCycle V.X ℚ) x.1 ≠ 0 ∧ ell (cl (codimensionPointCycle x)) ≠ 0` | `live` SUPPLIED-NO-CONSTRUCTOR |
| 138-150 | `residual_order_support_atom` | `(C F G) (ell) (live) : ∃ Z, (Z = orderedCycle C F G ∨ Z = orderedCycle C G F) ∧ ∃ x, Z.1 x.1 ≠ 0 ∧ ell (cl (pointCycle x)) ≠ 0` | `live` SUPPLIED-NO-CONSTRUCTOR |
| 153-159 | `orderLetters`, `orderTerm` | `orderTerm i := .act i (.act (!i) (.seed ()))`; `orderLetters F G : Bool → codimensionCycles V.X p →+ codimensionCycles V.X p` | — |
| 161-167 | `orderValue_true`, `orderValue_false` | `value (fun _ => C.seedCycle) (orderLetters F G) (orderTerm b) = orderedCycle C F G` (b = true) / `orderedCycle C G F` (b = false) | none (`rfl`) |
| 171-197 | `residual_order_window` | `(C F G) (ell) (live) (after : ℕ) : ∃ i : Bool, ∃ a ≥ after, ∀ m ≥ a + (code (orderTerm i) false true).length, ell (H.cycleClass p ((drive (fun _ : Unit => C.seedCycle) (orderLetters F G) ((code (orderTerm i) false true).map Prod.fst) (fun j => row (S m) (a+j)) (0,0)).2)) ≠ 0` | `live` SUPPLIED-NO-CONSTRUCTOR; window `a` CONSTRUCTED via `source_program_window` |

Header :8-9: "A supplied nonzero residual read is essential; it is not constructed."

### 1.3 GSTQuantaFluxSourceWindow.lean

| line | name | statement | hypotheses |
|---|---|---|---|
| 9-19 | `source_program_window` | `(z : I → A) (D : J → A →+ A) (read : A →+ K) (w : Term I J) (hread : read (value z D w) ≠ 0) (after : ℕ) : ∃ a ≥ after, ∀ m ≥ a + (code w false true).length, read ((drive z D ((code w false true).map Prod.fst) (fun j => row (S m) (a+j)) (0,0)).2) ≠ 0` | `hread` SUPPLIED-NO-CONSTRUCTOR (nonzero reading); window CONSTRUCTED (:15 `total_program`) |
| 21-27 | `source_hit_window` | same with `w := Term.seed i` and `(hread : read (z i) ≠ 0)` | `hread` SUPPLIED-NO-CONSTRUCTOR |

### 1.4 GSTQuantaFluxActualPulseSource.lean (draft, :3-5 "full legacy cone has not yet been directly checked")

| line | name | statement | hypotheses |
|---|---|---|---|
| 23-25 | `PulseCollection` | `{ Z | ActualGradePulse (e := V.projective.immersion) (g := V.structureMap) p (Z : AlgebraicCycle V.X ℚ) }` | — |
| 27-29 | `atom_mem` | `codimensionPointCycle V.X p x ∈ PulseCollection V p` | none; CONSTRUCTED from `actual_original_X_atom` (GSTNativeComplexGlobalEncoder.lean:36-39) |
| 31-35 | `actual_pulse_range_cover` | `LinearMap.range (H.cycleClass p) ≤ Submodule.span ℚ ((H.cycleClass p) '' PulseCollection V p)` | none; CONSTRUCTED |
| 37-40 | `actual_source_iff_hodge` | `SourceLaw H (PulseCollection V) ↔ EveryHodgeClassIsRationalAlgebraic H` | none. The right side is the Hodge conclusion that `closeAt` derives from the target (GSTHodgeProofSpine.lean:22-26): assuming `SourceLaw H (PulseCollection V)` is TARGET-IN-DISGUISE at the level of the conclusion (not of `GSTHypothesis`) |

### 1.5 GSTQuantaFluxEndpoints.lean (draft, :5 "full Hodge spine compilation pending")

| line | name | statement | hypotheses |
|---|---|---|---|
| 18-22 | `DetectAt` | `∀ (ell : H^{2p} →ₗ[ℚ] ℚ) (alpha), alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ell alpha ≠ 0 → ∃ Z ∈ P p, ell (H.cycleClass p Z) ≠ 0` (verbatim the `p`-summand of `GPS`, GSTGlobalPulseSeparation.lean:22-26) | — |
| 24-63 | `zero_component_pulse` | `(P) (hc : ∀ c : ZerothHomotopy ↥H.analytification.space, ∃ x : CodimensionPoint V.X 0, codimensionPointCycle V.X 0 x ∈ P 0 ∧ componentCohomologyZeroEquiv … (cl 0 (pointCycle x)) c = 1 ∧ ∀ z, z ≠ c → componentCohomologyZeroEquiv … (pointCycle x) z = 0) : DetectAt H P 0` | `hc` SUPPLIED-NO-CONSTRUCTOR (a component-indicator family of point cycles in `P 0`); the sum `∑ c` at :43 is over a `Fintype` built from `hc` (:33-40) |
| 65-69 | `detect_of_vanishing` | `(P) (p) (hdead : Subsingleton (H^{2p})) : DetectAt H P p` | `hdead` SUPPLIED-NO-CONSTRUCTOR |
| 71-79 | `source_of_positive_bounded_and_endpoints` | `(P) (d) (hzero : DetectAt H P 0) (hmid : ∀ p, 0 < p → p ≤ d → DetectAt H P p) (hvanish : ∀ p, d < p → Subsingleton (H^{2p})) : SourceLaw H P` | `hzero`, `hmid` SUPPLIED-NO-CONSTRUCTOR (they are the summands of `SourceLaw H P := GPS H P`, GSTQuantaFluxSourceLaw.lean:25-26); `hvanish` SUPPLIED-NO-CONSTRUCTOR (above-dimension vanishing). Header :6-8: "Degree-zero actual component indicator and above-dimension vanishing cannot be assumed just from finite codimension cycle support." |

### 1.6 GSTQuantaFlux.lean (no hypotheses on `S` anywhere; all CONSTRUCTED)

| line | name | statement |
|---|---|---|
| 9-15 | `nextDigit`, `exponent` | `nextDigit k n p := if row k n = p then k else if row (k+3^n) n = p then k+3^n else k+3^n+3^n`; `exponent s 0 = 0`, `exponent s (n+1) = nextDigit (exponent s n) n (s n)` |
| 17-18 | `digit` | `row (nextDigit k n p) n = p` |
| 26-27 | `tower` | `exponent s n < 3^n ∧ ∀ i < n, row (exponent s n) i = s i` |
| 45-46 | `coherent` | `(le : n ≤ m) : exponent s m % 3^n = exponent s n` |
| 58-62 | `flux`, `S` | `flux i := row (Nat.unpair (Nat.sqrt i)).1 (i − t*t)` with `t = Nat.sqrt i`; `S : ℕ → ℕ := exponent flux` |
| 64-65 | `all_prefixes` | `S n < 3^n ∧ S m % 3^n = S n ∧ ∀ i < n, row (S m) i = flux i` |
| 71-72 | `recurrent` | `∀ s n after, ∃ a ≥ after, ∀ m ≥ a+n, ∀ i < n, row (S m) (a+i) = s i` |
| 92-96 | `total_program` | `∀ (w : Term I J) (after), ∃ a ≥ after, ∀ m ≥ a + (code w false true).length, ∀ (A) [AddCommGroup A] (z : I → A) (D : J → A →+ A) (x y : A), drive z D ((code w false true).map Prod.fst) (fun i => row (S m) (a+i)) (x,y) = (x, y + value z D w)` |

Consumed from GSTQuantaFluxOrbit.lean: `pulse_at` (:55-63, hypotheses `stop n ≤ m`, `i < (lines n).length`, a theorem, not an assumption), `match_mem` (:162-167: `MatchAt C x n → x ∈ span ℚ (range C.hodgeOrbit)`), `first_or_blind` (:171-186), `all_addresses` (:144-149).

## 2. The commutant idea

The owner's full-wave commutant theorem: a cyclic orbit plus a nondegenerate rank-one source forces the commutant of the fold to be scalar (`scalar_commutant_of_source_cyclic`, GSTFullWaveCyclicSourceCommutant.lean:64-68). GSTQuantaFluxEscape.lean inverts it for a NON-cyclic old orbit: elements of the commutant of the old word that do not commute with each other at the seed expose the properness of the old span.

Exact definitions (GSTQuantaFluxEscape.lean):
* `:17` `def Across (T U : Module.End ℚ A) : Prop := ∀ a, U (T a) = T (U a)`
* `:19-24` `central_read`: "Every reachable address can be obtained by a transformation commuting with every action that preserves the old tick." For `y ∈ span ℚ (range x)` with `x (n+1) = T (x n)`, it builds `R` (a ℚ-combination of powers of `T`, built by `Submodule.span_induction` :25-46) with `R (x 0) = y` and `∀ U, Across T U → Across R U`.
* `order_escape` hypotheses `:49-50`: `(step : ∀ n, x (n+1) = T (x n)) (f : Across T F) (g : Across T G) (live : F (G (x 0)) ≠ G (F (x 0))`. Conclusion `:51-52`: `F (x 0) ∉ Submodule.span ℚ (Set.range x) ∨ G (x 0) ∉ Submodule.span ℚ (Set.range x)`. Core `:60-68`: if both images were in the span, with central reads `R (x 0) = F (x 0)`, `P (x 0) = G (x 0)`, then `F (G (x 0)) = F (P (x 0)) = P (F (x 0)) = P (R (x 0)) = R (P (x 0)) = R (G (x 0)) = G (R (x 0)) = G (F (x 0))`, contradicting `live`.
* `native_escape` hypotheses `:77-80`: `(f : Across C.hodgeOperator F.hodgeOperator) (g : Across C.hodgeOperator G.hodgeOperator) (live : F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed))`; docstring `:74-75`: "The two challenger words act on the OLD native seed. Their private seeds do not participate. One raw action alone escapes all old windows."

What the conclusion produces (:81-87): (i) a choice `W ∈ {F, G}`; (ii) the native cycle `Z_W := (realizedWordPair W.word).cycleOperator C.seedCycle ∈ codimensionCycles V.X p` through the identity `H.cycleClass p Z_W = (W.hodgeOperator C.seed).val` (naturality, `cycleClass_cycleOperator`, GSTClassicalHodgeCycleOperatorNaturality.lean:69-76); (iii) the span statement on the Hodge fibre; (iv) blindness `∀ n, ¬ MatchAt C (W.hodgeOperator C.seed) n`; (v) a fibre functional `q` vanishing on `C.hodgeOrbit` and nonzero at the escaped vector (CONSTRUCTED). So it is a statement about `codimensionCycles` and `cycleClass` — but only as a re-reading of the supplied `live`. It is not a new cyclic certificate, not a `PulseCollection` member claim, and `Z_W` is a single word applied once (finite; no infinite sum).

GLM-PROPOSED consequences (trivial from the statements): `native_escape` hypotheses imply `¬ C.IsKrylovCyclic`; and when `range (H.cycleClass p) ≤ span ℚ (range C.hodgeOrbit)` the hypothesis `live` is impossible for class-natural `F`, `G` with `f`, `g` (every licensed image of the seed is in the range, hence in the span, and `order_escape` forces equality) — this is the owner's sentence quoted in §0. The `q` returned by `first_or_blind` (Orbit:173-176) is nonzero at a blind vector `x`, not at a commutator vector; `residual_fiber_order`'s `live` (:63-64) is an additional supply about that `q`. The only claimed positive instantiation of `live` is paper-only (research/proof-assembly/gst-auto-runs/2026-12-31-0523-ist.md:123: rank-one probe words on an "independently authenticated nondegenerate paid bank", and "This changes T to preserve old span, not necessarily fixed old word"); `rg` finds no Lean file in the repo using `Across`, `native_escape`, `order_escape` or the residual-order theorems outside their defining files, and no theorem whose conclusion is a nonzero commutator reading.

## 3. Hand computation in the ℚ³ witness world (exact, `/tmp/w3b/w3b.py`)

World (GLMSingleWord.lean:156-226): basis `1 = e₀, x = e₁, y = e₂`; `X w = ![0, w 0, 0]`, `Y w = ![0, 0, w 0]` (:159-168); `X² = Y² = XY = YX = 0` (:185-203); licensed word `word c a b = c • 1 + a • X + b • Y` (:225-226, "any ℚ-combination of the two letters and the identity"). Old word `T = X`, old seed `1`. Matrices are rows; `word c a b = [[c,0,0],[a,c,0],[b,0,c]]`.

1. Letters: `X*X = Y*Y = X*Y = Y*X = 0` (exact).
2. Product closed form, verified on all 117 649 products with coefficients in {−3,…,3}, 0 mismatches: `word(c,a,b)·word(c',a',b') = word(c c', c a' + c' a, c b' + c' b)`. It is symmetric under `(c,a,b) ↔ (c',a',b')`, so the licensed algebra is commutative.
3. Commutators `A·B − B·A` of licensed words: 117 649 ordered pairs, 0 nonzero. Readings `[A,B] v` at `v ∈ {1, y, 1+y}` (the last two outside the old span): all 0.
4. Old orbit of `1` under `X`: `x = (1, x, 0, 0, …)`; `span ℚ (range x) = span{1, x} = {v | v_y = 0}`.
5. Licensed escapes: `word c a b (1) = (c, a, b)`, so `W(1) ∉ span{1,x}` iff `b ≠ 0`; `Y(1) = y`; `X·Y = Y·X`. The escape exists and has zero commutator.
6. Full commutant of `X` (solving `MX = XM` over ℚ: rank 4 of 9): `{ M(a,b,c,d,e) = [[a,0,0],[b,a,c],[d,0,e]] }`, dimension 5, non-commutative.
7. Pairs from that commutant with entries in {−1,0,1}: 59 049; `live` at `1` for 47 520; violations of `order_escape`'s conclusion 0; pairs with both images inside the old span and `live` 0 (the contrapositive); closed form `[F,G](1) = (0, c d' − c' d, (a' − e') d + (e − a) d')`, 0 mismatches; **9 936 live pairs whose commutator VECTOR lies inside the old span** (e.g. `F = M(−1,−1,−1,−1,−1)`, `G = M(−1,−1,−1,0,−1)`: `F(1) = (−1,−1,−1)`, `G(1) = (−1,−1,0)`, `[F,G](1) = (0,−1,0)`); live pairs with BOTH `F`, `G` licensed: 0.
8. No licensed word is cyclic from any test seed (max orbit-span rank 2 < 3; `GLMSingleWord.witness_not_cyclic`, :246-260).
9. Secondary ℚ² models. (a) `T = 0`, `x₀ = e₁`, `F = E₁₂` (`w ↦ w₁ e₁`), `G = E₁₂ + E₂₁`: `F (G x₀) − G (F x₀) = e₁ ≠ 0` (`live`, both commute with `T`), the commutator vector `e₁` is INSIDE the old span `{e₁}`, the escaping vector is the raw image `G x₀ = e₂`. (b) `T = N` (`N e₁ = e₂`, `N e₂ = 0`), `x₀ = e₂`: the commutant `{a + bN}` is commutative, `(a + bN) x₀ = a x₀` stays inside; `E₁₂` escapes but `E₁₂ N ≠ N E₁₂`.

Conclusion. (i) With licensed words, "escape" through `order_escape`/`native_escape` is impossible in this world: `live` is false for every pair at every vector, including vectors outside the old span. (ii) The world does contain a native class outside the old span (`y = Y 1`, and `cl = id` so every vector is a cycle class, :170-179), reached by one licensed letter with zero commutator — the test cannot see it. (iii) Inside the full commutant of `X`, live pairs exist, but no live pair has both members licensed; whether an operator such as `F = I + E₂₃ = M(1,0,1,0,1)` (with `G = Y`, `F (G 1) − G (F 1) = x ≠ 0`, `G 1 = y` outside the old span, commutator vector `x` inside; step 10 of the script) is realized by a correspondence on some `V` is a geometric question the witness world does not settle, and nothing in GSTQuantaFluxEscape.lean or GSTQuantaFluxResidualOrder.lean settles it. (iv) Even when `live` holds, the escape vector is `W (seed)`, not the commutator (§3.7, §3.9a).

## 4. The source-window and endpoint files

**Tape, exponent, `pulse_at`.** `source_program_window` and `source_hit_window` assume nothing about `S`. `S` enters only through `total_program` (GSTQuantaFlux.lean:92-107), which is unconditional: for a program `w` it forms the sign sequence `s := fun i => if h : i < v.length then v[i].2 else Pulse.idle` (:98), obtains the window from `recurrent` (:99) and replays it (`replay`, `translate`). `pulse_at` (Orbit:55-63) is a theorem with hypotheses `stop n ≤ m`, `i < (lines n).length`; it is used by `sample_exact` (Orbit:95-101), not by the window theorems. `residual_order_window` uses `S` the same way, through `source_program_window` (:185-197).

**The owner's sentence.** GSTQuantaFluxSourceWindow.lean:3-4:
```
/-! Actual Astra Quanta-Flux recurrence schedules a native program with a
nonzero independently certified source read. It does not create that read. -/
```
Context: the only nonzero facts in the file are the hypotheses `hread : read (value z D w) ≠ 0` (:10) and `hread : read (z i) ≠ 0` (:22); both theorems return a window `a` only. Likewise GSTQuantaFluxPacketWindow.lean:4-6 "A nonzero read of the actual packet must already be established." with hypothesis `hit : r (realizeFiniteCodimensionPresentation X p w) ≠ 0` (:17), and the record research/proof-assembly/gst-auto-runs/2026-12-31-0623-ist.md:73 "Source birth is **not** asserted by a scheduler."

**Variety enumeration: none.** `HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V` (GSTHodgeProofSpine.lean:13); `FamilyPulseCollection := ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), Set (codimensionCycles V.X p)` (GSTGlobalPulseSeparation.lean:54-55); `UniversalSourceLaw data P := ∀ V, SourceLaw (data V) (P V)` (GSTQuantaFluxSourceLaw.lean:38-40). The only `Encodable` use is `score n := (Encodable.decode (Nat.unpair n).1 : Option Score).getD []` with `Score := List (ℕ × ℚ)` (Orbit:18-20): it enumerates finite rational scores, not varieties.

**Infinite formal sums as cycles: none.** `mix z l := (l.map fun e => e.2 • z e.1).sum` is a finite list sum (Orbit:75-76); `sample` is the output of the finite `drive` (Orbit:71-73); `orderedCycle` is a two-fold composition (ResidualOrder:28-32); `PulseCollection` is an existential over a homogeneous polynomial `ell`, `N`, `F` and a `Finset X` `S` with `Z = pulseCycle I S` (GSTNativeAllGradePulseEncoder.lean:24-30); the sum `∑ c` in `zero_component_pulse` (Endpoints:43) ranges over a `Fintype` of components obtained from the supplied `hc` and `finite_coheight_zero` (:32-40).

**What the endpoint file assumes about `P`.** `zero_component_pulse` assumes a family of codimension-0 point cycles in `P 0` whose classes read `1` on one component and `0` on the others (`hc`, :25-28); `detect_of_vanishing` and `hvanish` assume `Subsingleton (H^{2p})` (:66, :73); `hzero`, `hmid` are `DetectAt H P p`, i.e. the `p`-summands of `GPS H P`. None is constructed; `source_of_positive_bounded_and_endpoints` only re-assembles `SourceLaw H P := GPS H P` from them.

## 5. Every place where a hit, a commutator, a nonzero reading or a separation is assumed

| file:line | name | what is assumed |
|---|---|---|
| GSTQuantaFluxEscape.lean:49 | `order_escape` `f`, `g` | `Across T F`, `Across T G` |
| GSTQuantaFluxEscape.lean:50 | `order_escape` `live` | `F (G (x 0)) ≠ G (F (x 0))` |
| GSTQuantaFluxEscape.lean:71-72, :77-78 | `native_escape` `C F G`, `f`, `g` | three certificates; `Across C.hodgeOperator F.hodgeOperator`, `Across C.hodgeOperator G.hodgeOperator` |
| GSTQuantaFluxEscape.lean:79-80 | `native_escape` `live` | `F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed)` |
| GSTQuantaFluxResidualOrder.lean:46-47 | `native_residual_order` `live` | `ell ((F (G C.seed)).val − (G (F C.seed)).val) ≠ 0` |
| GSTQuantaFluxResidualOrder.lean:63-64 | `residual_fiber_order` `live` | `q (F (G C.seed) − G (F C.seed)) ≠ 0` |
| GSTQuantaFluxResidualOrder.lean:81-82 | `residual_order_detects_atom` `live` | same as :46-47 |
| GSTQuantaFluxResidualOrder.lean:106 | `native_cycle_support_read` `live` | `ell (H.cycleClass p Z) ≠ 0` |
| GSTQuantaFluxResidualOrder.lean:141-142 | `residual_order_support_atom` `live` | same as :46-47 |
| GSTQuantaFluxResidualOrder.lean:174-175 | `residual_order_window` `live` | same as :46-47 |
| GSTQuantaFluxSourceWindow.lean:10 | `source_program_window` `hread` | `read (value z D w) ≠ 0` |
| GSTQuantaFluxSourceWindow.lean:22 | `source_hit_window` `hread` | `read (z i) ≠ 0` |
| GSTQuantaFluxPacketWindow.lean:17 | `packet_read_has_wave_window` `hit` | `r (realizeFiniteCodimensionPresentation X p w) ≠ 0` |
| GSTQuantaFluxEndpoints.lean:25-28 | `zero_component_pulse` `hc` | component-indicator point cycles in `P 0` (a separation of components by readings 1 / 0) |
| GSTQuantaFluxEndpoints.lean:66, :73 | `hdead`, `hvanish` | `Subsingleton (H^{2p})` |
| GSTQuantaFluxEndpoints.lean:72 | `hzero`, `hmid` | `DetectAt H P 0`, `DetectAt H P p` (= `GPS H P p`) |
| GSTQuantaFluxOrbit.lean:115, :145 | `sample_closed` `hc`, `all_addresses` `hx` | `∀ i, B (C.nativeOrbit i) = 0`; `x ∈ span ℚ (range C.hodgeOrbit)` (the latter is discharged by `IsKrylovCyclic` in `totality` :199-201) |

Nothing in GSTQuantaFlux.lean, GSTQuantaFluxActualPulseSource.lean or GSTQuantaFluxSourceWindow.lean assumes a nonzero reading except the two `hread` above; `atom_mem` and `actual_pulse_range_cover` prove their range statement from `actual_original_X_atom`.

## 6. GLM-PROPOSED Lean (`glm/lean/GLMPairW3B.lean`, unchecked, Mathlib only, no `sorry`)

Statements (namespace `GLMPairW3B`; `X`, `Y`, `word` are verbatim restatements of GLMSingleWord.lean:159-168, :225-226; `seed := ![1,0,0]`; `oldOrbit 0 = seed`, `oldOrbit (n+1) = X (oldOrbit n)`):
* `word_apply` : `word c a b w = ![c * w 0, c * w 1 + a * w 0, c * w 2 + b * w 0]`.
* `word_mul_word` : `word c a b (word c' a' b' w) = word (c * c') (c * a' + c' * a) (c * b' + c' * b) w`.
* `commutator_apply_eq`, `commutator_eq_zero` : `word c a b (word c' a' b' w) = word c' a' b' (word c a b w)` and the operator form `word c a b * word c' a' b' = word c' a' b' * word c a b`.
* `live_never` : `word c a b (word c' a' b' seed) = word c' a' b' (word c a b seed)` (the hypothesis `live` of Escape:50/:79-80 fails for every licensed pair).
* `oldOrbit_succ_succ` : `oldOrbit (n+2) = 0`; `proj_two_oldOrbit` : `oldOrbit n 2 = 0`; `X_commutes_Y` : `X (Y w) = Y (X w)`; `Y_seed_not_mem_span` : `Y seed ∉ Submodule.span ℚ (Set.range oldOrbit)`; `escape_invisible_to_commutator_test` : their conjunction; `old_span_ne_top`.
* Two-dimensional model: `commutator_reading_two_dim : F2 (G2 ![1,0]) − G2 (F2 ![1,0]) = ![1,0]`, `commutator_vector_in_span_two_dim`, `escape_vector_two_dim : ![0,1] ∉ span ℚ (range (fun _ => ![1,0]))`, `commute_with_zero`.
* Abstract mechanism: `range_stable_of_natural (cl : C →ₗ[ℚ] F) (S : Module.End ℚ C) (V : Module.End ℚ F) (h : cl ∘ₗ S = V ∘ₗ cl) : ∀ y ∈ LinearMap.range cl, V y ∈ LinearMap.range cl` and `image_mem_of_range_le_span … (hle : LinearMap.range cl ≤ Submodule.span ℚ (Set.range x)) : V (cl Z) ∈ Submodule.span ℚ (Set.range x)`.

Exact gaps (no status claims): the Lean file has not been elaborated; whether any `F`, `G` realized by genuine correspondences can satisfy `live` at some `V` is not addressed by any file read; `GSTQuantaFluxResidualOrder.lean`, `GSTQuantaFluxEndpoints.lean` and `GSTQuantaFluxActualPulseSource.lean` are not lake roots at `d3b23085`.
