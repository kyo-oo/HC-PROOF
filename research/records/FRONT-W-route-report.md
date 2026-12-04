# FRONT-W — ROUTE C RECONNAISSANCE + DRAFT (AGENT W, task FRONT-W)

**Date**: 2026-12-03 (the locked-in final round, session 5 — the W front)
**Draft**: `GSTQuadricRulingWordRouteC.lean` (DRAFT — NOT COMPILED — FRONT-W)
**Branch**: `research/gpt6-gst-hypothesis-part1-chow-square-20261110` (no push, no lake/lean — the CI-only law)

---

## 1. THE TARGET — the exact W-gate spellings

The capstone `quadric_world_hodge_closure_of_gates`
(`GSTQuadricFinalAssembly.lean:189-278`) freezes the three ruling-word gates
(the spellings below are the BINDING ones — the closure
`quadric_world_hodge_closure` at `GSTQuadricHodgeData.lean:972-1005` carries
the same three gates at the same assembled data, `:983-1001`):

* **W** (`GSTQuadricFinalAssembly.lean:198-203`): a
  `RealizedCorrespondenceWord (quadricWorld m) (quadricHodgeData m
  (quadricAnalytificationOfGate m G0) (quadricKappa m G0 G3) α β Z
  (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
  (quadricRulingSeeds_independent m G5)) m` — a `List (ℚ ×
  RealizedFiniteClosedCorrespondence …)` (the abbrev,
  `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:197-208`).
* **W_hodge** (`:204-216`): `∀ γ : ClassicalHodgeFiber (quadricWorld m)
  (quadricHodgeData …) m, (realizedWordPair W).cohomologyOperator γ.1 ∈
  rationalHodgeSubspace ((quadricHodgeData …).hodgeBigrading m)`.
* **hconj** (`:217-248`): `∀ γ : ClassicalHodgeFiber …, quadricMiddleAtlas
  (V := quadricWorld m) (H := quadricHodgeData …) α β hαβ
  (quadricHodgeData_middleFiber …) ⟨(realizedWordPair
  W).cohomologyOperator γ.1, W_hodge γ⟩ = rulingSwapLetter (quadricMiddleAtlas
  (V := …) (H := …) α β hαβ (quadricHodgeData_middleFiber …) γ)`.

**The consumption** (what the closure actually needs from the three gates):
the `hmiddle` block, `GSTQuadricHodgeData.lean:1130-1165` — the atlas
`e := quadricMiddleAtlas α β hαβ (quadricHodgeData_middleFiber …)` with the
swap law `e ⟨(realizedWordPair W).cohomologyOperator γ.1, W_hodge γ⟩ =
rulingSwapLetter (e γ)` at `:1144-1147` and the seed law `e ⟨cycleClass m
Z_A, _⟩ = rulingA` at `:1148-1149`.  The Clay file re-states the triple
(`GSTClayClosureOfGST.lean:182-255`, the firing at `:254-255`).

**The word-gate machinery** (all green, kernel-stamped):
`RealizedFiniteClosedCorrespondence` (geometry + cohomologyOperator +
`realizes_on_points`,
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76`);
`RealizesAmbientOnPoints` (`∀ x : CodimensionPoint V.X p, H.cycleClass p
(K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p
x))`, `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237`);
`realizedWordPair` (`:256-262`); the graph receipt
`graphCorrespondence_nativePointImage_eq` (`:191-198`: the graph's point
image IS the native point pushforward of `f.hom`); the packaging
`quadricOneLetterWord` + `quadricOneLetterWord_cohomologyOperator`
(`GSTQuadricRulingWord.lean:59-77`).

---

## 2. WHY THE CURRENT FRONT BLOCKS (MAP-W's verdict, confirmed)

* The corpus has NO generic `GeometricCycleClassSpine` — only the zero spine
  and two never-instantiated transports (strike 131/132 record
  `research/records/2026-12-03-strike131-132-the-corpus-map-and-wave2.md:22-28`).
  So the current word front `quadricRulingWordOfSpine`
  (`GSTQuadricRulingWord.lean:86-101`) is a REDUCTION to a non-existent
  object — Route C supersedes it.
* The corpus precedent is SPINE-FREE letters: `diagonalRealized`
  (`GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-67` — the
  structure inhabited directly) and the finite-line cycle letters
  (`GSTFiniteLineCycleCorrespondenceAction.lean` + Basic, the point-action
  receipts).
* THE BLOCKER (the mathematical one): the current middle cycle class
  `quadricMiddleCycleClass` (`GSTQuadricHodgeData.lean:545-572`) reads
  `Z ↦ f Z • α + g Z • β` with `f, g := (exists_pair_functionals
  hZAB).choose` — TWO `Classical.choice` functionals with NO
  σ-compatibility.  A letter (σ-graph + operator T) needs the pointwise
  square `class (σ_* Z_x) = T (class Z_x)` at EVERY codimension-`m` point
  atom — i.e. `f (σ_* Z_x) = g Z_x ∧ g (σ_* Z_x) = f Z_x` for all `x`: a
  coincidence demand on chosen data.  UNPROVABLE at the current design.

---

## 3. THE ROUTE C EXECUTION (the design, as drafted)

### 3a. The redesign — the middle cycle class through ONE functional

Replace the second CHOICE functional by the σ-conjugate of the first:

```
φ   := (exists_pair_functionals hZAB).choose.1     (φ Z_A = 1, φ Z_B = 0)
classC Z := φ Z • α + φ (σ_* Z) • β,               σ_* := the involution's
                                                    native pushforward at
                                                    the middle weight
```

* `QuadricRulingSeedSwap m Z_A Z_B : σ_* Z_A = Z_B ∧ σ_* Z_B = Z_A` — THE
  ONE NAMED GATE of the redesign (§0 of the draft).  It supplies the seed
  equations `classC Z_A = α` and `classC Z_B = β` (the closure's `hclassA`
  input, `GSTQuadricHodgeData.lean:1008-1011`) — the ONLY place the gate is
  consumed.
* `quadricHodgeDataC` (§2 of the draft) = the verbatim twin of
  `quadricHodgeData` (`GSTQuadricHodgeData.lean:751-772`) with the C-class
  in the middle slot of `cycleClass` (the Eq.rec transport spelled, the
  QH-1 law) and the seed-swap binder threaded.  **The bigrading is
  UNCHANGED** — so the middle-fiber receipt
  (`quadricHodgeDataC_middleFiber`, the twin of `:876-893`) and every other
  fiber receipt transfer verbatim.

### 3b. The spine-free σ-letter (the word's one letter)

```
letter := { geometry := graphCorrespondence (quadricRulingInvolution m),
            cohomologyOperator := quadricSwapOperator m A α β hαβ,
            realizes_on_points := (the identity argument) }
W := quadricOneLetterWord letter = [(1, letter)]
```

The geometric carrier: `quadricRulingInvolution m`
(`GSTQuadricRulingInvolution.lean:427-430`, a
`ComplexSchemeEndomorphism (quadricWorld m)`, the involution
`quadricRulingInvolution_sq :434-437`, the isomorphism
`quadricRulingInvolution_isIso :441-443`).  The operator: the GREEN middle
swap operator `quadricSwapOperator m A α β hαβ`
(`GSTQuadricRulingAction.lean:291-296`, `T α = β` at `:314-320`, `T β = α`
at `:323-329`, the swap formula `T (a • α + b • β) = b • α + a • β` at
`:333-341`, the middle-span stability at `:345-358`).

### 3c. THE IDENTITY ARGUMENT (why the blocker becomes an identity)

At a codimension-`m` point atom `x` (the `realizes_on_points` square):

```
LHS  classC (σ_* Z_x)  = φ (σ_* Z_x) • α + φ (σ_* σ_* Z_x) • β
                       = φ (σ_* Z_x) • α + φ (Z_x) • β        (★)

RHS  T (classC Z_x)    = T (φ Z_x • α + φ (σ_* Z_x) • β)
                       = φ (σ_* Z_x) • α + φ Z_x • β           (★★)
```

* **(★) the identity half** — `σ_* σ_* Z_x = Z_x`: the σ-pushforward of a
  unit point cycle is the unit point cycle at the image point, because
  (i) the involution preserves coheight (LINK 1,
  `quadricRulingInvolution_coheight`, `GSTQuadricRulingAction.lean:142-153`)
  so the image stays in the codimension-`m` stratum, (ii) the residue weight
  is one (LINK 2, `quadricRulingInvolution_pointResidueWeight`,
  `:184-208`) so the multiplicity is trivial (`nativePointPushforward_eq`,
  `GSTClassicalHodgeProjectivePointTransport.lean:141-151`), (iii) the
  point-level σ² law (`quadricRulingInvolution_apply_apply`,
  `GSTQuadricRulingAction.lean:95-99`) transports the double image back.
  Packaged in the draft as `quadricRulingPush_pointCycle` (§0) and
  `quadricRulingPush_pointCycle_sq` (§0), the latter closed through the
  anonymous pair by `Subtype.ext` (the QH-7 law).
* **(★★) the conjugation half** — the swap formula
  (`quadricSwapOperator_swap`) exchanges exactly the two readings.

Both sides land on the SAME term — the coincidence demand on chosen data is
GONE; what remains is the involution law plus the swap formula.  THE
BLOCKER BECOMES AN IDENTITY.

### 3d. W_hodge (§5 of the draft)

The middle fiber is the span of the two ruling classes (the C-twin receipt —
the bigrading is unchanged); the swap operator stabilizes that span
(`quadricSwapOperator_mem_span`).  One-hypothesis law: the membership
derivation `hγ` is stated once; the fiber receipt rewrites the goal only.

### 3e. hconj (§6 of the draft) — the conjugation identity

The atlas `quadricMiddleAtlas` (`GSTQuadricHodgeData.lean:446-457`) is the
inverse of the middle line `u ↦ ⟨u.1 • α + u.2 • β, _⟩` (`:326-344`), so it
reads `γ` as its unique ruling coordinates `u` (the surjectivity
`:389-442`); the swap formula gives `T γ.1 = u.2 • α + u.1 • β`, which IS
the middle line at `rulingSwapLetter u` (the coordinate law
`rulingSwapLetter u = (u.2, u.1)`,
`GSTHigherDimensionalStressTest.lean:327-331`); the conjugation closes
through `LinearEquiv.symm_apply_apply` (the corpus's own green closer of
`quadricMiddleAtlas_seedA`, `GSTQuadricHodgeData.lean:476-482`).  Pure
linear algebra — no geometry left.

---

## 4. THE DRAFT INVENTORY (`GSTQuadricRulingWordRouteC.lean`, 835 lines)

| Piece | Draft site | Mirrors / consumes |
|---|---|---|
| `QuadricRulingSeedSwap` (the named gate, cycle level) | §0 | the residue-weight-one route |
| `QuadricRulingPointSwap` (the DRAFT-GAP gate, point level) | §0 | the ideal-exchange route (mapped, §4.2 below) |
| `quadricRulingPush_pointCycle` / `_sq` | §0 | LINK 1 + LINK 2 + `nativePointPushforward_eq` |
| `quadricRulingSeedSwap_of_pointSwap` (the reduction) | §0 | the seeds `GSTQuadricSeeds.lean:455-462` |
| `quadricRulingOneFunctional` + readings | §1 | `exists_pair_functionals` `GSTQuadricHodgeData.lean:176-196` |
| `quadricMiddleCycleClassC` + `_apply` + `_seedA` + `_seedB` | §1 | `quadricMiddleCycleClass` `:545-572` + the gate |
| `quadricHodgeDataC` + `_cycleClass_middle` + `_middleFiber` | §2 | `quadricHodgeData` `:751-772`, `:786-811`, `:876-893` |
| `quadricRulingSwapLetter_realizes` (the identity argument) | §3 | the graph receipt + the square law + the swap formula |
| `quadricRulingSwapLetterC` (the spine-free letter) | §3 | `diagonalRealized` `GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-67` |
| `quadricRulingSwapWordC` + `_operator` | §4 | `quadricOneLetterWord` `GSTQuadricRulingWord.lean:59-77` |
| `quadricRulingSwapWordC_hodge` | §5 | `quadricSwapOperator_mem_span` + the C-fiber receipt |
| `rulingSwapLetter_coord` + `quadricRulingSwapWordC_hconj` | §6 | the atlas machinery `GSTQuadricHodgeData.lean:326-482` |
| `quadricRulingSwapWordC_gates` (the W-triple existence) | §7 | the assembly shape `GSTQuadricFinalAssembly.lean:198-248` |

Every piece carries its file:line citations in its docstring; the receipts
are commented out (the CI-time audit list).

---

## 5. THE DRAFT-GAPS (honest)

1. **`QuadricRulingPointSwap` is NOT PROVED** — the point-level σ-compatibility
   `σ (ruling point A) = ruling point B` (and back).  This is THE successor
   battle of the front.  The mapped route (the finite-line twin, all green):
   * the point-action receipt: `((quadricRulingInvolution m).hom
     x).asHomogeneousIdeal = x.asHomogeneousIdeal.comap (quadSwapGraded m)` —
     the `rfl` coe-chain of `finiteLineCycle_apply_ideal`
     (`GSTFiniteLineCycleCorrespondenceAction.lean:164-168`) at
     `Proj.map (quadSwapGraded m)` (the involution IS that Proj map,
     `GSTQuadricRulingInvolution.lean:427-430`);
   * the ideal exchange: the comap of the A-side ideal under the graded swap
     is the B-side ideal — the index exchange `j > m ↦ 2m+1-j ≤ m` sends the
     B-side generator family onto the A-side one (the span-receipt +
     antisymmetry pattern of `lineGenericIdeal_le_comap_rotate` /
     `lineRotate_comap_genericIdeal`, `:98-116` / `:189-205`, plus the graded
     roundtrip `quadSwapGraded_sq`, `GSTQuadricRulingInvolution.lean:322-326`);
   * the point determination: `projectiveSpectrum_ext`
     (`GSTFiniteLinePointAlgebra.lean:789-797`) — **needs the quadric twin**
     (the ideal equality implies the point equality at the quadric Proj).
   Estimated as one bounded battle (~150 lines, the twin shape).
2. **The quadric `projectiveSpectrum_ext` twin** — needed by gap 1's last
   step; the quadric points are `quadSidePoint`-constructed Proj points
   (`GSTQuadricSeeds.lean:325-403`), so the twin should transpose verbatim,
   but it is NOT yet in the corpus.
3. **No CI run** — every proof in the draft is the MAPPED ROUTE, not a
   kernel-checked proof (the CI-only law; the elaborator laws of strikes
   128/138 — the QH-1..QH-7 family, the carrier-instance law, the
   one-hypothesis law, the simpa-spelling law — are all mirrored per-site,
   but only CI can certify).

NO other mathematical gap: the word side (letter, W_hodge, hconj) is
UNCONDITIONAL at the C-data — the word-side proofs never touch the
seed-swap gate; the gate is consumed ONLY by the data's seed equations
(which the closure needs).

---

## 6. THE RISK SITES (with alternates)

* **R1 — the ideal-exchange battle (gap 1)**.  Alternates: (a) the twin
  transposition above; (b) the homogeneous-ideal-level route through the
  `quadSidePoint` construction fields + `HomogeneousIdeal.ext` (the points
  are determined by their side ideals,
  `GSTQuadricSeeds.lean:405-409`); (c) FALLBACK: keep
  `QuadricRulingSeedSwap` as the named cycle-level gate of the front (the
  campaign's gate discipline — the `QuadricRulingLattice` precedent,
  `GSTQuadricSeeds.lean:441-443`) and land the front with one named gate;
  the word side is unconditional either way.
* **R2 — the dite receipts at the C-data** (the QH-1/QH-2 family):
  `quadricHodgeDataC_cycleClass_middle` mirrors the corpus pattern verbatim
  (the explicit `Eq.rec` transport, `split` only, the case-1 `rfl` through
  proof irrelevance).  The new `hswap` binder rides the transported branch
  — the re-elaboration disease may strike; alternate: the term-mode
  `Eq.mpr (congrArg …)` transports.
* **R3 — the instance boundary (QH-3)**: the realizes statement and the
  W_hodge/hconj statements cross the `A`-instance / data-instance boundary
  (`RationalSingularCohomology (quadricHodgeDataC …).analytification` vs
  `A`).  The corpus's own closure rw's the same-shaped receipt successfully
  (`GSTQuadricHodgeData.lean:1010`); alternates: the term-mode `▸`-casts /
  the `Eq.mpr (congrArg …)` composition at pure term position.
* **R4 — the `ofBijective`-coe unification**: the hconj closers
  (`LinearEquiv.symm_apply_apply _ u`) unify through
  `LinearEquiv.ofBijective`'s projections — the corpus's own green pattern
  (`quadricMiddleAtlas_seedA`, `GSTQuadricHodgeData.lean:481-482`);
  alternates: the show-bridge restating at the `ofBijective` spelling, or
  `Eq.trans` chains (the trans-symm-trans-rfl law).
* **R5 — the plain-def shim `quadricRulingPush`**: `rw` does not unfold it —
  every corpus lemma about `smoothProjectiveNativePushforward` is consumed
  through the show-bridge (the draft's own `quadricRulingPush_pointCycle`).
  Alternate: drop the shim; spell `smoothProjectiveNativePushforward
  (quadricWorld m) (quadricRulingInvolution m).hom m` everywhere (verbose,
  rw-safe — the QH-7 discipline).
* **R6 — the word's operator receipt's `.trans rfl`**: the defeq closer
  (`quadricRulingSwapWordC` unfolds to the packaging; the structure
  projection to the swap operator).  `exact` tolerates the defeq; if the
  elaborator balks: the show-bridge first.
* **R7 — the closure re-run at the merge**: replacing
  `quadricMiddleCycleClass` inside `quadricHodgeData` re-runs the whole
  strike-128 CI battle at the new `cycleClass` field.  The risk is BOUNDED:
  the closure proof consumes only (i) the seed equation `class Z_A = α`
  (`:1008-1011`), (ii) the fiber receipts (bigrading-only — unchanged),
  (iii) the gates.  Both C-twins are verbatim / one-rw proofs.
* **R8 — the phantom-open law**: `rulingSwapLetter` lives in
  `GSTHigherDimensionalStressTest`, `RulingCycle` in
  `GSTQuadricPrimitiveRulingGeometry` — the draft mirrors BOTH opens
  (strike-138 law 3, `research/records/2026-12-03-strike138-the-clay-closure-file.md:48-50`).
* **R9 — the local instances of `GSTQuadricHodgeData` §0.5** do not export;
  new statements about `RationalSingularCohomology` ride the Stage2F global
  instances (the law, `GSTQuadricClassScaffold.lean:73-77`) — a watch-site,
  no action unless the synthesis misses.

---

## 7. THE MERGE PLAN (the successor push)

1. Prove the ideal-exchange battle (gap 1) → `QuadricRulingPointSwap` →
   `quadricRulingSeedSwap_of_pointSwap` (already drafted, green given the
   gate).
2. Register the draft in `lakefile.toml` (a new
   `GSTQuadricRulingWordRouteCLib` lane; the receipts uncomment).
3. The redesign merge into `GSTQuadricHodgeData.lean`: replace
   `quadricMiddleCycleClass` by the C-design in `quadricHodgeData`'s middle
   slot, thread the seed-swap binder, re-prove the seed equations through
   the gate (the drafted `_seedA/_seedB`), re-run the closure (R7).
4. The final assembly + the Clay file: re-freeze the W/W_hodge/hconj binders
   at the C-data with `hswap := quadricRulingSeedSwap_of_pointSwap m G5
   (the pointSwap gate at the ruling seeds)` — the three word gates are
   then the drafted items (the word def, `_hodge`, `_hconj`).

---

## 8. SUMMARY (10 lines)

1. The W-gates are the three frozen binders of
   `quadric_world_hodge_closure_of_gates` (`GSTQuadricFinalAssembly.lean:198-248`).
2. The corpus has no spine — the word must be a SPINE-FREE letter
   (the `diagonalRealized` pattern).
3. The blocker: the current middle class rides TWO choice functionals with
   no σ-compatibility — the pointwise realization square is a coincidence
   demand.
4. Route C: ONE functional φ + the σ-conjugate second coordinate,
   `classC Z = φ Z • α + φ (σ_* Z) • β`.
5. The identity argument: both sides of the pointwise square reduce to
   `φ (σ_* Z_x) • α + φ Z_x • β` (the point-cycle σ² law + the swap
   formula).
6. The word: `[(1, σ-graph letter with T = quadricSwapOperator)]` — the
   letter's `realizes_on_points` is the identity argument, all green links.
7. W_hodge: the middle-span stability of the swap operator (the fiber
   receipt survives the redesign verbatim).
8. hconj: the conjugation identity — the atlas's ruling coordinates are
   exchanged by the swap formula, closed through
   `LinearEquiv.symm_apply_apply`.
9. The ONE named gate: `QuadricRulingSeedSwap` (cycle level), reduced (green)
   to `QuadricRulingPointSwap` — THE DRAFT-GAP (the ideal-exchange battle,
   the finite-line twin mapped).
10. The draft is complete and cited; CI owns the kernel check at merge
    (the CI-only law).
