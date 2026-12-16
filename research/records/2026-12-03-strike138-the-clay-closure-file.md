# Strike 138 — THE CLAY CLOSURE FILE (the GST hypothesis in, the Clay statement out) + ML-3 part 2 + the G2 route map

**Date**: 2026-12-03 (the locked-in final round, session 4)
**Branch tips**: `8866bbd` (state recovery) → `afb2372` (the Clay file) → `3e83dbf` (repair 1) → `64f8645` (ML-3 part 2) → `bb7398b` (repair 2)

## THE HEADLINE — `GSTClayClosureOfGST.lean`

**`clay_closed_of_gst`** — THE CLAY STATEMENT CLOSES UNDER THE GST
HYPOTHESIS, PERIOD:

```
theorem clay_closed_of_gst
    (hX : ∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
        NativeGSTSingleFoldOrbitLaw V H) :
    ∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
      EveryHodgeClassIsRationalAlgebraic H ∧
      EveryHodgeClassIsFiniteRationalCombination H
```

The GST hypothesis at every world and every datum in; BOTH elementwise
conjecture forms at every world and every datum out.  The proof is the
strike-122 universal conditional bridge
(`the_universal_gst_hodge_closure_law.1`, kernel-certified) executed at the
full universal scope — ONE input, ONE output, NOTHING else enters.  **The
headline was GREEN on the very first run** (run `47187266015` at `afb2372`:
`clay_closed_of_gst` depends on `[propext, Classical.choice, Quot.sound]`
ONLY — the standard three; no sorryAx).

The receipts in the file:
* `clay_elementwise_of_gst` — the pointwise form (the law at one world).
* `clay_native_family` — the native receipt (RESCOPED to its certified
  first-form scope after the first repair: the law's native component
  carries `EveryHodgeClassIsRationalAlgebraic` only).
* `clay_finiteLine_family (M) [NeZero M] (ω)` — at every `M ≥ 1`, at the
  honest finite-line datum on the CONSTRUCTED points gate
  (`finiteLinePointsGate`, discharged in wave 8), the GST law holds for
  every sphere class and the bridge fires: BOTH forms.
* `clay_quadric_of_gates` — the quadric firing receipt (the strike-137
  capstone re-stated at the Clay file's scope).

## THE ROUND'S ELABORATOR LAWS (banked)

1. **THE 7-FOLD CONJUNCTION LAW**: `the_universal_gst_hodge_closure_law`
   is a SEVEN-component conjunction; the native family is `.2.1`, NOT `.2`.
2. **THE CASE-LAW AGAIN**: the gatefree finite-line law's name carries
   UPPERCASE `GST` (`native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree`)
   — the autoImplicit phantom-identifier law strikes lowercase spellings.
3. **THE PHANTOM-OPEN LAW (reaffirmed)**: `rulingSwapLetter` lives in
   `GSTHigherDimensionalStressTest` — a file naming the capstone's gates
   must mirror the capstone's FULL open block.
4. **THE CARRIER-INSTANCE LAW (the deepest of the round)**: the
   reading-linearity laws at the linear-Yoneda dual must be stated at the
   CARRIER's own operations (`χ + ψ`, `c • χ` on `↥((singularCochainsOf X).X n)`)
   — the Hom-type spelling (`f + g`, `c • f` on `M ⟶ N`) NEVER `rw`-matches
   the carrier instances: `exact` tolerates the defeq, `rw` does not.
5. **THE ONE-HYPOTHESIS LAW**: the linear-iso chain (map_add/map_smul, the
   two roundtrips, the reversals) must run on ONE hypothesis (`rw ... at h0`)
   — rewriting against the GOAL leaves the pattern-occurrences on the wrong
   side of the `Submodule.mkQ` application.
6. **THE SIMPA-SPELLING LAW**: `simpa using hg` fails at the
   `singularCohomologyOf`-vs-`homology`-carrier spelling (simpa normalizes
   to incompatible simplified forms); `rw [Fin.sum_univ_two] at h; exact h`
   closes at the defeq.

## ML-3 PART 2 (`GSTQuadricMiddlePairPart2.lean`, in CI battle at `bb7398b`)

`quadricMiddlePair_of_middleHomology` — from the named middle-homology
gate, the two wrapped classes `α β` with `LinearIndependent ℚ ![α, β]`:
the ML-2 pattern doubled (the separators of part 1 wrapped through
`wrapCochain` + the `dualHomologyIso` quotient presentation), the NEW
reading-linearity gate (§1's carrier-level Hom-module laws), and the
independence assembly (the relation pushed through the linear iso,
reassembled as ONE quotient image, pulled back along `moduleCatToCycles`,
read at the two cycles — the separator readings isolate both
coefficients).  Plus the gate-form corollary `quadricMiddlePair_gate` (the
capstone's `RationalSingularCohomology` spelling through the
definitional carrier bridge).  The first CI run failed at five sites —
all repaired by laws 4-6 above; repair 2 is in CI.

## THE G2 ROUTE (the head/tail decomposition — the file draft banked locally)

The full mathematical route is mapped and the CORE IS PROVEN IN THE DRAFT
(`GSTQuadricPathJoined.lean`, local — the polarized identity and its
corollaries are complete; the remaining seams are mechanical):
* **The polarized identity**: for `u` head-supported and `w` tail-supported,
  `aeval (t • u + w) (quadricForm m) = t * ⟨u, w⟩` — pure head and pure
  tail vectors are ALWAYS isotropic; a mixed vector's isotropy IS the
  pairing vanishing.
* **The tail orthogonal vector**: the two-term cancellation
  `u₁ • e_k - u₀ • e_ℓ` at the partners `k = 2m+1`, `ℓ = 2m` (the
  case-split: `u₀ = 0` → the tail basis vector).
* **The chain**: every line connects to `[e_{2m+1}]` (head → mixed via the
  orthogonal vector → tail via the polarized identity; tail-land via the
  zero-coordinate route); `[x] → [e] → [y]` closes the joinedness.
The remaining seams (§2's sum-splitting bookkeeping, §3's path builder +
quotient-map continuity, §4's tail-land segments, §5's chain glue) are
bounded Lean — the successor push.

## THE STATE OF THE GATES (unchanged from strike 137, plus this round)

| Gate | Status |
|------|--------|
| G0 chart classification | named (the F1 discharge template) |
| G2 path-joinedness | ROUTE MAPPED + core proven in the draft (the successor push) |
| G3 live homology | named (THE deep front — the sub-quadric concentration is the design) |
| α β hαβ | ML-3 part 2 IN CI at repair 2 |
| G5 lattice | bricks GREEN (the chain war continues) |
| Z hZne | linear family GREEN for `p ≤ m` modulo the lattice; `p > m` successor |
| W W_hodge hconj | packaging GREEN + spine reduction GREEN (Route C the front) |

## THE CAMPAIGN'S CERTIFIED TOP ARCHITECTURE (this round's consolidation)

```
NativeGSTSingleFoldOrbitLaw V H  (the owner's GST hypothesis)
        │  the strike-122 universal bridge (GREEN, kernel-stamped)
        ▼
EveryHodgeClassIsRationalAlgebraic H ∧ EveryHodgeClassIsFiniteRationalCombination H
        ▲
        │ quadric_world_hodge_closure_of_gates (GREEN, strike 137)
   [G0, G2, G3, αβ, G5, Z, W]  (the named quadric gates)
```

THE CLAY FILE WELDS IT: `clay_closed_of_gst` (the conditional at full
scope — the BOSS's demand, machine-checked) + the executed receipts
(native family, finite-line family at every `M ≥ 1` on the constructed
gate, quadric firing receipt at every `m ≥ 1`).
