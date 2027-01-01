# W16 — Trace-detector audit: is `q` an independent detector or the pairing?  (GLM session 037)

## Assignment
B.16: does DOT's Čech–finite trace detector (`research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md` §2)
meet the acceptance target (BRIEF F1), and does `q` survive the global push? Files: `GLMProposed/GLMS37W16.lean`; slice S24.

## Answer in one sentence
DOT's `q_α` is the PAIRING `W ↦ ⟨α, [W]⟩` — one functional `B α` determined by `α` — so a nonzero reading certifies
only that some prime pairs nontrivially with `α`; this is strictly weaker than the acceptance target at `α` (which
quantifies over every independent `q`), by an abstract witness in which the pairing hit holds and the acceptance
target fails; an independent `q` survives a push as `q ∘ π_*` (W15), but the trace detector is not an independent
`q`: under a push it becomes the pairing with the pulled-back class.
Label: `REDUCED` (a pairing-visibility certificate, not a bank for the acceptance target); the implication
"`q_α`-visible ⇒ visible to every `q`" is `OBSTRUCTED` by the abstract witness (`ABSTRACT-LEAN-UNCHECKED`).

## Exact statements relied on (file:line, quoted)
* `2027-01-01-1023-ist.md:13` "Given actual integral projective p-prime W⊂X, normalize ν:W^ν→W, choose actual finite
  linear projection π:W^ν→P^p by genuine degree grid."
* `:16` "∫_{P^p} Tr(α_H) = ∫_{Wtilde} α_H = ∫_W α_H"
* `:20` "Exact target primitive detector: q_α(W)= c_{(−1,…,−1)}(Tr a) / c_{(−1,…,−1)}(H_{P^p}^p)."
* `:21` "Nonzero sum certifies some actual q-visible prime"
* `:27` "Does NOT prove some degree succeeds for arbitrary α; unbounded search is at most semidecision if actual
  source exists"
* BRIEF F1: acceptance target `∀ α ∈ rationalHodgeSubspace, ∀ q : _ →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z, q (H.cycleClass p Z) ≠ 0`
  is equivalent to `ChartHodgeStatement V H p` (`GSTStratificationGate.lean:115-118`).
* W15 `reading_transport (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (v : E) : q (π v) = (q.comp π) v := rfl`
  (`GLMProposed/GLMS37W15.lean:21`).
* `GSTClassicalHodgeSeparatorProbe.lean:117-129` `structure AtomicSeparatorProbe` — quoted in §Slice audit.

## Result
**1. The detector is the pairing.** By `:16` the number computed in `:20` is `∫_W α_H` up to the fixed nonzero
normalisation `c(H_{P^p}^p)`. As a function of `W` it is linear in the class of `W`: `q_α([W]) = ⟨α, [W]⟩`. So `q_α`
is the functional `v ↦ ⟨α, v⟩`. It is *indexed by* the class being tested; it is not a detector chosen
independently of `α`.

**2. What a nonzero value certifies.** Exactly: `∃ W, ⟨α, [W]⟩ ≠ 0`. Consequences: `α ≠ 0` and `α` is not
orthogonal to the class of `W`. It does not give: `α ∈ span(cycle classes)`; nor visibility for any other `q`.

**3. Abstract witness** (`GLMProposed/GLMS37W16.lean`, Mathlib only). `F := Fin 2 → ℚ`, `B x y := x 0 * y 1 − x 1 * y 0`
(curried ℚ-linear, `LinearMap.mk`, linearity by `simp only [Pi.add_apply]`/`[Pi.smul_apply, smul_eq_mul]` then `ring`),
`A := span ℚ {β}`, `β := ![0,1]`, `α := ![1,0]`, `cl := LinearMap.id`.
* (a) `pairing_sees : B α β = 1` — the pairing detector reads the algebraic cycle.
* (b) `alpha_not_algebraic : α ∉ A` — via `Submodule.mem_span_singleton`; every `c • β` has `0`-coordinate `c * 0 = 0`,
  but `α 0 = 1` (`zero_ne_one`).
* (c) `pairing_visibility_is_weaker : (∃ Z ∈ A, B α Z ≠ 0) ∧ α ∉ A`.
* (d) `independent_detector_blind : ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ Z ∈ A, q Z = 0` — `q := LinearMap.proj 0`.
* (e) `pairing_hit_does_not_pay : ¬ (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z ∈ A, q Z ≠ 0)`; `cl Z = Z` (`cl_apply`, `rfl`),
  so through `cl` this is the BRIEF-F1 shape at `α`. (`range cl` spans `⊤`, so the bank must be `A`, not `range cl`.)
* Extra: `pairing_self_zero : B β β = 0` and `algebraic_invisible : ∀ Z ∈ A, B β Z = 0` — in the alternating model
  the algebraic class is invisible to its own pairing detector, so a zero reading does not certify non-algebraicity
  either; the pairing detector is not an algebraicity detector in either direction.
* Push: `pushed_pairing (π) (Z) : B α (π Z) = ((B α).comp π) Z := rfl`; `pushed_pairing_hit_does_not_pay` —
  even quantifying over all `π`, a pairing hit never gives the acceptance target at `α` (take `π = id`).

**4. Does `q` survive the global push?** Three separate things must be distinguished.
* An *independent* detector `q` (e.g. the `detector` field of an `AtomicSeparatorProbe`) survives: by W15
  `reading_transport`, the reading of a pushed class is `q (π_* v) = (q ∘ π_*) v`, a transported reading on the source.
* The *trace detector* is `q_α = B α`. Its transported reading is `B α (π_* v) = (B α ∘ π_*) v`: by the projection
  formula `⟨α, π_* v⟩ = ⟨π^* α, v⟩`, it equals the trace detector of the pulled-back class `π^* α`. The detector
  travels with `α`; after any push it is still one pairing functional, never an independent `q`.
* Hence "the reading is preserved by the push" is true (it is `rfl`) and irrelevant to the acceptance target: that
  target asks for a cycle visible to each independent `q` with `q α ≠ 0`, and the pushed trace detector is not such a `q`.

**5. Grading note (observation, not formalised).** DOT evaluates `q_α` on `p`-dimensional primes (`:13`: a finite
projection `W^ν → P^p` forces `dim W = p`), pairing with `α_H ∈ H^p(X, Ω^p)`. The F1 target evaluates arbitrary `q` on
`H.hodgeBigrading p` (degree `2p`) at codimension-`p` cycle classes (`codimensionCycles V.X p`). These are different
statements unless `p = dim X − p`; under Poincaré duality on smooth `X` the former is the single functional
`β ↦ ⟨α, β⟩` on the complementary degree. Either way `q_α` is one `α`-dependent functional.

**6. Status of DOT §2.** It is an exact algebraic *evaluation* of `⟨α, [W]⟩` for a *given* prime `W` (`:13` takes `W` as
input) and a constructible non-emptiness test at fixed degree for "some `W` with `q_α(W) ≠ 0`" (`:27`). Both concern the
statement `∃ W, ⟨α, [W]⟩ ≠ 0`, a pairing-visibility certificate. Neither produces a cycle visible to an independent `q`.

## Lean file
`GLMProposed/GLMS37W16.lean` (Mathlib only, `import Mathlib`, no repo imports, header
`GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W16)`). Theorems: `B_apply`, `vec_zero`, `vec_one`, `beta_def`,
`alpha_def`, `cl_apply`, `beta_zero`, `alpha_zero`, `pairing_sees`, `pairing_self_zero`, `algebraic_invisible`,
`alpha_not_algebraic`, `beta_mem`, `pairing_visibility_is_weaker`, `proj_reads_alpha`, `proj_blind`,
`independent_detector_blind`, `pairing_hit_does_not_pay`, `pushed_pairing`, `pushed_pairing_hit_does_not_pay`;
`#print axioms` for each. Label `ABSTRACT-LEAN-UNCHECKED` (never compiled: no toolchain in the sandbox).
Identifiers verified by owner-file grep: `Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`, `LinearMap.ext`, `LinearMap.proj_apply`,
`Submodule.subset_span`, `Set.mem_singleton`, `map_smul`, `zero_ne_one`, `one_ne_zero`, `Matrix.cons_val_zero`,
`Matrix.cons_val_succ`, `![a, b]` as in `GSTMathboxCMNumberBridge.lean:124`. Not found in owner files (standard Mathlib,
unverified here): `LinearMap.mk` (constructor), `Submodule.mem_span_singleton`. Index `1` of `![a, b]` is read through a
`show … (Fin.succ 0)` so that `Matrix.cons_val_succ` matches syntactically.

## Places that supply the wanted cycle under another name
None found. `2027-01-01-1023-ist.md:13` takes the prime `W` as input; `:27` explicitly does not produce one.

## Slice audit (S24, 1961 lines)
All six modules live in the finite GST *coefficient* world (`WorldCell`, `RationalWorldCoef`, `ShapeCoef (outputShape N N)`,
`worldTopPairing`). Their "witness" theorems all have the form **IF the Hodge statement fails, THEN some pairing in the
coefficient world is nonzero** — refutation-side tools. None asserts the existence of a genuine cycle
`Z : codimensionCycles V.X p` read by a detector. Owner statements quoted: `GSTGeometricRealizationStage2G.lean:152-157`
`BigradedBettiHodgeStatement V H := ∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`;
`GSTClassicalHodgeSeparatorProbe.lean:117-129` `AtomicSeparatorProbe` with fields `detector : RationalSingularCohomology
H.analytification (2 * p) →ₗ[ℚ] ℚ`, `annihilates_atoms : AnnihilatesPointCycleClasses p (H.cycleClass p) detector`,
`pairing_nonzero : hodgeFiberPairing ((classicalHodgeBasis V H p).repr alpha) (functionalHodgeProbe V H p detector) ≠ 0`
— a detector that reads `alpha` and kills (point-)cycle classes, i.e. the shape of item (d) above.

| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTClassicalHodgeFiniteSupportChart | 317 | recoordinates the finite support of one Hodge class into a finite GST world; dualises a completed probe through the Poincaré involution (`rationalWorldTopPairing`, `dualizedSupportProbe`) | No. Crown `not_hodge_yields_finiteGST_poincare_witness` (`:277`) yields `∃ p, ∃ S : AtomicSeparatorProbe V H p, rationalWorldTopPairing (fiberedSupportWorld …) (dualizedSupportProbe …) ≠ 0` — vectors in `WorldCell A B → ℚ`, no cycle | hypothesis `hnot : ¬ BigradedBettiHodgeStatement V H`; `Classical.choice hS`; `set_option maxHeartbeats 10000000`; the nonzero pairing is a pairing-visibility certificate of the kind audited here |
| GSTClassicalHodgeLefschetzTomography | 294 | unit-triangular injectivity of the finite Lefschetz transform; every nonzero Hodge class has a nonzero Lefschetz moment | No. `classical_hodge_lefschetz_tomography_crown` (`:260`): the "detector" is an index `q : Fin N` of `lefschetzTomography` applied to basis coordinates `fiberedWeightCoordinates V H p alpha` — a coordinate functional on the Hodge fibre, never composed with `H.cycleClass` | no cycle-class input anywhere; `maxHeartbeats` |
| GSTClassicalHodgeSquareStrandLocalization | 341 | localises the separator witness to a pure (charge-zero) square world | No. `not_hodge_yields_nonzero_pureSquare_pairing` (`:302`): `∃ p S, ∃ a b : RationalWorldCoef N, IsRationalPureHodge a ∧ IsRationalPureHodge b ∧ rationalWorldTopPairing a b ≠ 0` | hypothesis `hnot`; "pure" is the combinatorial zero-charge condition (`rationalPure_iff_zeroCharge_fixed`), not the (p,p) condition on `X`; `maxHeartbeats` |
| GSTClassicalHodgeFiberedTransferCompletion | 298 | writes every Hodge class as a finite rational sum of independent sheet generators | No. `fiberedSheetGenerator V H s := Finsupp.single s 1` (`:34`); crown `fibered_transfer_completion_crown` (`:258`) gives injectivity, a finite sum over `ClassicalHodgeBasisIndex`, and projection to the formal address `cosmicAddressEquiv (p,p)` | the "transformed-cycle sheet generator" is a formal `Finsupp.single` in the Hodge fibre, with no geometry; `maxHeartbeats` |
| GSTClassicalHodgeIntegralSquareLocalization | 342 | clears denominators of the rational witness to an integral pure square | No. `not_hodge_yields_nonzero_integralPureSquare_pairing` (`:285`): `∃ N, ∃ A B : ShapeCoef (outputShape N N), isWorldPureHodge A ∧ isWorldPureHodge B ∧ worldTopPairing A B ≠ 0` | hypothesis `hnot`; witness is an integral coefficient array; `maxHeartbeats` |
| GSTClassicalHodgeSheetSpectralExtraction | 369 | decomposes the integral witness into diagonal sheet atoms by spectral projectors | No. `not_hodge_yields_single_sheet_spectral_witness` (`:320`): a nonzero `worldTopPairing (sheetSpectralProj i A) (sheetSpectralProj (sheetMirror i) B)` | hypothesis `hnot`; `maxHeartbeats` |

Slice verdict: S24 supplies separation/refutation structure (an independent blind detector, cf. (d)) and pairing
certificates; it does not feed the supply side of the target. Nothing in S24 was changed.

## What remains
* Surviving statement, with every quantifier: for every smooth projective `X`, every `p`, and every
  `α ∈ Hdg_p(X, ℚ)`, `∀ q : H^{2p}(X, ℚ) →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z : codimensionCycles X p, q (cycleClass p Z) ≠ 0`.
  Label `OPEN` (this is the chart Hodge statement, BRIEF F1).
* What DOT §2 gives at most: for a given coherent representative `α_H` and a given `p`-prime `W`, the exact value
  `⟨α, [W]⟩`; and, at each fixed degree `d`, a constructible test for `∃ W, deg ≤ d, ⟨α, [W]⟩ ≠ 0`.
  Label `REDUCED` (to `∃ W, ⟨α, [W]⟩ ≠ 0`), and by §3 that statement does not imply the acceptance target.
* For the coordinator: the Lean file is uncompiled; the two unverified identifiers are listed in §Lean file.
