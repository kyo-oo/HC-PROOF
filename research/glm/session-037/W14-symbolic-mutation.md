# W14 — Symbolic-power mutation with independent local weights: one-shot decoding  (GLM session 037)

## Assignment
Boss's task B.14: formalise the abstract law behind DOT's SAME-SUPPORT symbolic-cardinal
navigation (`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` §2, lines 32–36) and audit
slice S22 (six modules, 1748 lines).

## Answer in one sentence
For superincreasing weights (each weight more than TWICE the sum of all smaller ones) the signed
reading `Σ ε_i w_i` is injective on the mutation cube `{ε | ∀ i, |ε i| ≤ 1}`: ONE reading decodes
which components were mutated — this is proved in Mathlib-only Lean (never compiled), and it
reduces B.14 to the supply of a cycle bank whose readings `q([W_i])` are known, which is where the
Hodge statement enters.   Labels: B.14 `REDUCED`; Lean file `ABSTRACT-LEAN-UNCHECKED`.

## Exact statements relied on (file:line, quoted)
* `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md:32` — heading
  "Actual SAME-SUPPORT symbolic cardinal navigation".
* `:34` — "K(m)=∩ I_{W_i/C}^{(m_i)}, actual coherent, unit off bank. J(m) preimage of
  N'+K(m)(I/I²) in I, I²⊂J⊂I; same support".
* `:35` — "Q(J(m))−Q(I)=−Σ_i m_i^{p−c} q([W_i])."
* `:36` — "1→2 changes only component factor 2^{p−c}−1; cardinal superincreasing integer weights
  single shot (plus baseline if I not blind). … This is source extraction from ACTUAL conormal
  rank-jump bank, not universal acquisition of bank."
* `GSTGeometricRealizationStage2G.lean:152-156` — `BigradedBettiHodgeStatement V H :=
  ∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* BRIEF §3 F1 (acceptance target ⟺ chart Hodge statement) and F5 (no module constructs a cycle
  for arbitrary `V`).

## Result

**Abstract law.** Fix weights `w : Fin n → ℕ` with the superincreasing condition
`SuperincreasingFin w := ∀ i : Fin n, 2 * ∑_{j < i} w j < w i`
(the task's form, with the factor `2` so that decoding also works for DIFFERENCES of two patterns).
Let `ε : Fin n → ℤ` be the mutation pattern.

1. *Top weight dominates* (`decode_zero_range`, induction on `n` from the largest index).
   If `|ε i| ≤ 2` for all `i` and `∑_{i<n} ε i w i = 0`, then
   `|∑_{i<n} ε i w i| ≤ ∑_{i<n} |ε i| w i ≤ 2 * ∑_{i<n} w i < w n`,
   so `|ε n| * w n = |−∑_{i<n} ε i w i| < w n`; since `w n > 0`, `ε n = 0`. Repeat on `n − 1`.
2. *(a) `decode_zero_fin`* — `SuperincreasingFin w → (∀ i, |ε i| ≤ 2) → (∑ i, ε i * w i) = 0 → ∀ i, ε i = 0`.
3. *(b) `decode_injective_fin`* — patterns with `∀ i, |ε i| ≤ 1` and `∀ i, |ε' i| ≤ 1`:
   `(∑ i, ε i * w i) = (∑ i, ε' i * w i) → ε = ε'`. Apply (a) to `ε − ε'`, whose digits satisfy
   `|ε i − ε' i| ≤ |ε i| + |ε' i| ≤ 2`, and whose reading is `∑ ε i w i − ∑ ε' i w i = 0`.
4. *(c) `one_shot`* — `Function.Injective (fun ε : {ε : Fin n → ℤ // ∀ i, |ε i| ≤ 1} => ∑ i, ε.1 i * w i)`.
5. *(d) `pow_superincreasing`* — for `3 ≤ m`, `Superincreasing (fun i : ℕ => m ^ (i + 1))`, i.e.
   `2 * ∑_{j<i} m^{j+1} < m^{i+1}` for all `i`. Proof: `i = 0` gives `0 < m`; for `i + 1`,
   `2 * (S + m^{i+1}) < m^{i+1} + 2 m^{i+1} = 3 m^{i+1} ≤ m · m^{i+1} = m^{i+2}`.
   (`m = 2` is sharp-false: `2 * 2 = 4 = 2²`.) `pow_superincreasing_fin` transfers it to `Fin n`.

The sharpness remark matters for DOT: his weights are `m_i^{p−c}`. Choosing the independent
symbolic powers geometrically, `m_i = M^{i+1}`, gives weights `(M^{p−c})^{i+1}`, superincreasing
as soon as `M^{p−c} ≥ 3`, i.e. `M ≥ 3`, or `M = 2` with `p − c ≥ 2`. So the one-shot design is
available, but it FORCES the exponents `m_i` to grow geometrically — a designed mutation, not an
arbitrary one.

**Reading of DOT's formula.** `Q(J(m)) − Q(I) = −Σ_i m_i^{p−c} q([W_i])` is a signed reading whose
digits are the known coefficient changes `m_i^{p−c} − m_i'^{p−c}` and whose weights are the
integers `q([W_i])` (or vice versa once the `m_i` are chosen superincreasing). The theorem says:
whenever the effective weights are superincreasing, the single number `Q(J(m)) − Q(I)` determines
the mutation pattern `ε` with no second measurement. What the theorem does NOT say: it produces
no cycle and no information about a Hodge class `α`.

**Status of B.14: `REDUCED`.** The mutation `J(m)` lives on a SUPPLIED bank `W_1,…,W_n ⊂ C`
(DOT: "source extraction from ACTUAL conormal rank-jump bank, not universal acquisition of bank").
Its reading is a linear combination of the readings `q([W_i])` of existing components. Hence:
* if some `q([W_i]) ≠ 0` for a detector `q` with `q α ≠ 0`, the component `W_i` (pushed to
  codimension `p` along DOT's residual `T`) is itself a genuine cycle read by `q` — the acceptance
  target of F1 — so a bank that makes the reading `q`-visible IS a Hodge-strength supply
  (`HODGE-STRENGTH`, BRIEF F1: acceptance target ⟺ `ChartHodgeStatement`);
* if all `q([W_i]) = 0` for every detector `q`, the one-shot reading decodes `ε` but carries no
  `α`-information: navigation works, acquisition does not.
The decoding theorem is therefore a bookkeeping law for a bank one already has. DOT's own caveat
(`:36`, "smooth ample C gives all p-primes inside reg blind; genuine q hit needs singular-contact
or nonample/nonsplit carrier geometry") is exactly this obstruction.

**Exact surviving statement.** For arbitrary smooth projective `X` and `p`, and every detector
`q : H^{2p}(X,ℚ) →ₗ[ℚ] ℚ` and every `α ∈ rationalHodgeSubspace (H.hodgeBigrading p)` with
`q α ≠ 0`: produce components `W_1,…,W_n` (codimension-`p` cycles on `X`, or carriers with
residual push) with integers `c_i := q([W_i])`, not all zero, together with their values; then
`Z := W_{i₀}` for `c_{i₀} ≠ 0` satisfies `q (H.cycleClass p Z) ≠ 0`. Nothing in the repo constructs
such `W_i` for arbitrary `X` (BRIEF F5); the present work does not change that.

## Lean file (if any)
`GLMProposed/GLMS37W14.lean` (198 lines, `import Mathlib` only, no repo import). Theorems:
`decode_zero_range`, `sum_filter_val`, `sum_fin_eq_sum_range_pull`, `superincreasing_pull`,
`superincreasing_fin_of_range`, `decode_zero_fin` (a), `decode_injective_fin` (b), `one_shot` (c),
`pow_superincreasing`, `pow_superincreasing_fin` (d); `#print axioms` for each. Helpers:
`Superincreasing`, `SuperincreasingFin`, `pull`. All Mathlib identifiers used occur in owner files
that compile on CI (`Fin.sum_univ_eq_sum_range`, `Finset.sum_bij`, `Finset.abs_sum_le_sum_abs`,
`Finset.sum_range_succ`, `Finset.mul_sum`, `Finset.sum_sub_distrib`, `Fin.val_injective`,
`Fin.lt_def`, `abs_mul`, `abs_of_nonneg`, `le_abs_self`, `abs_pos`, `neg_abs`, `sub_eq_add_neg`,
`abs_neg`, `add_lt_add_right`, `Nat.pow_succ`, `Nat.mul_le_mul_right`, `exact_mod_cast`), except
`abs_add` and `Fin.sum_univ_eq_sum_range`'s exact statement form, which I could not confirm from the
sandbox (`raw.githubusercontent.com` returns 404): `abs_add` is a standard generic lemma;
`Fin.sum_univ_eq_sum_range` is used at `GSTNativeRootMomentSharpness.lean:35` in the form
`(∑ i : Fin n, f i.val) = ∑ k ∈ Finset.range n, f k`. Label: `ABSTRACT-LEAN-UNCHECKED` (never
compiled; `by_contra`/`linarith`/`Classical` may add `Classical.choice`, allowed).

## Places that supply the wanted cycle under another name
None found in S22. `GSTClassicalHodgeCycleLanding.lean:39-48` defines `FiberedBasisCycleBridge`
(`basisCycle : BasisIndex → codimensionCycles V.X p` with `H.cycleClass p (basisCycle i) = basis i`),
which is the wanted cycle as a STRUCTURE FIELD, supplied as a hypothesis; `:139-149` proves
`BigradedBettiHodgeStatement V H ↔ ∀ p, Nonempty (FiberedBasisCycleBridge V H p)` by `Classical.choose`
in both directions — a reformulation, not a supply. `GSTClassicalHodgePointClosureRelativeCut.lean`
supplies generic POINTS of cut components (`:333-344`, `:512-540`), not cycles, with no
multiplicity and no cycle class.

## Slice audit (S22, 6 modules, 1748 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTClassicalHodgePointClosureIrreducible | 113 | Reduced closure subscheme `pointClosureScheme V x` of a point; `IrreducibleSpace`, homeomorphic to `closure {x}`, generic point | No (feeds RelativeCut) | Pure scheme topology; no Hodge data, no cycles. `set_option maxHeartbeats` (owner style). |
| GSTTransferBridgeV2 | 295 | "Address" classification: `isClHodge p (addr f) ↔ isHodgeClass p f`; rank-one at every weight for `ℕ →₀ ℤ` compact ring | No (feeds FiberedCosmology projection half) | `isHodgeClass`/`isClHodge` are support conditions on coefficient arrays (`:182`), not the Hodge condition of `H.hodgeBigrading`; "Hodge transport" is a restatement of definitions. |
| GSTClassicalHodgeFiberedCosmology | 211 | Chosen basis of `rationalHodgeSubspace (H.hodgeBigrading p)`, embedded in `Σ p, BasisIndex →₀ ℚ`; `forgetMultiplicityToGST` projects every basis vector to one diagonal address | No | Linear-algebra bookkeeping; the projection collapses multiplicity (all basis directions → same address). Module states "No algebraic-cycle representative is assumed or constructed here" (`:27`). |
| GSTClassicalHodgeLimitlessCosmicMatrixUnits | 298 | Matrix units `E_{ij}` on `CompactCosmos` / `ℕ →₀ ℚ`; irreducibility `rationalCosmic_invariant_eq_top` | No | Combinatorics of `Finsupp`; "Poincaré read / Hodge write" is naming (`cosmicPairing f (cosmicProbe (i,i)) = f (i,i)` by definition, `:62`). No geometry of `X`. |
| GSTClassicalHodgePointClosureRelativeCut | 584 | Proper closed cuts of the point-closure scheme (separator equation `:177-220`, target-directed equation from strict specialisation); finiteness of coheight-one locus; every codim-`p+1` point is a component generic point of a directed cut in a codim-`p` closure | Indirectly: supplies candidate component points | Genuine Mathlib scheme theory, but cycles are never formed: no `AlgebraicCycle`, no `codimensionCycles`, no cycle class (module: "No Hodge data, cycle-class map, or Hodge-direction preimage enters the cut", `:144`). Cuts are reduced zero loci (`:141-142`), so no symbolic-power/multiplicity data. `attribute [local instance] MvPolynomial.gradedAlgebra`. |
| GSTClassicalHodgeCycleLanding | 247 | `FiberedBasisCycleBridge`; `BigradedBettiHodgeStatement ↔ ∀ p, Nonempty (FiberedBasisCycleBridge …)`; "irreducible landing theorem" | It IS the target, restated | The bridge is exactly the chart Hodge statement basis-wise (`HODGE-STRENGTH`): assumed as a structure field, extracted by `Classical.choose` (`:119-134`). The "limitless GST projection half" that is a theorem is the tautological half. |

Slice verdict: S22 is a coordinate/topology collar around the Hodge statement. Its final module
makes the residue explicit (basis-wise algebraicity = Hodge statement); no module supplies a cycle
or a `q`-visible component for arbitrary `X`. Nothing in S22 touches symbolic powers, `K(m)`, or
multiplicities — B.14's mutation has no owner-side formalisation in this slice.

## Repair notes (if a repair was assigned)
None assigned.

## What remains
1. `GLMProposed/GLMS37W14.lean` has never been compiled; the two unverified identifiers
   (`abs_add`, exact form of `Fin.sum_univ_eq_sum_range`) and the `simp only [pull, …]` unfolding of
   the helper definition `pull` are the likeliest CI failure points.
2. The `q([W_i])` bank: for arbitrary `X`, `p`, `q`, `α` as above, produce genuine cycles `W_i`
   with some `q([W_i]) ≠ 0` — `HODGE-STRENGTH` (equals the acceptance target, F1), `OPEN`.
3. The formalisation of DOT's mutation itself (`K(m) = ∩ I_{W_i}^{(m_i)}`, `Q(J(m)) − Q(I)`) on a
   scheme with a chosen ideal, and the proof that the effective weights are superincreasing for a
   designed `m`, are not attempted here; only the decoding law is.
