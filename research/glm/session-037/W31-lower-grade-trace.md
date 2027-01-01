# W31 — Transport a genuine lower-grade source back to X with nonzero trace (GLM session 037)

## Assignment
Boss's task D.31 (DOT `2027-01-01-1023-ist.md` §5): read the "horizontal primitive variation" paragraph, formalise the
abstract trace-transport law in a Mathlib-only file, give the status of D.31, audit slice S31 (`SLICES.md:300-306`).
Files: `GLMProposed/GLMS37W31.lean` (new), this report. No other file touched.

## Answer in one sentence
The transport of a divisor-supported class back to `X` through a generically finite trace is pure linear algebra
(`deg · q α ≠ 0` ⇒ some divisor component is read by `q`; the converse is false by cancellation), and D.31 is thereby
reduced to two named inputs that are NOT supplied: (i) a lower-grade Hodge statement on the divisor `D_i` and (ii) the
geometric vanishing `π*α|_U = 0`, for which DOT himself has no construction.   Label: `REDUCED` (transport law:
`ABSTRACT-LEAN-UNCHECKED`; input (i): `HODGE-STRENGTH` at grade `p-1`; input (ii): `OPEN`)

## Exact statements relied on (file:line, quoted)
* `research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md:100`: "New conditional route if actual proper generically
  finite π:Ybar→X smooth, dense genuine smooth p-cut family U→B, finite étale B'→B trivializes primitive local system and
  H^p(B',Q)=0 (e.g. B=A^p contractible). Degree transfer and horizontal formula give π*α|U=0. If complement actual SNC
  divisors D_i, supported pure class in Gysin sum H^{2p−2}(D_i) (authentic support/weight comparison; prior smooth-piece
  descent). Pair π*α self = deg π ∫α²≠0; at least one restriction to actual smooth divisor D_i nonzero. Lower-dimensional
  independently native QFSL on D_i + honest Hodge pairing provides actual p-cycle, push to original X q nonzero."
* Same file `:100` (barrier): "Connected projective base maps into it only constantly, so nontrivial actual smooth projective
  parameter family cannot pay condition in this form." `:102`: "No such arbitrary-X construction found."
* Owner target, `GSTStratificationGate.lean:115-118` (BRIEF §2): `ChartHodgeStatement V H p :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* BRIEF §3 F1 (acceptance target ⇔ `ChartHodgeStatement`), F5 (no Gysin, no pushforward of cycles, no Chow groups in
  Mathlib v4.33.0-rc2).

## Result
**Data.** `X` smooth projective of dimension `n`, `α ∈ H^{2p}(X,ℚ)` Hodge, a detector `q : H^{2p}(X,ℚ) → ℚ` with `q α ≠ 0`.
Postulated by DOT: `π : Ȳ → X` proper generically finite (`Ȳ` smooth, `deg π ≠ 0`), an open `U ⊂ Ȳ` whose complement is
SNC, `D = Ȳ \ U = ⋃_{i ∈ s} D_i`, and the vanishing (ii) `π*α|_U = 0`.

**The chain (what the transport gives).**
0. (classical, unimplemented) Gysin exactness of the pair `(Ȳ, U)` gives `γ ∈ H^{2p-2}(D)(-1)` with `i_* γ = π*α`;
   Mayer–Vietoris surjectivity `⊕_i H^{2p-2}(D_i)(-1) → H^{2p-2}(D)(-1)` and strictness of these morphisms of Hodge
   structures give Hodge classes `β i ∈ H^{2p-2}(D_i)(-1)`, of type `(p-1, p-1)`, with `π*α = ∑_{i∈s} i_{i*} (β i)`.
   This is DOT's "authentic support/weight comparison". Write `π` for the linear map `∑-summand ↦ π_* i_{i*}`, so
   `π (∑ i ∈ s, β i) = π_* π* α`.
1. (d) Projection formula: `π (∑ i ∈ s, β i) = deg π • α`, hence `q (π (∑ i ∈ s, β i)) = deg π · q α ≠ 0`.
2. (b) Linearity: `∃ i₀ ∈ s, q (π (β i₀)) ≠ 0` — a genuine divisor `D_{i₀}` carries a class read by `q` after pushforward.
3. (i) Lower-grade source on `D_{i₀}` (smooth projective, dimension `n-1`): the detector `q' := q ∘ (π_* i_{i₀*})` reads the
   Hodge class `β i₀`; a chart-Hodge statement at `(D_{i₀}, p-1)` returns a genuine codimension-`(p-1)` cycle `W` on
   `D_{i₀}` with `q' (cl W) ≠ 0`.
4. (classical, unimplemented) `Z := π_* i_{i₀*} W` is a genuine codimension-`p` cycle on `X`; naturality of the cycle class
   under proper pushforward gives `cl Z = π_* i_{i₀*} (cl W)`, so `q (cl Z) ≠ 0`. This is the F1 acceptance target.

**The laws** (`GLMProposed/GLMS37W31.lean`, `E F` ℚ-vector spaces, `π : E →ₗ[ℚ] F`, `q : F →ₗ[ℚ] ℚ`, `s : Finset ι`,
`β : ι → E`; total class `∑ i ∈ s, β i`):
* (a) `nonzero_pairing_gives_nonzero_component : (∑ i ∈ s, β i) ≠ 0 → ∃ i ∈ s, β i ≠ 0` — contrapositive of `Finset.sum_eq_zero`.
* (b) `read_push_needs_read_component : q (π (∑ i ∈ s, β i)) ≠ 0 → ∃ i ∈ s, q (π (β i)) ≠ 0` — `map_sum`, then `Finset.sum_eq_zero`.
* (c) The implication `(∃ i ∈ s, ∃ v, β i = c • v ∧ q (π v) ≠ 0) → q (π (∑ i ∈ s, β i)) ≠ 0` is FALSE.
  `transport_lower_grade_source_is_false` witnesses it with `s = {0, 1}`, `β 0 = v`, `β 1 = -v`: the premise holds at `i = 0`
  (`c = 1`), and the total read is `q (π (v + (-v))) = 0`. `not_transport_lower_grade_source` states the refutation of the
  universally quantified implication whenever some vector is read.
* (c') `single_read_component : i₀ ∈ s → (∀ i ∈ s, i ≠ i₀ → q (π (β i)) = 0) → q (π (β i₀)) ≠ 0 → q (π (∑ i ∈ s, β i)) ≠ 0`
  (`Finset.sum_eq_single`; `i₀ ∈ s` is necessary — without it the hypothesis is vacuous and the conclusion false).
* (d) `trace_multiplies : q (π (d • v)) = d * q (π v)`; `deg_transport : b = deg • v → q (π b) = deg * q (π v)`;
  `deg_transport_ne_zero_iff : deg ≠ 0 → (q (π b) ≠ 0 ↔ q (π v) ≠ 0)` (`mul_eq_zero`, `mul_ne_zero`).

**Why (c) is harmless for the chain, and why DOT's self-pairing is not needed.** The chain uses only (b), at the single index
`i₀` that (b) produces; it never passes from one component to the total. Cancellation can only make OTHER components unread,
which (c') covers. DOT's step "Pair π*α self = deg π ∫α² ≠ 0" needs `α² ≠ 0`, so it is vacuous unless `4p = n` and `α` is not
nilpotent (`X = E₁ × E₂ × E₃`, `α = pr₁* [pt] ∈ H²`, has `α² = 0`), and (a) with the self-pairing says nothing about the given
`q`. Steps 1–2 need only `q α ≠ 0`, which holds for some `q` whenever `α ≠ 0`. So the honest Hodge pairing is not an ingredient
of the transport.

**Status of D.31.**
* Steps 1–2: proved abstractly (`ABSTRACT-LEAN-UNCHECKED`, never compiled). Steps 0 and 4: classical (Gysin, Mayer–Vietoris,
  strictness, pushforward of cycle classes), not in Mathlib v4.33.0-rc2 (F5), not Hodge-strength.
* Input (i): `HODGE-STRENGTH` at lower grade. It is the acceptance target of F1, i.e. `ChartHodgeStatement` at `(D_{i₀}, p-1)`,
  for one class. Trivial for `p = 1` (`β i₀ ∈ H⁰(D_{i₀})`, algebraic); open in general for `p ≥ 2`.
* Input (ii): `OPEN`. DOT's two barriers (`:100`, `:102`) show the vanishing cannot be paid by a non-constant smooth projective
  family, nor by a reparametrised fixed affine family. Nothing in the repo constructs `π`, `U`, or the vanishing.
* Consequence: D.31 reduces the Hodge statement at grade `p` on `X` to (ii) on `X` plus the Hodge statement at grade `p-1`
  on a divisor `D_{i₀} ⊂ Ȳ`. An induction on `p` would need (ii) for every Hodge class on every smooth projective `X`.

## Lean file
`/home/z/projects/draft-78f841c9-da56-41e4-9488-11ef308278f5/work/HC-PROOF/GLMProposed/GLMS37W31.lean` (131 lines,
`import Mathlib` only). Theorems: `nonzero_pairing_gives_nonzero_component`, `read_push_needs_read_component`,
`transport_lower_grade_source_is_false`, `not_transport_lower_grade_source`, `single_read_component`, `trace_multiplies`,
`deg_transport`, `deg_transport_ne_zero_iff`; `#print axioms` for each. Mathlib identifiers used (`Finset.sum_eq_zero`,
`Finset.sum_eq_single`, `Finset.sum_insert`, `Finset.sum_singleton`, `map_sum`, `map_smul`, `smul_eq_mul`, `mul_eq_zero`,
`mul_ne_zero`, `push_neg`) all occur in owner `.lean` files. Label: `ABSTRACT-LEAN-UNCHECKED`. Expected axioms:
`[propext, Classical.choice, Quot.sound]`.

## Places that supply the wanted cycle under another name
None found in S31. Closest: `GSTClassicalHodgeProjectiveCorrespondenceAlgebra.lean:56` (`smoothProjectiveNativePushforward V f
p`) pushes cycles along endomorphisms `f : V.X ⟶ V.X` only — same variety, no lower-grade source;
`GSTClassicalHodgeKernelStableOperatorAlgebra.lean:766` uses `liftedCycleOperator`, a linear lifting whose own docstring
(`:747-750`) says it is "not evidence that the lifted operator is induced by an algebraic correspondence".

## Slice audit (S31, `SLICES.md:300-306`, 2382 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTClassicalHodgeCanonicalLimitlessNaturalityCrown | 155 | `CanonicalCosmicNaturality p` (:61-67: the cosmic read/write operator preserves `AlgebraicFiber`) + one nonzero algebraic seed + `SeedPropagationFamily` ⇒ `BigradedBettiHodgeStatement` (:130-141) | No | `hodge_weight` (:92-105) concludes exactly `ChartHodgeStatement`, but from `hseed : AlgebraicFiber ≠ ⊥` at the same weight and `hcosmic` — both unconstructed; `CanonicalCosmicNaturality` is itself a Hodge-type assertion |
| GSTClassicalHodgeProjectiveCorrespondenceAlgebra | 198 | span of `smoothProjectiveNativePushforward V f p` over `f : V.X ⟶ V.X` (:54-67); closed under `+`, `•`, finite sums (:79-101); point presentations (:111-130) | No | Operator algebra on the cycle space of one variety; no cycle with a prescribed read is produced; content sits in `smoothProjectiveNativePushforward` (imported) |
| GSTClassicalHodgeNativeArsenalRepresentation | 171 | structure `NativeArsenalRepresentation` (:47-59): for every basis pair `(i,j)` a `CycleClassOperatorPair` realising `hodgeMatrixUnit i j`; one algebraic seed ⇒ `AlgebraicHodgeSubspace = ⊤` (:114-120) | No | The structure is the hypothesis; `range_stable` (:64-71) is the commuting-square field of `CycleClassOperatorPair`, i.e. the unproved supply; existence never shown |
| GSTClassicalHodgeCanonicalAmbientArsenal | 153 | extends matrix units to ambient cohomology by `LinearMap.exists_extend` (:62-65); manufactures the representation from point kernels (:129-137) | No | Requires `K : ∀ i j, AmbientMatrixUnitPointKernel …` (:130-131) — never constructed; extension is a `Classical.choose`, non-canonical |
| GSTClassicalHodgeNativeOperatorCohomologyRealization | 746 | `KernelStable` (:46-49); kernel-stable operator ⇒ `CycleClassOperatorPair`; class-range projection/retraction; defect coordinate; `everyNativeOperator_has_zero_defect` (:661), `nonzero_defect_blocks_every_native_operator` (:671), `hodgeWeight_iff_intrinsicDefect_zero` (:700-705) | No | Exact reformulation, not progress: target ⇔ defect coordinate vanishes on the Hodge fiber; every native operator has zero defect (:661-665), so none can leave the algebraic range; `classRangeRetraction` is a choice of section |
| GSTClassicalHodgeKernelStableOperatorAlgebra | 959 | kernel stability closed under `0, id, +, -, •, ∘, ^, ∑` (:43-118); block decomposition and `triangularCoordinateEquiv` (:552-625); `cohomologyNativeRealizable_iff_classToDefectBlock_zero` (:751), `no_nativeRealization_of_nonzero_classToDefect` (:772), `pureClassToDefectOperator_nonGeometric` (:811), `nonzero_defect_survives_injective_dynamics` (:915) | No | Pure operator algebra on one chart; the realisable operators are exactly the range-preserving ones (:751-767), hence can supply no new class; defect action is negative (no-realisation) information only |

Slice-wide: all six modules live inside one chart `(V, H, p)` with `H.cycleClass` as given data. None involves a second
variety, a map `π : Ȳ → X`, or a divisor `D_i`; the lower-grade transport of D.31 has no counterpart in S31. All six
set `maxHeartbeats` (owner files; forbidden only for GLM files).

## What remains
Input (ii), exactly: for every smooth projective `X`, every `p`, and every nonzero `α ∈ Hdg^{p,p}(X) ⊂ H^{2p}(X,ℚ)`, there exist
a smooth proper `Ȳ`, a proper generically finite `π : Ȳ → X`, an open `U ⊂ Ȳ` with SNC complement such that `U` is the smooth
locus of a p-cut family over a base `B` admitting a finite étale `B' → B` with `H^p(B',ℚ) = 0`, and `π*α|_U = 0` in
`H^{2p}(U,ℚ)`. `OPEN`; DOT's barriers (`:100`, `:102`) speak against the projective and the reparametrised-affine forms.

Input (i), exactly: for the smooth projective `D_{i₀}` of dimension `n-1`, the class `β i₀ ∈ Hdg^{p-1,p-1}(D_{i₀})` produced in
step 0, and every linear `q' : H^{2p-2}(D_{i₀},ℚ) → ℚ` with `q' (β i₀) ≠ 0`, a genuine codimension-`(p-1)` cycle `W` on
`D_{i₀}` with `q' (cl W) ≠ 0`. `HODGE-STRENGTH` at grade `p-1` (special case of the F1 target on `D_{i₀}`); trivial at `p = 1`.

Steps 0 and 4 (Gysin exactness with Hodge lifting; naturality of cycle class under proper pushforward) are classical but
unimplemented in Mathlib and absent from the repo.
