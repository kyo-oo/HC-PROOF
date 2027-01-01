# W17 — Identify the native pivot u and its primitive pieces (trap law)  (GLM session 037)

## Assignment
Task C.17: read Astra's `grow_train` / `word_or_native_trap` (`GSTSWordFusion.lean`), identify what the pivot
`u` is and what the "native trap" disjunct asserts, and prove the abstract TRAP LAW in a Mathlib-only file.

## Answer in one sentence
The pivot is a nonzero element of the prior span built by `pivot` as "newest output minus a prior combination
that cancels every earlier read"; the trap disjunct is the `n = 1` instance of the abstract trap law (b) for
**rank-one** licensed letters only, its "every licensed word preserves the prior range" hypothesis is NOT
expressed anywhere in Astra's file (it is not needed for rank-one letters and is false in general), and the
trap law is written in `GLMProposed/GLMS37W17.lean`.   Label: ABSTRACT-LEAN-UNCHECKED

## Exact statements relied on (file:line, quoted)

`GSTSWordFusion.lean:295-304` — the pivot and its primitive pieces:
```lean
theorem pivot {n : ℕ} (h : controls z v f n) (fresh : raw z v n ∉ prior z v n) :
    ∃ u ∈ prior z v (n+1), u ≠ 0 ∧ ∀ i < n, f i u = 0 := by
  obtain ⟨y,hy,eq⟩ := h (fun i => f i.val (raw z v n))
  refine ⟨raw z v n - y,Submodule.sub_mem _ (member z v (Nat.lt_succ_self _))
    (prior_mono z v (Nat.le_succ _) hy),?_,?_⟩
```
`GSTSWordFusion.lean:342-345` — the train:
```lean
structure Train (n : ℕ) : Prop where
  letters : ∀ i < n, L (letter v f i)
  ready : ∀ m ≤ n, controls z v f m
  fresh : ∀ i ≤ n, raw z v i ∉ prior z v i
```
`GSTSWordFusion.lean:413-415` — the trapped pivot as `grow_train` returns it (under `variable (L : Module.End ℚ H → Prop)`, `:340`):
```lean
        ∃ u ∈ prior z v (n+1), u ≠ 0 ∧
          ∀ (g : H →ₗ[ℚ] ℚ) (b : H), L (g.smulRight b) →
            g.smulRight b u ∈ prior z v (n+1)) := by
```
`GSTSWordFusion.lean:480-488` — the theorem:
```lean
theorem word_or_native_trap [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = a ∧ C.IsKrylovCyclic) ∨
    ∃ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
      q α.val ≠ 0 ∧ H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧
      q (H.cycleClass p b) = 0 ∧
      ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) →
        q (g.smulRight y (H.cycleClass p b)) = 0 := by
```
`GSTSWordFusion.lean:548-549` — the final step of the trap branch (`sub : prior z v (n+1) ≤ P`, `blind : ∀ x ∈ P, q x = 0`):
```lean
  exact ⟨pin (sub hu),nonzero,blind _ (sub hu),
    fun g y auth => blind _ (sub (stuck g y auth))⟩
```
`GSTSOriginalWord.lean:19-22` — what `licensed` means:
```lean
def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
  (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
  ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
    A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)
```
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:256-262` — words are ℚ-combinations of letters:
`realizedWordPair ((q,R) :: W) = CycleClassOperatorPair.add (CycleClassOperatorPair.smul q R.operatorPair) (realizedWordPair W)`;
`:265-271` `realizedWord_range_stable`: every realized word's cohomology operator carries `LinearMap.range (H.cycleClass p)` into itself.

## Result

### 1. What the pivot is
* **Primitive pieces.** `u := raw z v n - y` where `raw z v n` is the newest raw output and `y ∈ prior z v n`
  is chosen (`controls`) so that `f i y = f i (raw z v n)` for all `i < n`. Hence `∀ i < n, f i u = 0`: the pivot
  is blind to every earlier incoming read. That is its "primitivity". This blindness is used only inside
  `grow_train` (to make `append_fold` work when the trap does NOT occur); it is not part of the trap output.
* **Assumptions carried.** `u ∈ prior z v (n+1) = span ℚ {raw z v i : i < n+1}` (inside the prior span) and
  `u ≠ 0` (nonzero). The seed needs `hz : z ≠ 0` (`:410`) so that `fresh` holds at step 0; the chart needs
  `[FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]` and the budget `finrank ℚ U + 1` (`:491`, `:521-525`)
  forces the trap branch whenever `C` is not cyclic.
* **In the trap branch** `u` is transported: `u ∈ P` (`:498-503`), `P ≤ U` (`:504-507`), and `native`
  (`:526-530`) gives a genuine cycle `b` with `hb : H.cycleClass p b = u`. So the trapped class is nonzero,
  native (a genuine cycle class), Hodge, and invisible to `q`.

### 2. What the native trap disjunct asserts
There exist a Hodge class `α`, a detector `q` with `q α ≠ 0`, and a genuine codimension-`p` cycle `b` such that
`H.cycleClass p b ≠ 0` is Hodge, `q (H.cycleClass p b) = 0`, and **every licensed rank-one letter** `g.smulRight y`
sends `H.cycleClass p b` into `ker q`. (`α ∉ P`, `:531-545`.)

### 3. Correspondence: Astra's trap ↔ abstract trap law (b)
`fun g y auth => blind _ (sub (stuck g y auth))` is literally: for `W := g.smulRight y` licensed,
`W u ∈ K` (`stuck`), `K := prior z v (n+1)` `≤ P`, `P ⊆ ker q`. That is the `n = 1` case of
`q ((W ^ n) u) = 0`. Abstract law (b) (`trap_of_invariant`), with `K := prior z v (n+1)` and
`S := {g.smulRight y | licensed H p (g.smulRight y)}`, gives the whole Krylov span inside `K`, hence
`q ((W ^ n) u) = 0` for all `n`, under the hypothesis (a) that `W` preserves `K`.
For rank-one letters that hypothesis is unnecessary: `rank_one_trap_of_stuck` (e) proves that `W u ∈ K` alone
traps the whole orbit — if `g u = 0` every positive iterate is `0`; otherwise `y = (g u)⁻¹ • (g u • y) ∈ K`,
so `W x = g x • y ∈ K` for every `x ∈ K` and (a') applies. So Astra's trap disjunct already *implies* the
orbit-completed blindness for every licensed rank-one letter, although the theorem states only `n = 1`.

### 4. The hidden hypothesis
"The trap only binds if every licensed word preserves the prior range." **Not expressed in Astra's file, and not
needed there.** `stuck` is not derived from invariance; it is the complementary branch of
`by_cases stuck : ∀ g b, L (g.smulRight b) → g.smulRight b u ∈ prior z V (n+1)` (`:433-438`): either some
licensed rank-one letter moves `u` out of `prior` (then `append_fold` grows the train) or none does (trap).
`grow_train` holds for an arbitrary predicate `L` (`:340`) — no hypothesis on `L` beyond `Train.letters`.
The price is that the trap quantifies over rank-one letters only (`:414`, `:487`). For a general licensed word
(`licensed_join` builds `A + q • B`, `GSTSOriginalWord.lean:25-26`; letters are arbitrary realized correspondence
operators, not rank-one) the theorem says nothing, and nothing asserts that such a word preserves `prior`.
For `L = licensed H p` that invariance is **false in general**: `Train.fresh` (`:345`) records exactly that
licensed rank-one letters moved outputs out of the prior span. What is true is weaker: by the first conjunct of
`licensed` and `realizedWord_range_stable`, every licensed word preserves `LinearMap.range (H.cycleClass p)`, and
by the second conjunct it preserves `U` — so (a)/(b) hold for those two `K`, but `q` is blind only on `P`.

### 5. The escape iff (d) — a correction to the task's phrasing
`(∃ n, (W ^ n) u ∉ K) → ¬(∀ x ∈ K, W x ∈ K)` is the contrapositive of (a) (`not_invariant_of_escape`).
The converse is false: `F = ℚ³`, `K = span {e₁, e₂}`, `u = e₁`, `W (x₁, x₂, x₃) = (x₁, 0, x₂)` keeps the orbit
in `K` but destroys `e₂`. The true iff is with preservation restricted to the Krylov span of `u`
(`escape_forces_noninvariance`); its two directions are (a)-for-one-letter and (b)'s span argument.

## Lean file
`GLMProposed/GLMS37W17.lean` (148 lines, `import Mathlib` only). Label: **ABSTRACT-LEAN-UNCHECKED**.
`invariant_of_letter`, `invariant_of_letters` (a), `trap_of_invariant` (b), `linear_closure_invariant` (c),
`escape_forces_noninvariance` (d, iff), `not_invariant_of_escape`, `no_escape_of_invariant`,
`rank_one_trap_of_stuck` (e); `#print axioms` for all eight (expected `[propext, Classical.choice, Quot.sound]`
via `by_cases`/`by_contra`). Every Mathlib identifier occurs in a repo `.lean` file (grep). Typing note: letters
that are raised to a power are bound as `Module.End ℚ F` (the typing of the CI-green `GLMSingleWord.lean:98`)
because `Monoid (F →ₗ[ℚ] F)` on the arrow type could not be verified online (both candidate Mathlib paths
returned 404 at the tag); `S : Set (F →ₗ[ℚ] F)` is kept and `W ∈ S` typechecks by defeq. Proof of (a') copies the
shape of `GLMSingleWord.pow_apply_mem_of_invariant` (`GLMSingleWord.lean:98-102`).

## Places that supply the wanted cycle under another name
- `GSTSWordFusion.lean:482-483` / `:492-495` — `recover_on_X` supplies a certificate `C` with `C.seedCycle = a`; if
  `C.IsKrylovCyclic` this is the cyclic certificate (first disjunct). It does not give a cycle for a given `(α, q)`.
- `GSTSWordFusion.lean:484-488` — the trap branch supplies a genuine cycle `b` with `H.cycleClass p b ≠ 0`, but
  with `q (H.cycleClass p b) = 0` for a `q` that sees `α`: it is a witness of *failure* for that detector, the
  opposite of the wanted cycle. none found that supplies it.

## Slice audit (S05: 9 modules, 1868 lines by `wc -l`)
Import status: all nine are inside the 212-module import closure of `GSTHodgeProofSpine`, only because
`GSTCanonicalSevenAxisBridge` is imported at line 2 by `GSTHodgeAssault`, `GSTClayOfficial`, `GSTLefschetzCrown`
and `GSTTransferBridge`. None of the 117 top-level declaration names of the nine modules is referenced in the
target-critical files (`GSTHodgeProofSpine`, `GSTHodgeSingleHypothesisOrbitCore`, `…KrylovFinale`,
`…ClosedCorrespondenceAlgebra`, `GSTCanonicalGenuineFamily`, `GSTUniversalGenuineClosure`,
`GSTGeometricRealizationStage2D`, `GSTStratificationGate`, `GSTSWordFusion`): grep count 0 for each file.
All nine: no `sorry`; each carries a `set_option maxHeartbeats`. Content is ternary-digit / carry arithmetic of
`4^K` streams; no scheme, cycle, cohomology or Hodge class occurs in any of them.

| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTFourPowerDirectCreationMaster | 129 | `CreationCertificate (4^K) ↔ CommonTwo K` (`commonTwo_iff_creation_certificate`) | No (cone ballast) | both sides existentials over a row `p`; an equivalence, supplies no certificate for any `K` |
| GSTFourPowerDirectFailedRelocationState | 214 | failed relocation ⇒ rigid carry-3 / non-2 digit state on the next sheet | No | conditional on a `CommonTwo` row existing at `K` and `K+1`; nat arithmetic only |
| GSTInfiniteCoupledLedger | 247 | past/future information ledger `seededPast`, `CoupledState.parentPast/childPast` for seeded x4 streams | No | only S05 module with no `#print axioms` (0); conservation is of an integer mass, not of any geometric object |
| GSTInfiniteGateTransport | 141 | `coupled_happy_transports_information`: a Happy gate re-encodes into the next carry | No | rests on the structure hypothesis `InfiniteBadCoupledControl A initial` (`GSTInfiniteBadTransport.lean:132`) and a `Happy` hypothesis at step `j` |
| GSTU2DEventTransport | 182 | `HappyCell`, `eventDensity` (ℤ potential), `happy_iff_eventDensity_positive` | No | bounded-digit hypotheses `hC : C < 4`, `hd : d < 3`; an `Int` "density" sign test, no geometry |
| GSTFourPowerAffineChannelAutomaton | 261 | ternary channel automaton of `x ↦ 4x + c`: `channelOrbit`, `pairCommonTwo_channel_iff` | No | statements about `% 3`/`/ 3` digits of `ℕ` only |
| GSTU2DExactCrossingCharge | 369 | integer charges `digitPotential`, `carryPotentialX`, `crossDensity`, `reverseCrossCode` with exact local identities | No | "charge"/"density" are arbitrary ℤ weights (19/56/21); nothing is transported geometrically |
| GSTCanonicalSevenAxisBridge | 185 | `Space` (`null`/`altMinus`/`gstPlus`), `spaceOfCarry`, `Vertex`, `event`; the one module the Hodge cone imports | Imported by the cone, used by none of the target-critical files | the `Space` here is a 3-valued carry label, not a geometric space; this import is what drags S05 into the target closure |
| GSTFourPowerAffineClassifierBridge | 140 | `commonTwo_iff_channel_one`, `noCommonTwo_*` ternary classification of the affine orbit | No | pure `ℕ` residue classification |

## Repair notes
None assigned.

## What remains
OPEN — the orbit-completed trap for *general* licensed words is neither proved nor refuted by Astra's theorem:
`∀ (W : Module.End ℚ E), licensed H p W → ∀ n : ℕ, q ((W ^ n) (H.cycleClass p b)) = 0` (same `α, q, b`).
By (a) it holds for every licensed `W` that preserves `prior z v (n+1)`; no such preservation is available
(`licensed` gives preservation of `range (H.cycleClass p)` and of `U` only), and `stuck` does not reach a letter
`R.operatorPair` that is not rank-one. Also OPEN: whether every licensed word decomposes into licensed rank-one
letters (then (e) + linearity would close the gap).
