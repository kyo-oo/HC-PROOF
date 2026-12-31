# W3-C — The atomic route of the Quanta-Flux closure: `read_atom`, `PairSignal`, `hit_iff_pair`

Wave 3, pair C. All Lean quotes are verbatim from `d3b23085` (branch `glm53/universal-gst-word`). Scratch: `/tmp/w3c/w3c_pairsignal.py` (`python3 -I`, `Fraction` only, seed 20270101; no repo code executed). GLM-PROPOSED Lean: `glm/lean/GLMPairW3C.lean` (header GLM-PROPOSED, UNCHECKED — no toolchain was run). Statements of mine are labelled GLM-PROPOSED.

## 0. Answer

* `hit_iff_pair` (GSTQuantaFluxClosure.lean:273-279) does reduce the hit to two actual point cycles on the original `V.X`: `CodimensionPoint V.X p = {x : V.X // Order.coheight x = p}` and `codimensionPointCycle V.X p x` is the native Mathlib cycle `Function.locallyFinsuppWithin.single x.1 (1 : ℚ)` (GSTNativeCodimensionCyclePresentation.lean:33-48). The equivalence holds for one and the same word `A` and needs `pureAtoms`.
* `pureAtoms` follows from the spine law at the canonical family: `atomRead H p x` is *by definition* `H.cycleClass p (codimensionPointCycle V.X p x)`, a native cycle, so `(inp.spine V).algebraic_is_hodge p _` is exactly it; the repo names this `canonical_pointClass_is_hodge` (GSTCanonicalGenuineFamily.lean:331-337). It does **not** hold at an arbitrary `H` (§1.3).
* The reduced statement is **the same obligation in atomic form**, not something constructible from free data. (i) It is equivalent to the hit for the same `A`, so the `∃ A, licensed ∧ Quiet` is not discharged. (ii) At a weight with a nonzero cycle class, the reduced statement implies `U ≤ pointCycleClassSpan`, i.e. the Hodge statement of that weight (GLM-PROPOSED, §3.3). (iii) "A moves some atom off its line" neither implies nor is implied by a pair signal (§2.3).
* The hypothesis of `hit_of_pair` that is not available at the canonical family is `quiet : Quiet H p q d A` (with the word `A` itself, `lic` in `hit_iff_pair`). Every other hypothesis is constructed by the spine, supplied by the stopped run, or is the reduced obligation (§3.2).
* The atomic route is not the birth of a new cycle: `pair_of_hit` consumes a supplied hit and extracts two atoms by nonconstructive existence from the atomic range theorem (§4).

## 1. Exact statements

Local notation (GSTQuantaFluxClosure.lean:61-64): `E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace (H.hodgeBigrading p)`; `ClassicalHodgeFiber V H p` is an abbrev of the same subspace (GSTClassicalHodgeFiberedCosmology.lean:44-48).

### 1.1 Definitions

| name | file:line | definition |
|---|---|---|
| `atomRead` | GSTQuantaFluxClosure.lean:203-204 | `def atomRead (x : CodimensionPoint V.X p) : E := H.cycleClass p (codimensionPointCycle V.X p x)` |
| `PairSignal` | :223-226 | `def PairSignal (q : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop := ∃ x y : CodimensionPoint V.X p, q (atomRead H p x) * q (A (atomRead H p y)) ≠ q (atomRead H p y) * q (A (atomRead H p x))` |
| `Quiet` | :69-72 | `∀ z : codimensionCycles V.X p, H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 → d (H.cycleClass p z) = 0 → ∃ c : ℚ, A (H.cycleClass p z) = c • H.cycleClass p z` |
| `FinalPush` | :141-145 | `∀ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p), q α.val ≠ 0 → H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 → d (H.cycleClass p z) ≠ 0 → ∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0` |
| `pointCycleClassSet` | GSTClassicalHodgeAtomicSpan.lean:40-44 | `Set.range (fun x : CodimensionPoint X p => cl (codimensionPointCycle X p x))` |
| `pointCycleClassSpan` | :48-51 | `Submodule.span ℚ (pointCycleClassSet p cl)` for any `cl : codimensionCycles X p →ₗ[ℚ] Coh` |
| `CodimensionPoint` | GSTNativeCodimensionCyclePresentation.lean:33-34 | `abbrev CodimensionPoint (X : Scheme.{u}) (p : Nat) := {x : X // Order.coheight x = p}` |
| `codimensionPointCycle` | :37-48 | `⟨Function.locallyFinsuppWithin.single x.1 (1 : ℚ), _⟩` with support `{x}`; lands in `codimensionCycles X p` (GSTGeometricRealizationStage2D.lean:42-59: `Z.support ⊆ {x | Order.coheight x = p}`) |

`licensed` (GSTSOriginalWord.lean:19-22): `(∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧ ∀ y ∈ U, A y ∈ U`.

### 1.2 The six closure lemmas and the range theorem (hypotheses classified)

Classes: **C** = CONSTRUCTED (available at the canonical family from definitions or spine laws); **S** = SUPPLIED-NO-CONSTRUCTOR (handed in by a caller; no repo theorem produces it for the needed instance); **T** = TARGET-IN-DISGUISE (a nonzero reading of the kind `FinalPush` must produce).

| lemma | file:line | hypotheses → conclusion | class |
|---|---|---|---|
| `transfer_hit` | :186-192 | `quiet`, `z w`, `hz : cl z ∈ U`, `qz : q (cl z) = 0`, `dz : d (cl z) ≠ 0`, `hw : cl w ∈ U`, `qw : q (cl w) = 0`, `hit : q (A (cl w)) ≠ 0` → `q (A (cl z)) ≠ 0` | `hit` T; `quiet` S; `hz`, `hw` C (canonical) / S (arbitrary `H`); `qz`, `dz` S (Blocked :125); `qw` C by arithmetic in `hit_of_pair` |
| `read_atom` | :208-210 | `(f : E →ₗ[ℚ] ℚ) (z) (h : f (H.cycleClass p z) ≠ 0)` → `∃ x : CodimensionPoint V.X p, f (atomRead H p x) ≠ 0` | `h` T; uses `smoothProjective_cycleClass_range_eq_atomic_span` (:218) |
| `pair_of_hit` | :230-233 | `(lic : licensed H p A) (z) (qz) (hit : q (A (cl z)) ≠ 0)` → `PairSignal H p q A` | `lic` S; `qz` S; `hit` T; no purity used |
| `hit_of_pair` | :253-260 | `quiet`, `z`, `hz`, `qz`, `dz`, `x y`, `hx : atomRead H p x ∈ U`, `hy : atomRead H p y ∈ U`, `signal` (the `PairSignal` inequality at `x y`) → `q (A (cl z)) ≠ 0` | `quiet` S; `z hz qz dz` S; `x y signal` = reduced obligation (T at canonical family); `hx hy` C (canonical) / S (arbitrary `H`) |
| `hit_iff_pair` | :273-279 | `lic`, `quiet`, `z`, `hz`, `qz`, `dz`, `pureAtoms : ∀ x, atomRead H p x ∈ U` → `q (A (cl z)) ≠ 0 ↔ PairSignal H p q A` | `lic`, `quiet` S; `z hz qz dz` S; `pureAtoms` C (canonical) / S (arbitrary `H`) |
| `close_family` (consumer) | :168-171 | `(fin) (start : ∀ V p, Start (data V) p) (push : ∀ V p, FinalPush (data V) p)` → `GSTHypothesis data` | `push` is the whole missing input |
| `smoothProjective_cycleClass_range_eq_atomic_span` | GSTClassicalHodgeAtomicSpan.lean:129-136 | no hypothesis beyond `V : SmoothProjectiveComplexScheme`; `LinearMap.range (H.cycleClass p) = pointCycleClassSpan p (H.cycleClass p)` | C (`letI : CompactSpace V.X := smoothProjectiveCompactSpace V`, :135; any `H`) |

`Blocked` (:75-79) supplies `α q d z` with `q α.val ≠ 0`, `cl z ∈ U`, `q (cl z) = 0`, `d (cl z) ≠ 0` and `∀ A, licensed H p A → Quiet H p q d A → q (A (cl z)) = 0`. In `word_or_blocked` these are constructed from the stopped run: `α` by `Classical.byContradiction` (:108-117), `q` by `exists_linearFunctional_separating_submodule P α.val out` (:118), `d` by `last_read` (:121), `z` by `native n le_rfl` (:122), `hz qz dz` by `pin`, `blind`, `read` (:125). Nothing constructs `A`.

### 1.3 `pureAtoms`

At the canonical family `H = canonicalGenuineFamilyOf inp V` (:296-299):

```
theorem canonical_algebraic_is_hodge (inp : ClassicalG0Inputs) (V) (p) (Z : codimensionCycles V.X p) :
    (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) :=
  (inp.spine V).algebraic_is_hodge p Z                                        -- GSTCanonicalGenuineFamily.lean:321-326
theorem canonical_pointClass_is_hodge (inp) (V) (p) (x : CodimensionPoint V.X p) : … :=
  (inp.spine V).pointClass_is_hodge p x                                       -- :331-337
```

Since `atomRead H p x` is `H.cycleClass p (codimensionPointCycle V.X p x)` by `rfl` and `codimensionPointCycle V.X p x : codimensionCycles V.X p`, `pureAtoms := canonical_pointClass_is_hodge inp V p` has exactly the required type (via `GeometricCycleClassSpine.pointClass_is_hodge`, itself `G.algebraic_is_hodge p _`, GSTClassicalHodgeGeometricCycleClassSpine.lean:97-103). So at the canonical family `pureAtoms`, and also `hz`, `hw` for every native cycle, are CONSTRUCTED from the record field `inp.spine` (a named hypothesis of the input record, G0-D, not an extra assumption).

At an arbitrary `H` it fails. `HodgeBigradedBettiData` (GSTGeometricRealizationStage2G.lean:126-137) has three fields and no law relating `cycleClass` to `hodgeBigrading`; `HodgeBigrading` (:77-85) is any internal direct-sum decomposition (`independent`, `spans`), with `rationalHodgeSubspace` the pullback of `component (ppIndex p)` (:103-109). GLM-PROPOSED example: permute the components of a genuine weight-`2p` decomposition (`p ≥ 1`) so that index `p` carries `H^(p+1,p-1)`. The permutation is again a `HodgeBigrading` (both fields are permutation-invariant) and its rational `(p,p)` subspace is `0` (a rational vector in `H^(p+1,p-1)` is fixed by conjugation, hence lies in `H^(p+1,p-1) ∩ H^(p-1,p+1) = 0`), so a nonzero cycle class is not in `U`. The repo's degenerate family (`GSTDegenerateFamilyRefutation.lean:117-122`, `cycleClass := 0`) is not such an example: the zero class is always in `U`.

## 2. Arithmetic of the `PairSignal`

Write `u = atomRead x`, `v = atomRead y`, `q_u = q (u)`, `g = q ∘ A`, `S(u,v) = q_u·g(v) − q(v)·g(u)`.

### 2.1 Expansion and the determinant

* `S(u,v) = det [[q(u), q(v)], [g(u), g(v)]]` — rows `q`, `q ∘ A`; columns `u`, `v`. This is literally the repo's form `q(u)·q(A v) − q(v)·q(A u)`. Transposed, it is the determinant of the matrix with rows `R(u) = (q(u), g(u))` and `R(v) = (q(v), g(v))`.
* `S` is alternating: `S(u,u) = 0`, `S(v,u) = −S(u,v)`. `S(u,v) ≠ 0` iff `R(u)`, `R(v)` are independent in ℚ².
* If `A u = c₁ • u` and `A v = c₂ • v` then `S(u,v) = (c₂ − c₁)·q(u)·q(v)`.
* With `W := q(u) • v − q(v) • u` (the cycle of `hit_of_pair`, :262-263): `q(W) = 0` and `q(A W) = S(u,v)`.

Verified on 1900 random exact instances (`/tmp/w3c/w3c_pairsignal.py`, blocks 1, 2b, 6; 0 failures).

### 2.2 Quiet-type condition and the degenerate case

* If `∃ c, ∀ w ∈ span{u,v}, A w = c • w` then `g = c·q` on the span, so `S(u,v) = c·q(u)q(v) − c·q(v)q(u) = 0`. Only the reading is needed: `q(Au) = c·q(u)` and `q(Av) = c·q(v)` with one `c` suffice (block 2, 400 trials, trials without a small annihilator skipped; 0 failures).
* Degenerate case `q(Au) = q(u) = 0`: then `R(u) = 0` and `S(u,v) = 0·g(v) − q(v)·0 = 0` for every `v`. So `S(u,v) ≠ 0` forces both reading rows nonzero; if `q(u) = 0` then `S(u,v) = −q(v)·g(u)`, nonzero only if `q(v) ≠ 0` and `g(u) ≠ 0`.
* If `q(u) ≠ 0`, then `S(u,v) = 0` iff `g(v) = (g(u)/q(u))·q(v)` (block 2b).

### 2.3 Decision: is `∃ x y, PairSignal` implied by "A moves some atom off its line"?

**No** (and the converse fails too). "Moves off its line" means `u ≠ 0` and `∀ c, A u ≠ c • u`. All examples use exact arithmetic (blocks 4-5 of the script).

| space | atoms | `A` | `q` | reading rows | off its line? | signals |
|---|---|---|---|---|---|---|
| ℚ² | `{e1}` | `(x,y) ↦ (y,x)` | `x` | `R(e1) = (1,0)` | yes | none: the only pair is `(e1,e1)`, `S = 0` |
| ℚ² | `{e1, e2}` | `(x,y) ↦ (0,x)` | `x` | `(1,0)`, `(0,0)` | `e1` yes (`A e1 = e2`), `e2` no | `S(e1,e2) = 1·0 − 0·0 = 0` |
| ℚ², same `A` | `{e1, e2}` | `(x,y) ↦ (0,x)` | `y` | `(0,1)`, `(1,0)` | same | `S(e1,e2) = 0·0 − 1·1 = −1` |
| ℚ³ | `{e1, e2, e3}` | `(x,y,z) ↦ (0,y,x)` | `x` | `(1,0)`, `(0,0)`, `(0,0)` | `e1` yes (`A e1 = e3`) | all `0` |
| ℚ³ | `{e1, e2, e3}` | `(x,y,z) ↦ (0,0,x+y)` | `x` | `(1,0)`, `(0,0)`, `(0,0)` | `e1` and `e2` yes | all `0`; with `q = z`: `S(e1,e3) = −1` |
| ℚ² (converse) | `{e1, e2}` | `(x,y) ↦ (x, 2y)` | `x + y` | `(1,1)`, `(1,2)` | **no** atom | `S(e1,e2) = 1·2 − 1·1 = 1` |
| ℚ³ (converse) | `{e1, e2, e3}` | `(x,y,z) ↦ (x, 2y, 3z)` | `x+y+z` | `(1,1)`, `(1,2)`, `(1,3)` | **no** atom | `S(e1,e2) = 1`, `S(e1,e3) = 2`, `S(e2,e3) = 1` |

The first row is the geometric case of a curve (`p = 1`: every closed point has the class of a point). The third and fifth rows show the reason: the same word signals or not depending on `q`, and `q` is fixed by the stopped run, not chosen.

GLM-PROPOSED (correct criterion, block 3, 600 instances, 0 failures). For any family of atoms `u i`:

`∀ i j, S(u i, u j) = 0` ↔ `∃ a b : ℚ, (a, b) ≠ 0 ∧ ∀ i, a·q(u i) + b·q(A (u i)) = 0`

i.e. the rows `q|_S`, `(q ∘ A)|_S` of the reading matrix restricted to the atomic span `S = pointCycleClassSpan p (H.cycleClass p)` are dependent. If some atom has `q(u i₀) ≠ 0` this is: `∃ c, ∀ i, q(A (u i)) = c·q(u i)`. Hence `PairSignal` says exactly that `q|_S` and `(q∘A)|_S` are independent; it implies that `A` is not scalar on the span of that pair, and it says nothing about single atoms.

GLM-PROPOSED (interplay with `Quiet`). If `Quiet` holds and `S(u,v) ≠ 0`, then `d(W) = 0` for `W = q(u)•v − q(v)•u`: otherwise `Quiet` applies to the native Hodge q-silent pulse `W`, giving `A W = c•W`, so `q(A W) = c·q(W) = 0` against `q(A W) = S(u,v) ≠ 0`. So a quiet pair must have proportional `(q, d)`-readings: `q(u)·d(v) = q(v)·d(u)`.

## 3. The reduction chain

### 3.1 From `PairSignal` to the hit (the `hit_of_pair` / `transfer_hit` direction)

Premises: `A`, `lic : licensed H p A`, `quiet : Quiet H p q d A`, `z`, `hz : cl z ∈ U`, `qz : q (cl z) = 0`, `dz : d (cl z) ≠ 0`, atoms `x y` with `hx hy : atomRead ∈ U`, and `signal : S(u,v) ≠ 0`.

1. `w := q(atomRead x) • codimensionPointCycle V.X p y − q(atomRead y) • codimensionPointCycle V.X p x` (:262-263). It is native because `codimensionCycles V.X p` is a submodule and both point cycles lie in it. **C**.
2. `hw : cl w ∈ U` — `map_sub`, `map_smul`, `U.sub_mem`, `U.smul_mem` from `hx hy` (:264-265). **C** from purity.
3. `qw : q (cl w) = q(u)·q(v) − q(v)·q(u) = 0` (:266-267). **C** by arithmetic.
4. `hit_w : q (A (cl w)) = q(u)·q(A v) − q(v)·q(A u) ≠ 0` from `signal` (:268-269). **C** from `signal`.
5. `transfer_hit` (:186-201): apply `quiet` to `d(cl z) • w − d(cl w) • z`, which is in `U`, q-silent (steps 3, `qz`) and d-silent (`d(cl z)·d(cl w) − d(cl w)·d(cl z) = 0`). It yields `c` with `A(…) = c•(…)`; applying `q`: `d(cl z)·q(A cl w) − d(cl w)·q(A cl z) = 0`. If `q(A cl z) = 0` then `d(cl z)·q(A cl w) = 0`, so `q(A cl w) = 0` since `dz` — contradiction (:193-201). **Uses `quiet`, `qz`, `dz`, `hz`, `hw`, `qw`, `hit_w`.**
6. Conclusion: `q (A (H.cycleClass p z)) ≠ 0`, the `FinalPush`-type hit (:260).

### 3.2 From the hit to `PairSignal` (the `pair_of_hit` direction) and what is missing

Premises: `lic`, `z`, `qz`, `hit : q (A (cl z)) ≠ 0`. No purity, no `quiet`, no `d`.

1. `lic` gives a word `W` with `(realizedWordPair W).cohomologyOperator = A` (:234); `im : H.cycleClass p ((realizedWordPair W).cycleOperator z) = A (H.cycleClass p z)` (:235-236, `cycleClass_cycleOperator`).
2. `read_atom H p q ((realizedWordPair W).cycleOperator z)` gives `x` with `q (atomRead x) ≠ 0` (:237-238).
3. `f := q(atomRead x) • (q.comp A) − q(A (atomRead x)) • q` satisfies `f (cl z) = q(atomRead x)·hit ≠ 0` (:239-243); `read_atom H p f z` gives `y` (:244).
4. `q(u)·q(A v) − q(A u)·q(v) ≠ 0`, rearranged to the signal (:245-249).

Not available at the canonical family: **`quiet : Quiet H p q d A`** of `hit_of_pair` (:254), together with the word `A` and its `lic` (:274 of `hit_iff_pair`). `hx`, `hy` are `canonical_pointClass_is_hodge inp V p`; `z`, `hz`, `qz`, `dz` are supplied by the stopped run; `x`, `y`, `signal` are the reduced obligation. The empty word is licensed (`licensed_zero`, GSTSOriginalWord.lean:24) and quiet (with `c = 0`), and every scalar word is quiet, but a word that is scalar on `span{u,v}` has zero signal (§2.2). So `quiet` and `signal` pull in opposite directions on the same `A`; no repo theorem produces an `A` satisfying both.

### 3.3 The reduced obligation is the same obligation

GLM-PROPOSED. At the canonical family, for each `V`, `p`, `A` with `lic` and `quiet`, and each `(q, d, z)` with `hz qz dz`, `hit_iff_pair` gives `q(A (cl z)) ≠ 0 ↔ PairSignal (data V) p q A`. Hence

`FinalPush (data V) p ↔ ∀ (α q d z), q α.val ≠ 0 → hz → qz → dz → ∃ A, licensed (data V) p A ∧ Quiet (data V) p q d A ∧ PairSignal (data V) p q A`.

The right side depends on `z` only through `hz qz dz` and on `d` only through `Quiet`. Nothing is discharged: the same `∃ A, licensed ∧ Quiet` remains, with the hit replaced by an equivalent.

GLM-PROPOSED (the reduced statement contains the Hodge statement). Let `S := pointCycleClassSpan p (H.cycleClass p)` with `S ≠ 0` at the canonical family. If the right side holds then `U ≤ S`. Proof: suppose `α ∈ U`, `α ∉ S`. `exists_linearFunctional_separating_submodule S α` (GSTClassicalHodgeAtomicAnnihilator.lean:36-42) gives `q` with `q|_S = 0`, `q(α) ≠ 0`. Pick `z` with `cl z ≠ 0`; then `cl z ∈ S ⊆ U` (`range cl = S`, purity) and some `d` has `d(cl z) ≠ 0`. The hypotheses hold, so some licensed `A` has `PairSignal q A`. But for every atom `x`, `atomRead x ∈ S` and `A (atomRead x) = H.cycleClass p ((realizedWordPair W).cycleOperator (codimensionPointCycle V.X p x)) ∈ S`, so `q` kills both rows and the signal is `0` — contradiction. By `bigradedBettiHodgeStatement_iff_atomic_span` (GSTClassicalHodgeAtomicSpan.lean:142-148) this is the weight-`p` Hodge statement. At a weight with `S = 0` the same conclusion is forced by `Start` (:149-151) instead.

## 4. Is the atomic route a birth of a new cycle?

Supplied to `pair_of_hit` (:230-233): the word witness `W : RealizedCorrespondenceWord V H p` with `(realizedWordPair W).cohomologyOperator = A` and the Hodge preservation of `A` (both from `lic`; the second is discarded), the native cycle `z`, its silence `qz`, and the hit `q (A (cl z)) ≠ 0`.

Extracted: the native image cycle `z' := (realizedWordPair W).cycleOperator z` with `q (cl z') ≠ 0` (:235-238) — a new native cycle, but the image of the supplied `z` under the supplied word's operator; the atom `x` with `q (atomRead x) ≠ 0` from the atomic presentation of `cl z'` (`read_atom`, by `Classical.byContradiction`, :211-217); the atom `y` with `q(u)·q(A v) − q(A u)·q(v) ≠ 0` from the atomic presentation of `cl z` itself, with the first reading cancelled (:239-244). No purity of `x`, `y` is extracted.

In the other direction `hit_of_pair` builds the native 2-atom cycle `w` of §3.1 step 1 from `x`, `y`, `q` (its finite presentation is `Finsupp.single y (q u) − Finsupp.single x (q v)`, `realizeFiniteCodimensionPresentation`, GSTNativeCodimensionCyclePresentation.lean:57-61). This construction is free given the pair; what is not free is the proof that `A` moves its class to a nonzero reading. So no cycle is born from free data.

Remaining obligation (exact form):

`∀ (α : ClassicalHodgeFiber X (data X) r) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles X.X r), q α.val ≠ 0 → (data X).cycleClass r z ∈ U → q ((data X).cycleClass r z) = 0 → d ((data X).cycleClass r z) ≠ 0 → ∃ A, licensed (data X) r A ∧ Quiet (data X) r q d A ∧ ∃ x y : CodimensionPoint X.X r, q (atomRead (data X) r x) * q (A (atomRead (data X) r y)) − q (atomRead (data X) r y) * q (A (atomRead (data X) r x)) ≠ 0`

— one and the same licensed, quiet `A`, and two atoms whose reading determinant is nonzero. At the canonical family this is `FinalPush (data X) r` itself.

## 5. GLM-PROPOSED Lean (`glm/lean/GLMPairW3C.lean`, UNCHECKED)

Mathlib-only, namespace `GLMPairW3C`, 245 lines, no `sorry`/`admit`/`native_decide`/axiom. For `M` a ℚ-module, `q : M →ₗ[ℚ] ℚ`, `A : M →ₗ[ℚ] M`: `pairSignal_eq_det` (`pairSignal = (readingMatrix q A u v).det`, via `Matrix.det_fin_two_of`), `pairSignal_eq_zero_of_scalar_on_span` (`∃ c, ∀ w ∈ Submodule.span ℚ ({u, v} : Set M), A w = c • w → pairSignal = 0`), `pairSignal_eq_zero_of_reading_zero`, `reading_ne_zero_of_pairSignal_ne_zero`, `pairSignal_eq_zero_of_collinear`, `pairSignal_zero_iff_reading_rows_dependent` (§2.3), `pair_combination` and `combination_d_silent_of_quiet_of_signal` (§2.1, GLM-PROPOSED interplay), and the ℚ² / ℚ³ rows of the table in `Q2`, `Q3`.

## 6. Where a hit, an atom purity or a separation is assumed

GSTQuantaFluxClosure.lean:

| line | name | what is assumed or asserted |
|---|---|---|
| 69-72 | `Quiet` (def) | per q-silent d-live native Hodge pulse, a scalar `c` with `A (cl z) = c • cl z` |
| 76-79 | `Blocked` (def) | separation `q α.val ≠ 0`; purity `H.cycleClass p z ∈ U`; silences `q (cl z) = 0`, `d (cl z) ≠ 0`; no hit: `∀ A, licensed H p A → Quiet H p q d A → q (A (cl z)) = 0` |
| 84-85 | `word_or_blocked` | purity `ha : H.cycleClass p a ∈ U`; liveness `H.cycleClass p a ≠ 0` |
| 118, 121, 125 | `word_or_blocked` proof | separation `q`, reading `d`, purity `hz`, silences `qz`, `dz` are constructed, not assumed |
| 142-144 | `FinalPush` (def) | separation `q α.val ≠ 0`; purity `H.cycleClass p z ∈ U`; silences; conclusion: hit at 145 |
| 165 | `close_weight` | consumes `push`; `hit (block A hA quiet)` |
| 187-191 | `transfer_hit` | `quiet`; purity `hz`, `hw`; silences `qz`, `qw`; liveness `dz`; hit on `w`: `q (A (H.cycleClass p w)) ≠ 0` |
| 209 | `read_atom` | nonzero reading `f (H.cycleClass p z) ≠ 0` |
| 225-226 | `PairSignal` (def) | the determinant separation |
| 231-232 | `pair_of_hit` | `lic : licensed H p A`; silence `qz`; hit `q (A (H.cycleClass p z)) ≠ 0` |
| 254-259 | `hit_of_pair` | `quiet`; purity `hz`, `hx : atomRead H p x ∈ U`, `hy : atomRead H p y ∈ U`; silences `qz`; liveness `dz`; `signal` |
| 274-278 | `hit_iff_pair` | `lic`; `quiet`; purity `hz`, `pureAtoms : ∀ x, atomRead H p x ∈ U`; silences `qz`; liveness `dz` |

GSTClassicalHodgeAtomicSpan.lean: no hit, no atom purity and no separation is assumed anywhere. The only Hodge-subspace occurrences are `rationalHodgeSubspace (H.hodgeBigrading p) ≤ pointCycleClassSpan p (H.cycleClass p)` at :147 and :166 — the two sides of the equivalences `bigradedBettiHodgeStatement_iff_atomic_span` (:142-148) and `atomic_span_with_limitless_cosmic_crown` (:161-167), i.e. the target in atomic form, never a hypothesis of a construction. The file's content is `LinearMap.range cl = pointCycleClassSpan p cl` under `CompactSpace X` (:88-101, :118-125, :129-136).
