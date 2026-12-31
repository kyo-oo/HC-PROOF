# W3-D — What Astra's S-field physical flux supplies at a stalled native step

Wave 3, pair D. Astra's branch is read only through `git show c4196a3b:<path>`; the integration head through `d3b23085`. Every Lean quote below is verbatim. Scratch re-implementation: `/tmp/w3d/flux.py` (`python3 -I`, exact integers, no repo code executed). GLM-PROPOSED Lean: `glm/lean/GLMPairW3D.lean` (header GLM-PROPOSED, UNCHECKED — no toolchain was run).

## 0. Answer

Astra's flux layer supplies **an arithmetic separation of pulses only**.

* Every conclusion in `GSTSPhysicalFlux.lean` (c4196a3b) is an equality or inequality between `Pulse` values, between natural numbers, or between `Layer`s. The grep `cycle|hodge|cohomolog|class|licensed|quiet|→ₗ|Module\.End` over the file returns **no match**: no theorem mentions a cycle, cycle class, Hodge class or cohomology class (§1).
* At a stall the layer jumps the exponent `k n ↦ k n + j·3^n` (`j ∈ {1,2}`) so that the physical reading changes. The jump is forced by `spare` alone, at every depth, for every competitor (§3). It constructs no functional `q`, no licensed word `A`, no cycle `Z`.
* Nothing at c4196a3b or d3b23085 connects a `Pulse` inequality to `q (A (cl z)) ≠ 0` or `q (cl Z) ≠ 0` (§4). The file is a leaf at c4196a3b (no `.lean` file imports it) and is deleted at d3b23085 (§2).
* Astra states this boundary in her own words (s-physical-flux.md:25, 27; quoted in §3.4).

So the flux layer does **not** supply the hit `q (A (cl z)) ≠ 0` that `FinalPush` requires. The owner's "supplying `q (cl Z) ≠ 0` as an input is the missing problem" stands.

## 1. Exact definitions and theorems at c4196a3b (`GSTSPhysicalFlux.lean`)

Imports (:1-2): `GSTGraphV2UnifiedPowerRectangle`, `GSTQuantaFlux`. Namespace `GSTSConstructionField.QuantaFlux`.

### 1.1 Requested definitions

| name | line | exact definition |
|---|---|---|
| `Layer` | 7-10 | `structure Layer where` / `k : ℕ → ℕ` / `bound : ∀ n, k n < 3^n` / `keep : ∀ n m, n ≤ m → k m % 3^n = k n` |
| `build` | 12-13 | `def build (s : ℕ → Pulse) : Layer := ⟨exponent s, fun n => (tower s n).1, coherent s⟩` |
| `observe` | 15 | `def observe (x : Layer) (n : ℕ) : Pulse := row (x.k (n+1)) n` |
| `derivative` | 70-73 | `def derivative (E N p : ℕ) : ℤ := let c := (unifiedState E N p).core; 3 * potentialWith gstUChargeExact (4^N) (stepWith gstStepCarryExact (4^N) c) - potentialWith gstUChargeExact (4^N) c` |
| `signal` | 134-135 | `def signal (k n : ℕ) : Pulse := read (derivative (4^k) 1 (n+1)) (derivative (4^k) 2 (n+1))` |
| `evolve` | 142-144 | `def evolve (R : ℕ → ℕ → Pulse) : ℕ → ℕ \| 0 => 0 \| n+1 => nextDigit (evolve R n) n (R n (evolve R n))` |
| `response` | 146-147 | `def response (R : ℕ → ℕ → Pulse) : Layer := build (fun n => R n (evolve R n))` |
| `permanent_repair` | 220-224 | theorem, see 1.2 |
| `escape_all` | 239-244 | theorem, see 1.2 |
| `outside_every_list` | 246-251 | theorem, see 1.2 |
| `beyond_every_power` | 258-260 | theorem, see 1.2 |

Supporting definitions in the same file: `Follows` (:158-159) `∀ n m, n < m → signal (x.k m) n = R n (x.k n)`; `spare` (:206-210) `if old ≠ a ∧ old ≠ b then old else if a ≠ .idle ∧ b ≠ .idle then .idle else if a ≠ .plus ∧ b ≠ .plus then .plus else .minus`; `repair A B n k := spare (signal k n) (A n k) (B n k)` (:217-218); `escape competitor := response (repair (fun n k => signal k n) (fun n _ => observe (competitor n) n))` (:236-237); `beyond := response (repair (fun n k => signal k n) (fun n _ => signal n n))` (:255-256).

Dependencies (identical at both commits): `Pulse := minus \| idle \| plus` (GSTSConstructionField.lean:9-11); `read (x y : ℤ) : Pulse` (:21-25); `row K i := field (4^K) (3^(i+1))` (:52); `nextDigit k n p := if row k n = p then k else if row (k+3^n) n = p then k+3^n else k+3^n+3^n` (GSTQuantaFlux.lean:9-11).

### 1.2 Every theorem, with conclusion category

Category: (i) inequality between two `Pulse` values; (ii) inequality (or equality) between integers/naturals; (iii) mentions a cycle, cycle class, Hodge class or cohomology class.

| line | theorem | exact statement | category |
|---|---|---|---|
| 17 | `observe_build` | `observe (build s) = s` | equality of `ℕ → Pulse`; not (iii) |
| 21 | `distinct_three` (private) | `(h : ∀ p : Pulse, a = p ∨ b = p ∨ c = p) : a ≠ b ∧ a ≠ c ∧ b ≠ c` | (i) |
| 29 | `three_lifts` (private) | `(bound : k < 3^(n+1)) : k = k % 3^n ∨ k = k % 3^n + 3^n ∨ k = k % 3^n + 3^n + 3^n` | (ii) |
| 39 | `build_observe` | `build (observe x) = x` | equality of `Layer`; not (iii) |
| 75 | `split_mass` (private) | `(hd : 0 < D) : a * E / D = a * (E % D) / D + a * (E / D)` | (ii) |
| 83 | `carry_eq` (private) | `(hd : 0 < D) : 4 * (a * E % D) / D = (4 * a * (E % D) / D) % 4` | (ii) |
| 93 | `physical` | `field E (3^p) = read (derivative E 1 p) (derivative E 2 p)` | equality of `Pulse` over integers; not (iii) |
| 137 | `signal_eq` | `signal k n = row k n` | equality of `Pulse` |
| 149 | `response_k` | `(response R).k n = evolve R n` | (ii) |
| 161 | `follows_response` | `Follows R (response R)` | equality of `Pulse` |
| 166 | `unique_response` | `(h : Follows R x) : x = response R` | equality of `Layer`; not (iii) |
| 183 | `last_resort` | `(response R).k (n+1) = (response R).k n ↔ signal ((response R).k n) n = R n ((response R).k n)` | ℕ-equality ↔ `Pulse`-equality |
| 212 | `spare_spec` (private) | `spare old a b ≠ a ∧ spare old a b ≠ b ∧ (old = spare old a b ↔ old ≠ a ∧ old ≠ b)` | (i) |
| 220 | `permanent_repair` | `let x := response (repair A B); ∀ n, (x.k (n+1) = x.k n ↔ signal (x.k n) n ≠ A n (x.k n) ∧ signal (x.k n) n ≠ B n (x.k n)) ∧ ∀ m > n, signal (x.k m) n ≠ A n (x.k n) ∧ signal (x.k m) n ≠ B n (x.k n)` | (i) |
| 239 | `escape_all` | `(escape competitor).k (n+1) ≠ (escape competitor).k n ∧ ∀ m > n, signal ((escape competitor).k m) n ≠ observe (competitor n) n` | (ii) `∧` (i) |
| 246 | `outside_every_list` | `∀ n, escape competitor ≠ competitor n` | inequality of two `Layer`s (only data: `k : ℕ → ℕ`); not (iii) |
| 258 | `beyond_every_power` | `(hm : k < m) : signal (beyond.k m) k ≠ signal k k` | (i) |

**No theorem is in category (iii).** `#print axioms` lines: :62, :196-199, :262-265.

## 2. Diff c4196a3b → d3b23085

```
$ git diff --stat c4196a3b d3b23085 -- GSTSPhysicalFlux.lean GSTSConstructionField.lean \
    GSTQuantaFlux.lean GSTQuantaFluxClosure.lean GSTQuantaFluxEscape.lean \
    GSTQuantaFluxOrbit.lean research/proof-assembly/s-physical-flux.md
 GSTSPhysicalFlux.lean                      | 266 -----------------------------
 research/proof-assembly/s-physical-flux.md |  31 ----
 2 files changed, 297 deletions(-)
```

`GSTSConstructionField.lean`, `GSTQuantaFlux.lean`, `GSTQuantaFluxClosure.lean`, `GSTQuantaFluxEscape.lean`, `GSTQuantaFluxOrbit.lean` have a 0-line diff: byte-identical at both commits.

Names defined at c4196a3b and absent at d3b23085 (all 29 declarations of `GSTSPhysicalFlux.lean`; `git grep -c` at d3b23085 over `*.lean` = 0 defining occurrences for each): `Layer`, `build`, `observe`, `observe_build`, `distinct_three`, `three_lifts`, `build_observe`, `derivative`, `split_mass`, `carry_eq`, `physical`, `signal`, `signal_eq`, `evolve`, `response`, `response_k`, `Follows`, `follows_response`, `unique_response`, `last_resort`, `spare`, `spare_spec`, `repair`, `permanent_repair`, `escape`, `escape_all`, `outside_every_list`, `beyond`, `beyond_every_power`. The string `GSTSPhysicalFlux` occurs 0 times at d3b23085 (also absent from `lakefile.toml`). The W3-A builder's report is confirmed.

Namesakes at d3b23085, unrelated namespaces (not Astra's `Layer`-based layer): `observe` at GSTPermanentGeometryReserve.lean:234 and GSTWorldCosmology.lean:53; `response` at GSTPersistentDFoldCore.lean:184; `repair` at GSTNativePhysicalProjector.lean:24 and GSTSPhysicalRepair.lean:63.

At c4196a3b the file is imported by no `.lean` file (`git grep GSTSPhysicalFlux c4196a3b -- '*.lean'` returns only the file itself); it is listed in `lakefile.toml:2399`.

## 3. Arithmetic content

### 3.1 Re-implementation (`/tmp/w3d/flux.py`, exact integers)

Re-implemented verbatim with file:line citations: `charge`, `jump`, `u`, `v`, `read`, `emit`, `cell`, `field`, `row` (GSTSConstructionField.lean:13-52); `digit3`, `carry4`, `vertex` (GSTCanonicalSevenAxisBridge.lean:22-25, 41-47); `carryWord`, `unifiedState.core` (GSTGraphV2UnifiedPowerRectangle.lean:26-29, 111-120); `stepWith`, `potentialWith`, `gstUChargeExact` (GSTGraphV2CoupledUFlux.lean:26-56, 184); `derivative`, `signal`, `evolve`, `spare`, `repair`, `observe`, the `escape` and `beyond` responders (GSTSPhysicalFlux.lean); `nextDigit`, `exponent` (GSTQuantaFlux.lean:9-15).

Cross-checks: `physical` (`field E (3^p) = read (derivative E 1 p) (derivative E 2 p)`) holds on all 447 pairs `E ∈ [1,149]`, `p ∈ {1,2,3}`: 0 mismatches. `signal_eq` holds on all 39 pairs `k < 3^(n+1)`, `n ∈ {0,1,2}`: 0 mismatches. `spare old old b ≠ old` holds on all 9 pairs `(old, b)`: 0 violations.

### 3.2 Smallest non-trivial instance: two layers (n = 0, 1), one responder

Competitor list: the zero layer `c n := ⟨k := 0, …⟩` for every `n`. The single responder is `R n k = spare (signal k n) (signal k n) (observe (c n) n)`.

```
n=0: evolve R 0 = 0;  signal 0 0 = plus;  observe (c 0) 0 = row 0 0 = plus
     request R 0 0 = spare plus plus plus = idle   (≠ plus: unmet)
     evolve R 1 = nextDigit 0 0 idle = 1    (readings of the lifts 0,1,2: plus, idle, minus)
n=1: evolve R 1 = 1;  signal 1 1 = minus;  observe (c 1) 1 = row 0 1 = plus
     request R 1 1 = spare minus minus plus = idle   (≠ minus: unmet)
     evolve R 2 = nextDigit 1 1 idle = 4    (readings of the lifts 1,4,7: minus, idle, plus)
(response R).k = [0, 1, 4, 13, …],  k n < 3^n at each step.
```

Output of `escape_all c 0` (GSTSPhysicalFlux.lean:239-241) at this instance:

* first conjunct: `(escape c).k 1 ≠ (escape c).k 0`, i.e. `1 ≠ 0`. Typed `ℕ ≠ ℕ` (category ii).
* second conjunct, for every `m ∈ {1,2,3,4}`: `signal ((escape c).k m) 0 ≠ observe (c 0) 0`, i.e. `idle ≠ plus`. Typed `Pulse ≠ Pulse` (category i).

`escape_all c 1` likewise outputs `4 ≠ 1` and `idle ≠ plus`. `permanent_repair A B 0` outputs `k 1 = k 0 ↔ (signal (k 0) 0 ≠ A 0 (k 0) ∧ signal (k 0) 0 ≠ B 0 (k 0))` as `False ↔ (False ∧ False)`: its first conjunct is false by construction because `A n k := signal k n`. `beyond_every_power` at `(k,m) ∈ {(0,1),(0,2),(1,2),(2,3)}` outputs `idle ≠ plus`, `idle ≠ plus`, `idle ≠ minus`, `idle ≠ minus`.

The integer derivatives behind the two pulses at `n = 0`: energy `4^1` gives `(Δ₁, Δ₂) = (-24, -96)` → `read = idle`; energy `4^0` gives `(6, 0)` → `read = plus`. Across the 36 readings `(k, n)` with `k < 3^(n+1)`, `n ≤ 1`, only 12 distinct integer pairs occur, 4 per pulse: `read` is a 3-valued coarse-graining of `ℤ × ℤ`.

**The stall is arithmetic, not geometric.** `spare old old b ≠ old` for all 9 cases, so `escape`'s request is unmet at every depth and for every competitor. The reading changes because the exponent jumps; no test `q (A (cl z)) ≠ 0` is evaluated anywhere. Contrast: the keep-responder `R' n k := signal k n` gives `evolve R' = [0, 0, 0, 0]`, no stall at all.

### 3.3 Why a difference of Pulses is not a geometric separation

In the repository a `Pulse` reaches a cycle-valued term only through `Wave.sign` (GSTSWave.lean:36-40): `.plus => y`, `.idle => 0`, `.minus => -y`. With `y = 3` and the linear `q = 2·`: `q (sign .minus y) = -6 ≠ 0`, `q (sign .idle y) = 0`, `q (sign .plus y) = 6 ≠ 0`. So `q (sign p y) ≠ 0` depends on `p` only through `p ≠ .idle`; the true inequality `plus ≠ minus` is invisible to every linear reading. An attained instance: `(16, 6) = (derivative (4^2) 1 2, derivative (4^2) 2 2)`, behind `signal 2 1 = plus`, reads `plus`; its negative `(-16, -6)` reads `minus`; yet no linear functional vanishes on one of a vector and its negative without vanishing on the other.

### 3.4 Astra's own words (s-physical-flux.md at c4196a3b)

:25 — "The separation above compares physical graph readings. A difference between two readings does not imply a difference between the cohomology classes of two cycles on X. For example, multiplying an already chosen native zero cycle by either sign gives the same class. A read that vanishes on the entire native image would see the unchanged residual q(α − cl Z) = q(α) for every update Z. This identity does not assert such a read exists."

:21 — "These statements concern a compatible tower. They do not assert that one natural exponent realizes the whole tower."

:27 — "This file has no theorem transporting physical separation to that assertion."

## 4. Bridge question

**No lemma at c4196a3b or d3b23085 connects a `Pulse` inequality to `q (A (cl z)) ≠ 0` or `q (cl Z) ≠ 0`.**

Search performed at both commits (results identical):

1. Every `theorem`/`def`/`structure` statement in all `*.lean` files whose statement mentions a `Pulse`-side name (`Pulse`, `row`, `signal`, `emit`, `field`, `nextDigit`, `exponent`, `evolve`) **and** a geometry-side name (`cycleClass`, `hodgeOperator`, `hodgeOrbit`, `ClassicalHodgeFiber`, `licensed`, `Quiet`, `FinalPush`, `q (A`): 25 hits. One is a genuine Lean statement, `residual_order_window` (GSTQuantaFluxResidualOrder.lean:171; point 2). One matches only through the local hypothesis name `signal : q (atomRead H p x) * q (A (atomRead H p y)) ≠ …` in `hit_of_pair` (GSTQuantaFluxClosure.lean:253-260), a `ℚ`-inequality and not Astra's `Pulse`-valued `signal`. The other 23 are matches inside doc comments and record prose.
2. Every theorem in `GSTQuantaFlux*.lean` whose statement contains `≠ 0` on a cycle-class or word term: 16 theorems. Three mention a `Pulse`-side name; in all three the nonzero reading is a **hypothesis** and `row (S m) (a+j)` only replays a program through `total_program` (GSTQuantaFlux.lean:92-96, which uses `Pulse` **equalities**):
   * `source_program_window` (GSTQuantaFluxSourceWindow.lean:9-14): `(hread : read (value z D w) ≠ 0)`.
   * `source_hit_window` (GSTQuantaFluxSourceWindow.lean:21-25): `(hread : read (z i) ≠ 0)`.
   * `packet_read_has_wave_window` (GSTQuantaFluxPacketWindow.lean:14-23): `(hit : r (realizeFiniteCodimensionPresentation X p w) ≠ 0)`.
   * `residual_order_window` (GSTQuantaFluxResidualOrder.lean:171-181): `(live : ell (… ≠ 0))`.
   The module header at GSTQuantaFluxSourceWindow.lean:3-4 says: "It does not create that read."
3. Theorems whose conclusion is `q (A (H.cycleClass p z)) ≠ 0` (or an iff with it): `transfer_hit` (:186-192), `hit_of_pair` (:253-269) and `hit_iff_pair` (:273-282), identical at both commits. All take a nonzero `ℚ`-inequality as hypothesis (`hit : q (A (H.cycleClass p w)) ≠ 0`, resp. the `PairSignal` determinant `q (atomRead H p x) * q (A (atomRead H p y)) ≠ …`). None mentions a `Pulse`.
4. `GSTSPhysicalFlux.lean` is imported by nothing at c4196a3b; `escape_all`, `outside_every_list`, `beyond_every_power` are never applied.

The obligation `FinalPush` (GSTQuantaFluxClosure.lean:141-145, d3b23085) is:
```
∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0
```
under `q α.val ≠ 0`, `H.cycleClass p z ∈ U`, `q (H.cycleClass p z) = 0`, `d (H.cycleClass p z) ≠ 0`. It is consumed by `close_weight` (:153-155) and `close_family` (:168-171, conclusion `GSTHypothesis data`). `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` (GSTHodgeProofSpine.lean:15-16); `NativeGSTSingleFoldOrbitLaw V H := ∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (GSTHodgeSingleHypothesisOrbitCore.lean:29-34). For `data := canonicalGenuineFamilyOf inp` (GSTCanonicalGenuineFamily.lean:296-299) the missing input is exactly `∀ V p, FinalPush (data V) p` (with `fin` and `start`). A `Pulse` inequality `signal k' n ≠ signal k n` between two energies `4^k`, `4^{k'}` becomes a hit only if one constructs a licensed word `A` and a cycle `Z` with `q (A (cl Z)) ≠ 0`; no such construction exists at either commit.

## 5. GLM-PROPOSED Mathlib-only statement (`glm/lean/GLMPairW3D.lean`)

Header GLM-PROPOSED, UNCHECKED. `import Mathlib` only. The definitions `Pulse`, `sign`, `spare`, `read` restate Astra's definitions (GSTSConstructionField.lean:9-11, 21-25; GSTSWave.lean:36-40; GSTSPhysicalFlux.lean:206-210). Statements:

```lean
theorem sign_reading_ne_zero_iff {M : Type*} [AddCommGroup M] [Module ℚ M]
    (q : M →ₗ[ℚ] ℚ) (v : M) (p : Pulse) :
    q (sign p v) ≠ 0 ↔ p ≠ .idle ∧ q v ≠ 0

theorem plus_minus_indistinguishable {M : Type*} [AddCommGroup M] [Module ℚ M]
    (q : M →ₗ[ℚ] ℚ) (v : M) : q (sign .plus v) ≠ 0 ↔ q (sign .minus v) ≠ 0

theorem spare_self_ne_old (old b : Pulse) : spare old old b ≠ old

theorem read_pair_and_negative : read 16 6 = .plus ∧ read (-16) (-6) = .minus

theorem no_reading_separates_neg {M : Type*} [AddCommGroup M] [Module ℚ M]
    (q : M →ₗ[ℚ] ℚ) (v : M) : ¬ (q v = 0 ∧ q (-v) ≠ 0)
```

The right abstract fact is the first two: for readings of the form `q (…) ≠ 0`, the three-element enumeration acts as the two-element partition `{idle} | {plus, minus}`, and the two vectors `+v`, `-v` that `plus` and `minus` produce cannot be separated by any linear functional. This is the exact sense in which a `Pulse` inequality is not a geometric separation, and it is meaningful (it is the arithmetic content of Astra's :25 remark). It does not by itself refute a bridge: a bridge would have to produce `A` and `Z` from pulses by some route other than `sign`; the search in §4 shows none exists. Proofs use `LinearMap.map_neg` (Mathlib/Algebra/Module/LinearMap/Defs.lean:590), `LinearMap.map_zero` (:325), `neg_eq_zero` (used as a simp lemma at Mathlib/Algebra/CharP/Basic.lean:172), `neg_zero`, `decide`. The file must be elaborated before use.
