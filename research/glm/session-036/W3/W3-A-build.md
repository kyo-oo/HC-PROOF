# W3-A-BUILD — `GSTQuantaFluxClosure.lean`: the logic of the Quanta-Flux closure

Source (read-only): `repos/HC-PROOF` on `glm53/universal-gst-word` (base `ed3f1f9f`). Read at head `d3b23085`: the branch advanced from `4c2e4714` during the wave (three commits by the main thread); `git diff 4c2e4714 d3b23085` changes no file cited here above GLMSingleWord.lean:323, and the closure, orbit, escape, word, pulse-word and spine files are identical at both heads. All line numbers below are valid at both heads.
Labels: **[OWNER]** = statement in the repo (quoted, file:line). **[GLM]** = my proposal or hand computation, not an owner statement.
Target unchanged: `GSTHodgeProofSpine.GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` (GSTHodgeProofSpine.lean:15-16), `data = canonicalGenuineFamilyOf inp`.
Lean status [GLM]: `glm/lean/GLMPairW3A.lean` is GLM-PROPOSED and **unchecked** (no toolchain run, by rule). Every Mathlib name in it was read in the pinned source (`LinearMap.smulRight_apply` End.lean:325; `Module.End.one_apply`, `mul_apply` End.lean:55,58; `LinearMap.proj_apply` LinearAlgebra/Pi.lean:100; `Submodule.eq_top_iff'` Submodule/Lattice.lean:163; `LinearMap.exists_extend` Basis/VectorSpace.lean:289). Residual risk: `simp`/`fin_cases` on `![…]`, which only the kernel settles. The `#print axioms` lines (Closure:284-293) record no output in the repo.

## 0. Answer

`close_family` consumes exactly three hypotheses: `fin`, `start`, `push` (§1). The push is **neither implied by nor equivalent to** the Hodge statement at the weight, and it is not implied by a cyclic word either. Granted `Start` and finite dimension it is **strictly stronger**: it forces a cyclic word, and a cyclic word gives the Hodge statement. Its content is a letter supply chosen per configuration (`∃ A` sits after `∀ α q d z`). Exactly [GLM]: `FinalPush H p ↔ ¬ Blocked H p`, and it follows from "for every Hodge class α and every reading e of the fibre there is one realized word acting on the fibre as `v ↦ e v • α`" with no other hypothesis.

## 1. Exact signatures (GSTQuantaFluxClosure.lean unless named)

```lean
69│def Quiet (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop :=
70│  ∀ z : codimensionCycles V.X p, H.cycleClass p z ∈ U →
71│    q (H.cycleClass p z) = 0 → d (H.cycleClass p z) = 0 →
72│    ∃ c : ℚ, A (H.cycleClass p z) = c • H.cycleClass p z
75│def Blocked : Prop :=
76│  ∃ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
77│    q α.val ≠ 0 ∧ H.cycleClass p z ∈ U ∧ q (H.cycleClass p z) = 0 ∧
78│    d (H.cycleClass p z) ≠ 0 ∧
79│    ∀ A, licensed H p A → Quiet H p q d A → q (A (H.cycleClass p z)) = 0
83│theorem word_or_blocked [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
84│    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (live : H.cycleClass p a ≠ 0) :
86│    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨ Blocked H p
141│def FinalPush : Prop :=
142│  ∀ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
143│    q α.val ≠ 0 → H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 →
144│    d (H.cycleClass p z) ≠ 0 →
145│    ∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0
149│def Start : Prop :=
150│  (∀ α : ClassicalHodgeFiber V H p, α = 0) ∨
151│  ∃ a : codimensionCycles V.X p, H.cycleClass p a ∈ U ∧ H.cycleClass p a ≠ 0
153│theorem close_weight [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
154│    (start : Start H p) (push : FinalPush H p) :
155│  ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
168│theorem close_family (data : HodgeDataFamily)
169│    (fin : ∀ V p, FiniteDimensional ℚ (ClassicalHodgeFiber V (data V) p))
170│    (start : ∀ V p, Start (data V) p)
171│    (push : ∀ V p, FinalPush (data V) p) : GSTHypothesis data
```
`E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace (H.hodgeBigrading p)` (:63-64); section variables `{V} (H) (p)` (:61).

```lean
GSTQuantaFluxOrbit.lean
190│theorem totality (data : HodgeDataFamily) : GSTHypothesis data ↔
192│    ∀ (X : SmoothProjectiveComplexScheme) (r : ℕ),
193│      ∃ W : RealizedCorrespondenceKrylovCertificate X (data X) r,
194│        ∀ x : ClassicalHodgeFiber X (data X) r, ∀ b : ℕ, ∃ n ≥ b, MatchAt W x n
159│def MatchAt (x : ClassicalHodgeFiber V H p) (n : ℕ) := ∀ m ≥ stop n, H.cycleClass p (sample C n m) = x.val
GSTSOriginalWord.lean
19│def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
20│  (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
21│  ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p), A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)
24│theorem licensed_zero : licensed H p 0
25│theorem licensed_join : ∀ A B, licensed H p A → licensed H p B → ∀ q : ℚ, licensed H p (A + q • B)
65│theorem grow_original (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (budget : ℕ) :
68│  ∃ (n : ℕ) (x : ℕ → E) (C : RealizedCorrespondenceKrylovCertificate V H p),
70│    n ≤ budget ∧ x 0 = H.cycleClass p a ∧ C.seedCycle = a ∧
71│    respects x n (realizedWordPair C.word).cohomologyOperator ∧
72│    (∀ i < n, x (i+1) ∉ past x i) ∧
73│    (∀ i ≤ n, x i ∈ Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1))) ∧
74│    (∀ i ≤ n, ∃ Z, H.cycleClass p Z = x i) ∧
75│    (n = budget ∨ ∀ B, licensed H p B → respects x n B → B (x n) ∈ past x n)
```

**∃ audit** ("may depend on the targets α" = the witness is chosen after a `∀` over fibre classes):

| file:line | ∃ | what the witness may depend on | per-target? |
|---|---|---|---|
| Closure:72 | `∃ c` (Quiet) | `z`, `A`, `q`, `d` | no α in scope |
| Closure:76 | `∃ α q d z` (Blocked) | nothing external: α is *produced* (the class outside the stopped orbit, :108-117), q isolates it (:118), d reads the last pulse (:121), z is its native cycle (:122) | no `∀ α` premise |
| Closure:86 | `∃ C` (word_or_blocked) | the seed `a` only; `IsKrylovCyclic` is `span (range C.hodgeOrbit) = ⊤` (KrylovFinale.lean:123-125), one word for all α | no |
| Closure:145 | `∃ A` (FinalPush) | **α**, `q`, `d`, `z` | **yes** |
| Closure:151 | `∃ a` (Start) | nothing (one seed per weight) | no |
| Closure:155 | `∃ C` (close_weight) | the seed from `Start`; in the proof the word is the stopped run's (`:163-164`), the push's `A` is used only at `:166` to derive `False` | no |
| Closure:194 | `∃ W` (totality, consumed at :172) | `(X, r)` only; it precedes `∀ x` | no |
| Closure:194 | `∃ n ≥ b` | `x`, `b`, `W` (a tape block index, not a word) | index only |
| OriginalWord:20 | `∃ W` (licensed) | `A` | no |
| OriginalWord:68 | `∃ n x C` (grow_original) | `a`, `budget` | no |
| OriginalWord:74 | `∃ Z` | `i` (native representative `C.nativeOrbit i` of orbit term `x i`) | orbit term |
| Closure:210, :224 | `∃ x`, `∃ x y` (read_atom, PairSignal) | `f` or `q`, `A` | readings |
| Endpoints:22 | `∃ Z ∈ P p` (DetectAt) | **`alpha`**, `ell` | **yes** |

`GSTHypothesis data` unfolds to `∀ V, ∀ p, ∃ C, C.IsKrylovCyclic` (OrbitCore:29-34): one certificate per `(V, p)`, none depending on α.

**What `close_family` consumes, and whether the repo supplies it.** Three hypotheses. None is constructed:
- `push`. `FinalPush` is referenced nowhere outside Closure (git grep). No theorem of the repo has `FinalPush` as a conclusion. §3 shows it is not a consequence of the target.
- `start`. `Start` is referenced nowhere outside Closure. For the canonical family it is the statement "the weight-p fibre is zero, or some actual cycle has a nonzero Hodge class at p".
- `fin`. Never an instance or theorem: `FiniteDimensional ℚ (RationalSingularCohomology …)` is always a premise (e.g. GSTBettiFinitenessGate.lean:120-121), and GSTUniversalGenuineClosure.lean:231 records "Nothing in the corpus provides a `Module.Finite ℚ` instance for `RationalSingularCohomology`"; `canonical_fiber_finiteness` (:237-241) is a named hypothesis.
- Users. `close_family` has no user; its only importer is GSTQuantaFluxNativeResearch.lean:4, which does not reference it.

Proof path [OWNER, :172-179]: `(totality data).mpr` turns the target into the `∃ W, ∀ x, ∀ b, ∃ n` form; `close_weight` gives `W` at each `(X, r)`; `all_addresses W x _ b` (Orbit:144-149) finds the block `n`. The target `x` enters only through `n`: `mix_span` (Orbit:120-140) writes `x` as `mix W.hodgeOrbit l` for a **finite** `l : List (ℕ × ℚ)` and `late` (Orbit:22-24) places `l` at some tape index. The word is fixed before `x`.

## 2. The abstract Quanta-Flux world

Abstract vocabulary [GLM; GLMPairW3A.lean §2; `E` ℚ-space, `U ≤ E`, `C` cycle type, `cl : C →ₗ[ℚ] E`, `Lic ⊆ End ℚ E`]:
```lean
Quiet q d A := ∀ z : C, cl z ∈ U → q (cl z) = 0 → d (cl z) = 0 → ∃ c : ℚ, A (cl z) = c • cl z
Blocked     := ∃ α : U, ∃ q d : E →ₗ[ℚ] ℚ, ∃ z : C, q α.val ≠ 0 ∧ cl z ∈ U ∧ q (cl z) = 0 ∧ d (cl z) ≠ 0 ∧
               ∀ A ∈ Lic, Quiet q d A → q (A (cl z)) = 0
FinalPush   := ∀ α : U, ∀ q d, ∀ z : C, q α.val ≠ 0 → cl z ∈ U → q (cl z) = 0 → d (cl z) ≠ 0 →
               ∃ A ∈ Lic, Quiet q d A ∧ q (A (cl z)) ≠ 0
Start       := (∀ α : U, α = 0) ∨ ∃ a : C, cl a ∈ U ∧ cl a ≠ 0
```
**The theorem `close_weight` proves** [OWNER :153-166, in this vocabulary; the conclusion is `C.IsKrylovCyclic` with `C.hodgeOrbit n = (C.hodgeOperator)^n C.seed`, KrylovFinale.lean:78-96]:
```lean
FiniteDimensional ℚ U → Start → FinalPush →
  ∃ A ∈ Lic, ∃ a : C, cl a ∈ U ∧ Submodule.span ℚ (Set.range (fun n : ℕ => A ^ n (cl a))) = ⊤
```
(the `∀ α : U, α = 0` branch uses the empty word, :157-162). Proof: `word_or_blocked H p a ha live` (:163) returns the cyclic certificate or `Blocked`; in the `Blocked` case `push α q d z see hz miss read` (:165) returns `A, hA, quiet, hit`, and `hit (block A hA quiet)` is `False` (:166). So the push is consumed only as a refutation of `Blocked`; the certificate is never the push's word.

**Hypotheses needed to instantiate `word_or_blocked` / `grow_original` abstractly** [GLM reading of Closure:88-137, OriginalWord:37-90, PulseWord.lean:70-186]:
- (L1) zero: `0 ∈ Lic` — `licensed_zero`, used as `empty` in `one_word` (PulseWord:71) and `grow` (PulseWord:132).
- (L2) join: `A, B ∈ Lic → ∀ q : ℚ, A + q • B ∈ Lic` — `licensed_join`, used as `join` (PulseWord:72, :133).
- (L3) honest letter supply: every `A ∈ Lic` is the cohomology operator of a word whose cycle operator `cyc` satisfies `cl ∘ cyc = A ∘ cl` (`cycleClass_cycleOperator`, CycleOperatorNaturality.lean:69-73), and `A` maps `U` into `U` (the two conjuncts of `licensed`). Used for the certificate (OriginalWord:49-50), for `P ≤ U` (Closure:96-99) and for native representatives of each orbit term (OriginalWord:85-90).
- (L4) `FiniteDimensional ℚ U` (instance, Closure:83): `past_bound` (Closure:17-36) and the stop before the budget `finrank U + 1` (Closure:119-120).
- (L5) a seed `a` with `cl a ∈ U`, `cl a ≠ 0`.
- (L6) separation over ℚ: `exists_linearFunctional_separating_submodule` (AtomicAnnihilator.lean:36-41) for `q` (Closure:118) and `last_read` (Closure:38-59) for `d`.
`grow` and `one_word` are pure ℚ-linear algebra. Nothing else is used.

**The witness world** [OWNER kernel-checked, GLMSingleWord.lean:156-307; instantiation GLM]. Take `E = C = Fin 3 → ℚ`, `cl = id`, `U = ⊤`, `Lic = {word c a b}` with `X w = (0, w₀, 0)`, `Y w = (0, 0, w₀)`, `word c a b = c•1 + a•X + b•Y` (:159-169, :225-226). (L1) `word 0 0 0 = 0`; (L2) `word c a b + q • word c' a' b' = word (c+qc') (a+qa') (b+qb')`; (L3) `cl = id` makes every operator honest and `U = ⊤` is preserved; (L4) `Fin 3 → ℚ`; (L5) `a = e₀`. Arithmetic for `α = e₀ = (1,0,0)`, `q = proj₀`, `d = proj₁`, `z = x = (0,1,0)`:
1. `q α = 1 ≠ 0`.
2. `cl z = x ∈ ⊤`.
3. `q (cl z) = x₀ = 0`.
4. `d (cl z) = x₁ = 1 ≠ 0`.
5. For every licensed `A = word c a b`: `X x = (0, x₀, 0) = 0`, `Y x = (0, 0, x₀) = 0`, so `A x = c•x = (0, c, 0)` and `q (A x) = 0` (`witness_push_fails`, :277-288; `witness_no_push`, :296-307).

Hence `Blocked` holds at that tuple, without even using `Quiet` [GLM `witness_blocked`]. `Start` holds (`a = e₀`). The Hodge statement holds (`range id = ⊤`, :272-273). No word is cyclic (:246-260). The fibre is finite-dimensional. In `close_weight` the hypotheses are `start ✓`, `push ✗` (the push fails at this very tuple), so nothing follows: consistent. The negative fact in this vocabulary is: *Hodge at the weight ∧ Start does not give FinalPush*.

## 3. Does the target imply `FinalPush`?

**No.** `GSTHypothesis data` at `(V, p)` is `∃ C, C.IsKrylovCyclic` (OrbitCore:29-34). Two abstract countermodels, both satisfying (L1)–(L4):
- (a) The witness world has Hodge and not the push (§2), but no cyclic word, so it shows only "Hodge ⇏ push".
- (b) **A cyclic word and no push** [GLM, GLMPairW3A.lean §1, `cyclic_but_no_push`]. `E = C = Fin 3 → ℚ`, `cl = id`, `U = ⊤`, the single letter `N w = (0, w₀, w₁)`, `Lic = {c•1 + a•N + b•N²}`. Orbit of `e₀` under `N`: `e₀, e₁, e₂, 0, …`, so `N` is cyclic (`N_cyclic`). At `(α, q, d, z) = (e₀, proj₀, proj₁, e₁)`:
  - hit fails: `N e₁ = e₂`, `N² e₁ = N e₂ = 0`, so `(c•1 + a•N + b•N²) e₁ = c e₁ + a e₂`, and `proj₀` of it is `0` for all `c a b` (`word_no_hit`);
  - Quiet holds: `proj₀ w = proj₁ w = 0` gives `w = (0, 0, w₂)`, `N w = 0`, so the word sends `w` to `c • w` (`word_quiet`).
  The four premises hold (`1 ≠ 0`, `∈ ⊤`, `0 = 0`, `1 ≠ 0`). So `FinalPush` fails although a cyclic word exists. (Arithmetic re-checked with a standalone script, `/tmp/w3a/check.py`.)
- (c) The push alone does not give the Hodge statement [GLM]: with `E = ℚ`, `U = ⊤`, `C` empty of nonzero classes, `cl = 0`, `FinalPush` is vacuous (`d (cl z) ≠ 0` is unsatisfiable) while `1 ∈ U` is not a cycle class. `Start` excludes this world.

**Smallest extra condition on the licensed words** [GLM-PROPOSED, GLMPairW3A.lean §4]. `FinalPush` needs, for each `(α, q, d, z)`, one licensed quiet word with `q (A (cl z)) ≠ 0`. The operator `v ↦ d(v) • α` does it canonically: it kills every pulse silent to `d` (so it is Quiet, with `c = 0`) and `q (A (cl z)) = d (cl z) · q (α) ≠ 0`. So the condition is that this operator be represented by a word, and only its values on the fibre matter:
```lean
def RankOneOnFibreSupply : Prop :=
  ∀ (α : ClassicalHodgeFiber V H p) (e : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ),
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ y : ClassicalHodgeFiber V H p, (realizedWordPair W).cohomologyOperator y.val = e y • α.val
theorem finalPush_of_rankOneOnFibreSupply (supply : RankOneOnFibreSupply H p) : FinalPush H p
theorem gstHypothesis_of_rankOneOnFibreSupply (data : HodgeDataFamily) (fin) (start)
    (supply : ∀ V p, RankOneOnFibreSupply (data V) p) : GSTHypothesis data
```
The proof of the second uses no cyclicity, finite dimension or seed: the push is a statement about the licensed words alone. The stronger sibling `RankOneWordSupply` (the whole-`E` operator `LinearMap.smulRight d α.val` equals a word's operator) implies it via `LinearMap.exists_extend`. This is the weakest letter-supply form I can state; it is sufficient, not necessary (other words may hit). It is not constructed anywhere in the repo. The owner's nearest named hypothesis, `CanonicalRealizedLetterSupply` (GSTUniversalGenuineClosure.lean:463-472), asks that the Hodge operators of realized letters span `End ℚ` of the fibre and is also unconstructed; `MatrixUnitReachableByClosedCorrespondences` (RealizedClosedCorrespondenceAlgebra.lean:286-290) occurs only as a hypothesis.

**Comparison at weight p** (`Hodge(p) := ∀ v ∈ U, ∃ Z, cl Z = v`, ExactClay.lean:49-54):

| implication | status |
|---|---|
| `Start ∧ fin ∧ FinalPush ⇒ ∃ cyclic` | [OWNER] `close_weight` :153-166 |
| `∃ cyclic ⇒ Hodge(p)` | [OWNER] `exists_cycle`, KrylovFinale.lean:140-155 |
| `Hodge(p) ⇒ FinalPush` | false [OWNER witness world] |
| `∃ cyclic ⇒ FinalPush` | false [GLM model (b)] |
| `FinalPush ⇒ Hodge(p)` | false without `Start` [GLM model (c)] |
| `FinalPush ⇔ ¬ Blocked` | [GLM] `finalPush_iff_not_blocked` |

## 4. The escape files

GSTQuantaFluxEscape.lean, header :3-5 [OWNER]: "A source from incompatible orders. Starting with the owner's full-wave commutant idea, force an escape from an arbitrary old orbit. No prescribed missing class and no dimension bound enter the test."
```lean
17│def Across (T U : Module.End ℚ A) : Prop := ∀ a, U (T a) = T (U a)
21│theorem central_read (T : Module.End ℚ A) (x : ℕ → A) (step : ∀ n, x (n+1) = T (x n)) (y : A)
23│    (hy : y ∈ Submodule.span ℚ (Set.range x)) :
24│  ∃ R : Module.End ℚ A, R (x 0) = y ∧ ∀ U, Across T U → Across R U
48│theorem order_escape (T F G : Module.End ℚ A) (x : ℕ → A) (step : ∀ n, x (n+1) = T (x n))
49│    (f : Across T F) (g : Across T G) (live : F (G (x 0)) ≠ G (F (x 0))) :
51│  F (x 0) ∉ Submodule.span ℚ (Set.range x) ∨ G (x 0) ∉ Submodule.span ℚ (Set.range x)
76│theorem native_escape (C F G : RealizedCorrespondenceKrylovCertificate V H p)
77│    (f : Across C.hodgeOperator F.hodgeOperator) (g : Across C.hodgeOperator G.hodgeOperator)
79│    (live : F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed)) :
81│  ∃ W : RealizedCorrespondenceKrylovCertificate V H p, (W = F ∨ W = G) ∧
82│    H.cycleClass p ((realizedWordPair W.word).cycleOperator C.seedCycle) = (W.hodgeOperator C.seed).val ∧
84│    (W.hodgeOperator C.seed ∉ Submodule.span ℚ (Set.range C.hodgeOrbit)) ∧
85│    (∀ n, ¬ MatchAt C (W.hodgeOperator C.seed) n) ∧
86│  ∃ q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ, q (W.hodgeOperator C.seed) ≠ 0 ∧ ∀ i, q (C.hodgeOrbit i) = 0
```
- The "escape from an arbitrary old orbit" claim is `native_escape`: for any old certificate `C`, if two challenger certificates commute on the Hodge fibre with `C`'s operator and their two orders differ at `C.seed`, one of them, applied to the old seed, leaves the old orbit span and matches no old tape window.
- **What it assumes**: (i) two challenger certificates `F`, `G` (their own seeds are unused); (ii) two commutation hypotheses, each over the whole fibre; (iii) `live`, the nonzero commutator at the old seed, an arithmetic inequality of two fibre vectors. It is consistent with the Astra rule (separation is arithmetic, not from a different pulse), but it is supplied, not derived.
- **Names**: `outside_every_list` and `beyond_every_power` do not occur anywhere in the repo (git grep, also of `research/`).
- **Enumeration / infinite sums**: none. The file has one scheme, no variety index, no list of varieties; `∀ n, ¬ MatchAt …` ranges over tape blocks and is proved from `fresh` and `match_mem` (Orbit:162-167). The only cycle it produces is the single ordered composition at :82. `MatchAt` uses `sample C n m = mix C.nativeOrbit (score n)` (Orbit:68-73, :95-97), a finite sum of actual native cycles with a finite `score n : List (ℕ × ℚ)`.
- **Constructors**: none. `native_escape`, `order_escape`, `central_read`, `Across` are used nowhere outside the file. Importers: Closure:1 (uses none of them), GSTQuantaFluxResidualOrder.lean:1 (uses none; its header :5-9 says "No old-orbit commutation, cyclicity, or privately chosen challenger seed is used. A supplied nonzero residual read is essential; it is not constructed."), GSTQuantaFluxNativeResearch.lean:142. No theorem of the repo produces a pair `F, G` with the two `Across` hypotheses, nor a nonzero `live`.
- GSTQuantaFlux.lean (the tape) and GSTQuantaFluxOrbit.lean assume nothing of this kind; `first_or_blind` (Orbit:171-186) is unconditional.
- GSTQuantaFluxEndpoints.lean: `DetectAt H P p := ∀ ell alpha, alpha ∈ U → ell alpha ≠ 0 → ∃ Z ∈ P p, ell (H.cycleClass p Z) ≠ 0` (:18-22); `source_of_positive_bounded_and_endpoints` (:71-79) builds `SourceLaw` from `DetectAt` at `0`, at `0 < p ≤ d`, and `Subsingleton (RationalSingularCohomology … (2*p))` for `d < p`. `hzero` (:24-28) assumes a point cycle per component with the indicator values. `SourceLaw H P` is `GPS H P` (SourceLaw.lean:25-26; GSTGlobalPulseSeparation.lean:22-26), the same per-`(ell, alpha)` shape. No enumeration of varieties and no infinite sums; no `P` is constructed.
- GSTQuantaFluxActualPulseSource.lean: `actual_pulse_range_cover` (:31-35) and `actual_source_iff_hodge : SourceLaw H (PulseCollection V) ↔ EveryHodgeClassIsRationalAlgebraic H` (:37-40). The header (:3-5) says the legacy cone "has not yet been directly checked".

## 5. The wanted hit `q (A (cl z)) ≠ 0`, or a wanted cycle, under another name

| file:line | name | form |
|---|---|---|
| Closure:79 | `Blocked`, last conjunct | `q (A (H.cycleClass p z)) = 0` for all licensed quiet `A` (the negated hit) |
| Closure:145 | `FinalPush` | the hit itself, under `∃ A` after `∀ α q d z` |
| Closure:191-192 | `transfer_hit`, `hit` | `q (A (H.cycleClass p w)) ≠ 0` transferred from `w` to `z` |
| Closure:210 | `read_atom` | `∃ x : CodimensionPoint V.X p, f (atomRead H p x) ≠ 0` |
| Closure:223-226 | `PairSignal` | `q (atomRead H p x) * q (A (atomRead H p y)) ≠ q (atomRead H p y) * q (A (atomRead H p x))` |
| Closure:233, :260, :279 | `pair_of_hit`, `hit_of_pair`, `hit_iff_pair` | hit ⇒, ⇐, ⇔ `PairSignal` (⇔ needs `pureAtoms : ∀ x, atomRead H p x ∈ U`, :278) |
| OriginalWord:99, :104 | `Global.receipt (H.cycleClass p a) read A ≠ 0` | `det (fun i j => read i (A^[j] z))`, GSTSPulseGlobalMax.lean:202-203 |
| OriginalWord:130-132 | `cyclic_read`, `ok` | `receipt ≠ 0 → C.IsKrylovCyclic` |
| OriginalWord:179, :194 | `hit` | `∃ A ∈ span S, Global.receipt … ≠ 0` |
| OriginalWord:209-210 | `joint_certificate`, `hit` | `∃ z ∈ span D, ∃ A ∈ span S, Global.receipt … ≠ 0` |
| Escape:50, :79-80 | `live` | `F (G (x 0)) ≠ G (F (x 0))`, `F.hodgeOperator (G.hodgeOperator C.seed) ≠ …` |
| Escape:84 | `fresh` | `W.hodgeOperator C.seed ∉ span (range C.hodgeOrbit)` |
| Escape:86-87 | separating `q` | `q (W.hodgeOperator C.seed) ≠ 0 ∧ ∀ i, q (C.hodgeOrbit i) = 0` |
| Orbit:174 | `first_or_blind`, blind branch | `q x ≠ 0 ∧ (∀ i, q (C.hodgeOrbit i) = 0) ∧ …` |
| Orbit:146 | `all_addresses` | `∃ n ≥ b, ∀ m ≥ stop n, H.cycleClass p (sample C n m) = x.val` |
| Orbit:193-194 | `totality`, right side | `∃ W, ∀ x, ∀ b, ∃ n ≥ b, MatchAt W x n` |
| Endpoints:22 | `DetectAt` | `∃ Z ∈ P p, ell (H.cycleClass p Z) ≠ 0` |
| ActualPulseSource:33, :38 | `actual_pulse_range_cover`, `actual_source_iff_hodge` | `range (cl) ≤ span (cl '' PulseCollection V p)`; `SourceLaw ↔ EveryHodgeClassIsRationalAlgebraic` |
| GSTQuantaFluxSourceWindow.lean:9-13 | `source_program_window`, `hread` | a supplied `read (value z D w) ≠ 0` returns at late windows; header :3-4 "It does not create that read." |
| GSTQuantaFluxResidualOrder.lean:46-49 | `native_residual_order`, `live` | `ell (cl (orderedCycle C F G)) ≠ 0 ∨ ell (cl (orderedCycle C G F)) ≠ 0`, `live` supplied |
| KrylovFinale.lean:140-155 | `exists_cycle` | `∃ Z, H.cycleClass p Z = alpha`, per `alpha` |

Every `live`, `hit`, `hread` row is a hypothesis wherever it appears; none is constructed.

## 6. Gaps

1. `glm/lean/GLMPairW3A.lean` is not kernel-checked.
2. Whether `RankOneOnFibreSupply` holds for the licensed words of `canonicalGenuineFamilyOf inp` is open in the repo; no file constructs a word for a prescribed rank-one action on the fibre.
3. `fin` and `start` for the canonical family are likewise unconstructed (§1).
4. Models (b) and (c) of §3 are abstract worlds satisfying (L1)–(L4); they settle the implication in the abstract vocabulary, not the geometric question of which words exist on a given `V`.
