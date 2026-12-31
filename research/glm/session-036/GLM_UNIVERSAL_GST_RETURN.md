# GLM — Universal GST · S-construction · Quanta-Flux — final return

Session 036 (GLM only; no external agent service). Branch `glm53/universal-gst-word`, base `ed3f1f9ff20d9e8a5ab357bd9b07cd0a1aedf00d` (head of `integration/gst-hodge-proof-spine`, re-fetched and unchanged at the time of this return). Astra's projection read at `c4196a3b042df23b8c7cc35bb6cb50f7b422097e` as ordered (`research/gst-astra-projection` has since advanced to `b846cf3ad8a3`, not read). Dot's lane `research/gst-s-field-dot` at `81f242d3`. Nothing was force-pushed, merged or overwritten; the only files changed on the branch are `GLMSingleWord.lean`, `GLMRulingFold.lean`, one lake root, one workflow, and the regenerated module inventory (which drops one inventory row for `CheckRound1123.lean`, a file tracked in no branch).

Scope labels used below: **OWNER (Lean)** = statement in the repo at the cited commit; **GLM-PROVED (Lean, CI)** = GLM statement kernel-checked by the GitHub Actions run cited; **GLM-PROPOSED** = GLM statement written but not kernel-checked; **GLM-INFERENCE** = mathematical reading, not formalised.

---

## 0. Verdict

`GSTHodgeProofSpine.GSTHypothesis (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)` is **not proved**. No theorem in the repo proves it from free data: of the declarations whose conclusion is `GSTHypothesis X`, every one carries a hypothesis binder (W6-1 audit, 64 declarations in positive form, 10 as an iff), and the three closure routes each consume one proposition that no lemma of the repo constructs.

What this session adds is exact and kernel-checked:

1. The **one-word obligation is strictly stronger than "a cycle for each target"** — a world where every basis target has an honest (word, seed) and the Hodge statement holds, yet no single word has a cyclic orbit (`GLMSingleWord.witness_not_cyclic`).
2. The **Quanta-Flux push `FinalPush` is strictly stronger than the Hodge statement at the weight** — in the same world the push fails (`GLMSingleWord.witness_no_push`), so `close_family` cannot be closed by proving Hodge first.
3. The **owner's own Round-5 candidate word is rank one**: `quadricFoldOperator` is `LinearMap.smulRight f β`, so its Krylov span from any seed lies in $\operatorname{span}\{z,\beta\}$; it is cyclic only on fibres of rank at most two (`GLMSingleWord.smulRight_span_le`, `finrank_le_two_of_cyclic_smulRight`; repo-typed instance in `GLMRulingFold.lean`).

The surviving failure, with its reproducible witness, is in §5.

---

## 1. The target, with every quantifier preserved (OWNER, Lean)

```lean
-- GSTHodgeProofSpine.lean:13-16
abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V
def GSTHypothesis (data : HodgeDataFamily) : Prop :=
  ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)
-- GSTHodgeSingleHypothesisOrbitCore.lean:29-34
-- NativeGSTSingleFoldOrbitLaw V H := ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
-- GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-60, :123-125
structure RealizedCorrespondenceKrylovCertificate V H p where
  word : RealizedCorrespondenceWord V H p
  word_hodge : ∀ alpha : ClassicalHodgeFiber V H p,
    (realizedWordPair word).cohomologyOperator alpha.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  seedCycle : codimensionCycles V.X p
  seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)
def RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic (C) : Prop :=
  Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
-- GSTCanonicalGenuineFamily.lean:296-299
def canonicalGenuineFamilyOf (inp : ClassicalG0Inputs) : HodgeDataFamily :=
  fun V => canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading inp.cycleClass V
```

Quantifier order: $\forall V\;\forall p\;\exists\,(\text{word},\text{seed})$ — the word and the seed are chosen **before** the Hodge classes of the fibre are quantified (the certificate's `word_hodge` is $\forall\alpha$). The canonical family is the record `ClassicalG0Inputs` (fields `analytification`, `hodgeBigrading`, `cycleClass`, `spine`, `:189-284`) re-packaged; the construction is visible and it is a re-packaging of four fields.

---

## 2. The proof chains in the repo and the input each one consumes

| Route | Theorem (file:line) | Consumes | Status of the consumed input |
|---|---|---|---|
| Spine | `closeAt`, `closeFamily`, `exists_cycle` (KrylovFinale `:140-146`) | a cyclic certificate | proved implication; conclusion is the Hodge statement |
| A | `universal_GSTHypothesis_of_inputs (inp) (hC1 : canonical_fiber_finiteness inp) (hC2 : canonical_live_chart_discharge inp)` (GSTUniversalGenuineClosure.lean `:387-391`) | `inp` (G0-B, G0-C, G0-D), `hC1`, `hC2` | supplied, no constructor. `hC2`'s live disjunct reduces by `liveCapacityChart_iff` (GSTLiveChartCollapse.lean `:147-215`) to the fold supply plus `ChartHodgeStatement`, which is `rationalHodgeSubspace … ≤ LinearMap.range (H.cycleClass p)` verbatim — the target at weight $p$. Its monogenic disjunct is the Hodge statement in one-cycle form. |
| B | `close_family (data) (fin) (start : ∀ V p, Start (data V) p) (push : ∀ V p, FinalPush (data V) p) : GSTHypothesis data` (GSTQuantaFluxClosure.lean `:168-179`) | `fin`, `Start`, `FinalPush` | `Start` and `FinalPush` occur only as definitions and hypothesis positions. Owner's note: "This sufficient condition can be stronger than necessary for a particular run. It is a geometric obligation." |
| C | `totality (data) : GSTHypothesis data ↔ ∀ X r, ∃ W, ∀ x, ∀ b, ∃ n ≥ b, MatchAt W x n` (GSTQuantaFluxOrbit.lean `:190-194`) | nothing | an equivalence; neither side is discharged |
| D | `global_cyclic_with_seed … (hit : ∃ A ∈ span S, Global.receipt (cl a) read A ≠ 0)` (GSTSOriginalWord.lean `:172-185`) | a nonzero period determinant over a supplied letter set `S` | `hit` has no constructor outside its own file |

W6-1 also records: `∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)` is **false** — the record with the zero cycle-class map satisfies the spine laws (`zeroCycleClassSpine`, GSTClassicalHodgeGeometricCycleClassSpine.lean `:162-181`) and fails the conclusion at any world with a nonzero Hodge fibre. Any theorem with that conclusion must therefore carry a hypothesis excluding such records.

What the repo's gates certify (W6-3, W6-4): the owner's gate `gst-proof-spine.yml` builds `closeAt`, `closeFamily`, `stage2G_of_GST` and `universal_GSTHypothesis_of_inputs` (the last only in its conditional form) and fails on `error:`/`sorryAx`; it does not pin the axiom lists (`#guard_msgs` occurs in no Lean file). `GSTQuantaFluxClosure` is registered as a lake root zero times and built by no workflow, so `close_family` has no recorded kernel check; a text audit of the 319-file union of the four cones finds no `axiom`, `opaque`, `unsafe`, `sorry`, `admit` or `native_decide`.

The genuine input (W5-1, W5-2, W6-2): `V` is a Mathlib scheme and `codimensionCycles V.X p` is the free ℚ-space on coheight-$p$ points, so the cycles are genuine. The analytification is a `TopCat` record whose point set is pinned but whose topology is free (the discrete topology is a legal inhabitant); the Hodge bigrading is pinned to the true $H^{p,p}$ only by prose; and the cycle-class field is a free linear map constrained by the five spine laws, which pin exactly kernel stability under the supplied operators — the zero map satisfies all five. Mathlib v4.33.0-rc2 contains no Hodge theory, no fundamental class, no Chow group and no coherent cohomology, so none of these fields can be constructed from it today.

---

## 3. Kernel-checked GLM results

### 3.1 `GLMSingleWord.lean` (Mathlib only) — CI green at `d3b23085`

Run [52996386585](https://github.com/kyo-oo/HC-PROOF/actions/runs/52996386585), job `verify-glm-universal`: `LEAN PASSED`; every `#print axioms` line reads `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide`, axiom, or changed target.

Setting for §1–2: `F C` ℚ-vector spaces, `cl : C →ₗ[ℚ] F`, an *honest letter* `T : HonestLetter cl` (`cyc : C →ₗ C`, `coh : F →ₗ F`, `natural : cl ∘ₗ cyc = coh ∘ₗ cl` — the naturality square of the owner's `CycleClassOperatorPair`), `nativeOrbit`, `hodgeOrbit`.

| Theorem | Statement |
|---|---|
| `hodgeOrbit_eq` | `hodgeOrbit cl T z n = cl (nativeOrbit cl T z n)` |
| `hodgeOrbit_mem_range` | `hodgeOrbit cl T z n ∈ LinearMap.range cl` |
| `span_orbit_le_range` | `span ℚ (range (hodgeOrbit cl T z)) ≤ range cl` |
| `le_range_of_cyclic` | `Fib ≤ span ℚ (range (hodgeOrbit cl T z)) → Fib ≤ range cl` — for honest letters, spanning **is** the Hodge statement at the weight |
| `range_eq_top_of_cyclic` | `span ℚ (range (hodgeOrbit cl T z)) = ⊤ → range cl = ⊤` |
| `pow_apply_mem_of_invariant` | `z ∈ K → (∀ w ∈ K, W w ∈ K) → (W ^ n) z ∈ K` |
| `W_sq_apply` | `(W − c•1)^2 = 0 → W (W x) = c • W x + (c • W x − (c*c) • x)` |
| `pow_mem_of_sub_sq` | `(W − c•1)^2 = 0 → (W ^ n) z ∈ span ℚ (range ![z, W z])` |
| `witness_not_cyclic` | `span ℚ (range (fun n => (word c a b ^ n) z)) ≠ ⊤` for all `c a b z` in the witness world |
| `witness_hodge` | `range (LinearMap.id : Wit →ₗ[ℚ] Wit) = ⊤` |
| `witness_push_fails` | `(word c a b) ![0,1,0] = c • ![0,1,0]` |
| `witness_no_push` | `proj₀ ![1,0,0] ≠ 0 ∧ proj₀ ![0,1,0] = 0 ∧ proj₁ ![0,1,0] ≠ 0 ∧ ∀ c a b, proj₀ ((word c a b) ![0,1,0]) = 0` |
| `pow_apply_of_quadratic`, `pow_mem_of_quadratic`, `span_le_of_quadratic` | `W * W = c • W → span ℚ (range (fun n => (W ^ n) z)) ≤ span ℚ (range ![z, W z])` |
| `smulRight_sq`, `smulRight_span_le` | `(LinearMap.smulRight f β)^2 = (f β) • smulRight f β`; `span ℚ (range (fun n => (smulRight f β ^ n) z)) ≤ span ℚ (range ![z, β])` |
| `finrank_le_two_of_cyclic_smulRight` | `[FiniteDimensional ℚ F] → span ℚ (range (fun n => (smulRight f β ^ n) z)) = ⊤ → finrank ℚ F ≤ 2` |
| `blind_subtraction`, `sign_separation_iff` | `(∀ W, q (cl W) = 0) → q (α − cl Z) = q α`; `q (cl Z) = q (cl (−Z)) ↔ q (cl Z) = 0` (Astra's arithmetic separation) |

### 3.2 `GLMRulingFold.lean` (repo-typed) — GLM-PROPOSED, CI job `verify-glm-ruling-fold` still running at the time of this return

Job [164091516187](https://github.com/kyo-oo/HC-PROOF/actions/runs/52996386585) compiles the 461-module import cone of `GSTRulingProjectorsRealized` from scratch (the owner's gate restores a `.lake/build` cache and finishes in minutes; this job has no such cache). It had been compiling for 123 minutes when this return was written; it is **not green**, and its three theorems carry **no recorded axiom list**. The abstract laws it instantiates are kernel-checked in §3.1.

Statements:

```lean
theorem quadricFoldOperator_span_le (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m)) (hαβ : LinearIndependent ℚ ![α, β])
    (z : RationalSingularCohomology A (2 * m)) :
    Submodule.span ℚ (Set.range (fun n => ((quadricFoldOperator m A α β hαβ) ^ n) z)) ≤
      Submodule.span ℚ (Set.range (![z, β] : Fin 2 → RationalSingularCohomology A (2 * m)))

theorem hodgeOrbit_val_eq_pow (C : RealizedCorrespondenceKrylovCertificate V H p) (n : ℕ) :
    (C.hodgeOrbit n).1 = (((realizedWordPair C.word).cohomologyOperator) ^ n)
      (H.cycleClass p C.seedCycle)

theorem rank_le_two_of_cyclic_rank_one (C : RealizedCorrespondenceKrylovCertificate V H p)
    (f : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (β : RationalSingularCohomology H.analytification (2 * p))
    (he : (realizedWordPair C.word).cohomologyOperator = LinearMap.smulRight f β)
    (hcyc : C.IsKrylovCyclic) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) ≤ 2
```

The instantiation rests on two owner statements: `quadricFoldOperatorOf α β f g := LinearMap.smulRight f β` (GSTQuadricRulingLetterSupply.lean `:139-140`, `:274-279`) and `rulingCompositePair_cohomologyOperator … = quadricFoldOperator m A α β hαβ` (GSTRulingProjectorsRealized.lean `:357-370`). W4 computed that at the ruling dual pair $f\beta = 0$, so the Round-5 word is nilpotent with orbit $z,\ (f z)\,\beta,\ 0,\ 0,\dots$; it serves exactly the rank-2 quadric middle fibre from a seed with nonzero $\alpha$-coordinate, and that fibre is already served unconditionally by the swap word alone (`quadricResidueDatum_middleChart_certificate`, GSTQuadricOrbitLawResidue.lean `:794-803`).

---

## 4. The native construction, lane by lane

| Lane (files) | What is constructed | Verdict for native birth |
|---|---|---|
| Ruling letters (GSTRulingProjectorsRealized, GSTQuadricRulingLetterSupply) | two orthogonal projectors $P_0,P_1$ with $P_0+P_1=1$, a swap $S$, and $E_{10}=P_1SP_0=\beta\otimes f$; gated on `RealizesAmbientOnPoints` licences $K_0,K_1$ | The algebra is $M_2(\mathbb Q)$ on $\operatorname{span}\{\alpha,\beta\}$. No word of it is cyclic on a fibre of rank $\ge 3$ (§3.2). `rulingCompositePair` is a `CycleClassOperatorPair`, not a `RealizedCorrespondenceWord`; it enters the certificate only through `rulingCompositeLetter`, gated on composite geometries. |
| Forced-two cut algebra + conic exchange (GSTNativeForcedTwoCutAlgebra, GSTNativeConicExchange) | a ring isomorphism `quadCRT` under `hu : ∀ i, (2*a i)*u i = 1`; a finite identity on an 8-element pattern type | Neither file mentions `codimensionCycles`, `cycleClass` or a word. The only "birth" is `actual_source_of_mod3_span … : Function.Surjective cl` from a **supplied** pulse family (GSTNativeForcedTwoWorldtrace.lean `:95-102`). On $\mathbb P^2$ the three component classes coincide (all degree 1); on a quadric surface the forced pair is rationally equivalent (rank $\le 1$), so three independent classes need $\rho\ge 3$ and two externally supplied residuals. The conic exchange contributes no cycle. |
| Čech / normal chart / orientation (GSTNativeCech*, GSTNativeGlobalCech*, GSTNativeGlobalOrientationCocycle) | relative exactness of **singular chain** complexes; detectors (functionals killing boundaries) | No algebraic cycle is born. Every theorem takes a bare `X : TopCat`; `NormalBank` is defined once and appears only as a hypothesis (13 occurrences). The cone is `research/archive`, imported only by the imports-only `GSTQuantaFluxNativeResearch.lean`. |
| Division / graph transport / N-hole (GSTPermanentDivision, GSTNavigationDivisionReadTransport, GSTOwnerExoticNHole, GSTHodgeWaveAllNHoleReadout, GSTHZColumnsDivision, GSTExoticDefectOperator) | hole-coordinate operators on `Fin s.holes → ℚ`; nilpotent defect $\delta$ with $(\delta c)_i=\kappa_i\kappa_{i+1}c_{i+1}$ | No correspondence word is constructed anywhere in the route; `RealizedCorrespondenceWord`, `codimensionCycles`, `cycleClass` have zero occurrences in the nine abstract files. The route's target-shaped conclusion is propositionally equivalent to `GSTHypothesis data`, so "one word before the targets" constrains the construction, not the statement. |
| S-construction (GSTSOriginalWord.lean) | `grow_original`: one word `C.word` for the whole orbit of native cycle classes, stopping at a blocked state | Needs a licensed letter supply and a live seed (`Start`). The blocked state is `Blocked`; its discharge is exactly `FinalPush` (W3-A: `FinalPush H p ↔ ¬ Blocked H p`). |
| Quanta-Flux (GSTQuantaFluxClosure, GSTQuantaFluxEscape) | `word_or_blocked`, `transfer_hit`, `pair_of_hit`, `hit_iff_pair` | `close_family` consumes `Start` and `FinalPush`; neither is constructed. `native_escape` assumes a supplied nonzero commutator at the old seed. Astra's names `outside_every_list`, `beyond_every_power` occur at `c4196a3b` and nowhere at the integration head: `GSTSPhysicalFlux.lean` (29 declarations) exists only on Astra's branch. |
| Quanta-Flux escape (GSTQuantaFluxEscape, GSTQuantaFluxSourceWindow, GSTQuantaFluxEndpoints, GSTQuantaFluxActualPulseSource) | `order_escape`, `native_escape`: from two supplied certificates and a supplied nonzero commutator at the old seed, one of the two words moves the seed out of the old span | The escape re-expresses a supplied reading; nothing produces a triple with `live`. In the witness world the licensed algebra is commutative (117,649 commutators checked, all zero), so the commutator test is vacuous there although a licensed escape exists ($Y\cdot 1=y\notin\operatorname{span}\{1,x\}$). `actual_source_iff_hodge` (ActualPulseSource `:37-40`) states `SourceLaw H (PulseCollection V) ↔ EveryHodgeClassIsRationalAlgebraic H`: the target as a conclusion-level equivalence. No file enumerates varieties or uses an infinite formal sum as a cycle. |
| Atomic route (`read_atom`, `PairSignal`, `hit_iff_pair`, GSTQuantaFluxClosure.lean `:181-287`) | reduces the hit to a $2\times2$ determinant of the readings $q$, $q\circ A$ on two point cycles | The same obligation in atomic form: the equivalence holds for one and the same word $A$, so `∃ A licensed ∧ Quiet` is not discharged. `pureAtoms` follows from the spine law at the canonical family (`canonical_pointClass_is_hodge`, GSTCanonicalGenuineFamily.lean `:331-337`). At any weight with a nonzero cycle class the reduced statement implies $U\le\operatorname{pointCycleClassSpan}$, which is the weight-$p$ Hodge statement (`bigradedBettiHodgeStatement_iff_atomic_span`, GSTClassicalHodgeAtomicSpan.lean `:142-148`). |
| Native source construction (GSTOwnerNativeSourceConstruction) | `owner_native_source_landing : Function.Surjective D.cl` over an abstract module `A` | `hZ` is a supplied premise (`:95`); the file never mentions `codimensionCycles`, `cycleClass` or a variety. `OwnerExactnessGap` (`:109-111`) is the per-weight Hodge conclusion in disguise. A native seed at every (V,p) cannot hold unguarded: it forces every Hodge fibre to be nontrivial. |
| Astra's S-field physical flux (GSTSPhysicalFlux.lean at `c4196a3b`) | arithmetic on a 3-element enumeration `Pulse`: `signal`, `evolve`, `response`, `escape_all`, `beyond_every_power` | Separation of pulses only. Of 17 theorems, none mentions a cycle, a cycle class, a Hodge class or a cohomology class. No bridge from a `Pulse` inequality to `q (A (cl z)) ≠ 0` exists at either commit. |

---

## 5. The precise surviving failure and its reproducible witness

**Failure.** For every `inp` with a nonzero Hodge fibre at some $(V,p)$, the two unconstructed inputs are: (i) a native seed and a licensed word whose orbit spans the fibre (routes A, D), or (ii) the push `FinalPush` (route B). Both are Hodge-strength; (ii) is strictly stronger than the Hodge statement at the weight.

**Witness (GLM-PROVED, Lean, CI).** Let $\mathrm{Wit}=\mathbb Q^3$ with basis $1,x,y$, cycle class $\mathrm{cl}=\mathrm{id}$ (so the Hodge statement holds: `witness_hodge`), and honest letters
$$X:1\mapsto x,\qquad Y:1\mapsto y,\qquad X^2=Y^2=XY=YX=0 .$$
Every word is $W_{c,a,b}=c\cdot 1+aX+bY$; it satisfies $(W_{c,a,b}-c)^2=0$ (`word_sub_sq`), so by `pow_mem_of_sub_sq` its Krylov span from any seed $z$ lies in $\operatorname{span}\{z,\,Wz\}$ — rank at most two. Hence **no word is cyclic** on $\mathbb Q^3$ (`witness_not_cyclic`), although each basis target has an honest (word, seed): `target_x` ($X\cdot 1=x$), `target_y` ($Y\cdot 1=y$).

For the push: take $\alpha=1$, $q=\mathrm{proj}_0$, $d=\mathrm{proj}_1$, and the pivot $z=x$. Then $q\alpha=1\ne0$, $qz=0$, $dz=1\ne0$, and $q(W_{c,a,b}z)=0$ for **every** word (`witness_no_push`). The abstract Quanta-Flux push $\exists A$ licensed $\wedge$ quiet $\wedge q(Az)\ne0$ fails; `Start` holds (the seed $1$ is live); no word is cyclic — exactly what the owner's `close_weight` predicts, since the push is what closes the blocked state. A fresh pulse with $q(\mathrm{cl}\,Z)\ne0$ exists ($Z=1$) but is the image of the pivot under no word.

Consequences (GLM-INFERENCE):
- "A cycle for each target" does not give the common word; the one-word obligation is strictly stronger.
- Proving the Hodge statement at a weight first cannot discharge `FinalPush`; the push demands a letter supply that moves any pivot into any separating reading. The smallest supply condition giving it (W3-A, GLM-PROPOSED): for every Hodge class $\alpha$ and every fibre reading $e$, one realized word acts on the fibre as $v\mapsto (e\,v)\,\alpha$. No such supply is constructed in the repo.
- The Round-5 ruling word cannot be the common word for any fibre of rank $\ge 3$.
- At rank 2 the push is true and cheap: with fibre $\operatorname{span}\{\alpha,\beta\}$ and the full matrix algebra licensed, `Quiet` is vacuous (the pair $(\alpha_0, z)$ is a basis) and the word is explicit — the fold $E_{10}$ if $f(z)\ne0$, the swap $S$ otherwise (W3-A attacker, 33,920 configurations checked exactly). At `quadricDatum` only $\operatorname{span}\{1,S\}$ is licensed without a gate, and the tuple $(\alpha,\,f-g,\,g,\,Z_A+Z_B)$ defeats every word $c\cdot 1+s\cdot S$ because $S(\alpha+\beta)=\alpha+\beta$. At rank 3 `Quiet` is no longer vacuous and moving a vector off its line no longer gives a hit.
- The growth of the native orbit stops finitely and always below the owner's budget (`past_bound` forces $n\le\operatorname{finrank}U$); the stop is a rank statement, and in the witness world `Blocked` is a genuine obstruction, not a re-read (W5-3).

---

## 6. Commits, CI, and the swarm ledger

Commits on `glm53/universal-gst-word` (all with trailer `Co-Authored-By: Z CLI <noreply@z.ai>`):

| Commit | Content | Run | Verdict |
|---|---|---|---|
| `91c5e87a` | first pass | [52987738492](https://github.com/kyo-oo/HC-PROOF/actions/runs/52987738492) | failure (lemma names) |
| `7b1d690a` | second pass | [52992182444](https://github.com/kyo-oo/HC-PROOF/actions/runs/52992182444) | failure (3 defects; Honest + Krylov sections clean) |
| `8fef19a7` | third pass | [52992749173](https://github.com/kyo-oo/HC-PROOF/actions/runs/52992749173) | failure (2 defects) |
| `3f1e710c` | fourth pass + `witness_no_push` | [52993171300](https://github.com/kyo-oo/HC-PROOF/actions/runs/52993171300) | **success** |
| `17c67698` | rank-one section | [52993843148](https://github.com/kyo-oo/HC-PROOF/actions/runs/52993843148) | failure (3 new proofs) |
| `4c2e4714` | repair | [52994272846](https://github.com/kyo-oo/HC-PROOF/actions/runs/52994272846) | failure (1 rewrite) |
| `2d64c31a` | repair | [52994871661](https://github.com/kyo-oo/HC-PROOF/actions/runs/52994871661) | **success** |
| `bd27cfa5` | rank corollary + `GLMRulingFold` | [52995532053](https://github.com/kyo-oo/HC-PROOF/actions/runs/52995532053) | job 1 failure (Fintype instance); run cancelled by the superseding push — not green |
| `d3b23085` | `classical` fix | [52996386585](https://github.com/kyo-oo/HC-PROOF/actions/runs/52996386585) | job `verify-glm-universal`: **success**; job `verify-glm-ruling-fold`: **in progress** at 18:12 UTC after 123 min (timeout 170 min) — pending, not green |

Swarm: the environment permits 4 concurrent sub-agents. 27 workers were launched and all 27 reported (W1: 6/6, W2: 7 of 10 planned, W3: 4 of 8, W4: 1 of 6, W5: 3 of 6, W6: 4/4); 13 of the 40 planned were not launched. Each worker wrote one report under `glm/W1 … glm/W6` and, where assigned, one GLM-PROPOSED Lean file under `glm/lean/` (13 files, none kernel-checked). Worker findings relied on above: W6-1 (no free-data theorem concludes `GSTHypothesis`), W6-2 (genuine schemes and cycles; free topology, bigrading, class map), W6-3/W6-4 (what the gates certify), W5-1 (no true bigrading constructed), W5-2 (the five spine laws pin kernel stability only), W5-3 (finite termination is a rank statement), W4 (the ruling algebra is $M_2(\mathbb Q)$), W3-A/B/C/D, W2-A…E. Full ledger: `glm/LEDGER.md`.

---

## 7. What remains to close the target (exact statements)

1. A constructor of `ClassicalG0Inputs` at arbitrary $V$ whose `hodgeBigrading` is the true $H^{p,p}$ (G0-B), whose `cycleClass` lands in genuine rational cohomology (G0-C), and which satisfies the five spine laws (G0-D).
2. A native seed at each $(V,p)$ with nonzero fibre (`Start`): one algebraic cycle whose class is a nonzero Hodge class.
3. One of: the common word with cyclic orbit (`GSTHypothesis` itself), or the push `FinalPush`, or the period-determinant hit of `global_cyclic_with_seed`. Each is Hodge-strength; none has a constructor in the repo.

Everything above the supplied inputs is proved by the owner and unchanged.
