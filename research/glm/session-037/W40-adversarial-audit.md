# W40 — Adversarial audit of the session's main claims C1–C4 (GLM session 037)
## Assignment
Hostile re-derivation of C1 (acceptance ⇔ chart Hodge), C2 (zero-record refutation), C3 (one word
strictly stronger than a cycle per target), C4 (HODGE-STRENGTH of the reduction laws), plus the four
fragile points (a)–(d). Files read: the owner definitions, `GLMProposed/GLMJanAcceptance.lean`,
`GLMS37W02/W03/W04/W08/W19/W22/W33/W35.lean`, `GLMW62.lean`, `GLMSingleWord.lean`, the W02/W35/W33
reports, `LEDGER.md`, `work/ci-logs/run{2,4,5}` job tables. No Lean file written; nothing else edited.
Repo root on this machine: `/home/z/my-project/work/HC-PROOF` (the BRIEF path is not mounted here).

## Answer in one sentence
C1, C2, C3 are CONFIRMED (C2 with caveats); C4 is CONFIRMED-WITH-CAVEAT: the mathematics of W03/W04/
W08/W19/W22/W35 survives attack, but the Lean of W35 and W22 is CI-RED at HEAD `136ef5b9`, the W35
supply lemma assumes a visible seed (it constructs nothing), and two citations are stale.
Label: C1 `PROVED-CI`, C2 `PROVED-CI` (refutation; non-vacuous), C3 `PROVED-CI` (abstract),
W03/W04/W08/W19 `PROVED-CI` + `HODGE-STRENGTH`, W22/W35 paper `HODGE-STRENGTH` / Lean `LEAN-UNCHECKED`.

## Exact statements relied on (file:line, quoted)
* `GSTHodgeSingleHypothesisOrbitCore.lean:29-34` — `def NativeGSTSingleFoldOrbitLaw (V) (H) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`.
* `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62` — fields `word`, `word_hodge :
  ∀ alpha : ClassicalHodgeFiber V H p, (realizedWordPair word).cohomologyOperator alpha.1 ∈
  rationalHodgeSubspace (H.hodgeBigrading p)`, `seedCycle : codimensionCycles V.X p`, `seed_hodge :
  H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)`; `:123-125` —
  `def IsKrylovCyclic (C) : Prop := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`.
* `GLMJanAcceptance.lean:67-71` — `∀ α : RationalSingularCohomology H.analytification (2 * p),
  α ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ∀ q : … →ₗ[ℚ] ℚ, q α ≠ 0 →
  ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0`; `:78-79` —
  `AcceptanceTarget V H p ↔ ChartHodgeStatement V H p`. `GSTStratificationGate.lean:115-118` —
  `ChartHodgeStatement V H p := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* `GLMW62.lean:73-77` — `glmZeroInputs : ClassicalG0Inputs where … cycleClass := fun _ _ => 0;
  spine := fun V => zeroCycleClassSpine (glmDatum V)`; `:106-108` — `¬ ∀ inp : ClassicalG0Inputs,
  GSTHypothesis (canonicalGenuineFamilyOf inp)`; `:91-92` — hypothesis `hne : Nonempty ↥(glmAnalytification V).space`.
* `GSTProjectivePointsGate.lean:1940-1943` — `g0A_analytification_unconditional V :=
  g0A_analytification_of_projectivePointsGate theProjectivePointsGate V` (no hypothesis).
  `GSTG0GateDischargeGAGA.lean:328-331` — `(hne : Nonempty (ComplexPoint V)) : Nonempty ↥(analytificationOfGate G V).space`.
  `GSTWeightZeroGateDischarge.lean:90-94` — `mem_weight_zero_fiber … : alpha ∈ rationalHodgeSubspace (H.hodgeBigrading 0)`
  for EVERY `H` and EVERY `alpha`. `GSTG0CArbitraryWorld.lean:219-221` — `arbitraryFundamentalClass V A ≠ 0`.
* `GSTGeometricRealizationStage2F.lean:60-63` — `structure AnalytificationData V where space : TopCat;
  pointsEquiv : ComplexPoint V ≃ space`; `:96-99` — `RationalSingularCohomology A n := (rationalSingularCochains A).homology n`.
* `GSTGeometricRealizationStage2G.lean:79-90` — `structure HodgeBigrading VQ n where component :
  Fin (n+1) → Submodule ℂ (Complexification VQ); independent : iSupIndep component; spans : (⨆ a, component a) = ⊤`;
  `:126-138` — `HodgeBigradedBettiData` = `analytification`, `hodgeBigrading`, `cycleClass` (no Hodge condition on `cycleClass`).
* `GLMSingleWord.lean:225-226` `word c a b := c • 1 + (a • X + b • Y)`; `:246-247` `witness_not_cyclic (c a b) (z) :
  span ℚ (range (fun n => (word c a b ^ n) z)) ≠ ⊤`; `:263-269` `target_x`, `target_y`.
* `GLMS37W35.lean` (HEAD numbering) `:86` `shift := ∑ i : Fin k, (e i.castSucc).smulRight (α i.succ)`;
  `:239-241` `cyclic_of_shift_supply (U) (hU : span ℚ (range α) = U) {z} (hz : z ∈ U) (h0 : e 0 z ≠ 0) :
  span ℚ (range (fun n => (shiftWord α e ^ n) z)) = U`.

## Result

### C1 — CONFIRMED (`PROVED-CI`)
Independent derivation. (⇐) If `α = cl Z` then `q (cl Z) = q α ≠ 0`. (⇒) Suppose `α ∈ U`, `α ∉ range cl`.
`range cl` is a ℚ-subspace and `α` is independent of it, so a basis of `range cl` extends by `α`;
the coordinate functional `q` kills `range cl` and has `q α = 1`. The target returns `Z` with
`q (cl Z) ≠ 0`, but `cl Z ∈ range cl`, contradiction. So `U ≤ range cl`.
Quantifier order (b): `∀ α`, then `α ∈ U`, then `∀ q`, then `q α ≠ 0`, then `∃ Z` — `Z` may depend on
`(α, q)`. This is exactly the work order's order. Remark: the stronger-looking order `∀ α ∃ Z ∀ q` is
ALSO equivalent to the chart Hodge statement (if `∀ q` with `q α ≠ 0` reads `cl Z`, then
`α ∉ ℚ·cl Z` is impossible, hence `cl Z = λ α`, `λ ≠ 0`), so the conclusion is not fragile in this point.
Small data: `F = ℚ²`, `C = ℚ`, `cl c = (c,0)`, `U = ℚ(1,1)`: target fails at `α = (1,1)`, `q = pr₂`, and
`(1,1) ∉ range cl`; with `U = ℚ(1,0)` both hold. No counterexample exists over a field. The ONLY
load-bearing hypothesis is that everything is a ℚ-vector space: over ℤ the separation fails
(`2ℤ/4ℤ ⊂ ℤ/4ℤ` contains `2`, no functional `ℤ/4ℤ → ℤ` sees it). Not a defect; it is the reason the
equivalence is true. No hidden `∃`, no degenerate-only truth (if `U = ⊥` both sides are true, if `U ≠ ⊥`
both sides are real statements). The abstract mirror `GLMS37W02.lean:94-96` says the same thing.

### C2 — CONFIRMED-WITH-CAVEAT (`PROVED-CI`, refutation, non-vacuous)
(a) Non-vacuity. `glmAnalytification V := g0A_analytification_unconditional V` has no hypothesis
(`:1940-1943`). `glm_not_forall_inputs` discharges `hne` at `twelvePointWorld` via
`pointSection (0 : Fin 12)` and `analytificationOfGate_nonempty` (`:110-112`), so `glm_not_forall_inputs`
itself carries NO hypothesis. Paper check of the refutation: with `cycleClass = 0`, `hodgeOrbit 0 =
seed = ⟨0, _⟩` and `hodgeOperator 0 = 0`, so every orbit term is `0`, `span = ⊥`; at `p = 0` the fibre
is `⊤` by `mem_weight_zero_fiber` (forced by the `spans` field at weight 0, for ANY bigrading), and it
contains the nonzero `arbitraryFundamentalClass`; so `IsKrylovCyclic` fails for every certificate.
Caveats. (i) The refutation lives at weight `0` only; the stash bigrading has `(p,p)`-slot `⊥` for `p > 0`.
(ii) It refutes the literal `∀ inp` form, which the owner never asserted (`universal_GSTHypothesis_of_inputs`
carries `hC1`, `hC2`) and which SUCCESS-CONTRACT §1 (second form) already excludes. It shows the record
type `ClassicalG0Inputs` does not exclude `cycleClass = 0`; it says nothing about genuine records.
(iii) Header of `GLMW62.lean:2` still says "never compiled" — stale, harmless.

### C3 — CONFIRMED (`PROVED-CI`, abstract, Mathlib-only)
`X w = (0, w₀, 0)`, `Y w = (0, 0, w₀)`; `X² = Y² = XY = YX = 0`. Every word is `W = c + aX + bY = c + N`
with `N² = 0`, so `Wⁿ z = cⁿ z + n cⁿ⁻¹ N z ∈ span{z, Nz}`, of rank ≤ 2 < 3: no `(c,a,b,z)` is cyclic.
Yet `X e₀ = e₁`, `Y e₀ = e₂`, `1 e₀ = e₀` with `cl = id`: every basis target has an honest `(word, seed)`.
Cyclicity ⇒ Hodge is `range_eq_top_of_cyclic` (`GLMSingleWord.lean:84-87`). So "one word" is strictly
stronger. Caveat: the witness is an abstract ℚ-world (the letters are abstract `HonestLetter`s, not
correspondences); the claim is about the linear-algebra shape of the owner's statement, not a variety.

### C4 — CONFIRMED-WITH-CAVEAT
* W03 `family_acceptance_iff_mem_span` (`:53-55`), `graded_acceptance_iff_hodge_slice_of_cover` (`:158-161`),
  W04 `degreeLaw_exists_iff_hodge_of_cover` (`:105-107`), W08 `fixed_bank_iff` (`:29-31`): re-derived.
  A fixed bank/family `s` (fixed BEFORE `α`) pays the target for all `α ∈ U` iff `U ≤ span (cl '' s)`,
  which is `≤ range cl`. The cover hypotheses (`∀ c, ∃ d, c ∈ B d`; nesting for W04) are genuine and
  needed (without them one gets the strictly stronger `U ≤ ⨆ span (cl '' B d)`). `HODGE-STRENGTH`. Green.
* W19 `descent_iff` (`:41-42`): submodule closure; `HODGE-STRENGTH` only because its conclusion
  (`u₀ ∈ A`) IS the Hodge statement for `u₀`; the lower-grade hypothesis is necessary (`:77-79`). Green.
* W22 `pair_hit_gives_cycle` (`:155-156`): `det ≠ 0 ⟺ q(cl a)·q(cl (T b)) ≠ q(cl b)·q(cl (T a))`, so
  the "pair signal" is exactly "one of `a, b, Ta, Tb` is read by `q`" — a reformulation of one
  acceptance instance, not an independent supply. Lean CI-RED (below).
* W35 (c): `cyclic_of_shift_supply` re-derived and CORRECT on paper. `S α_i = α_{i+1}` (`i<k`), `S α_k = 0`;
  `Sⁱ z = Σ_{j+i≤k} e_j(z) α_{j+i}` for `z ∈ U` (dual expansion, where `hz` is used); the coefficient of
  `α_i` is `e₀(z) ≠ 0`, every other term has index `> i`; downward induction gives `U ≤ span{Sᵖ z}`;
  `Sᵖ z` lies in the `S`-invariant span of the `W`-orbit (`S Wⁿ z = Wⁿ⁺¹z − Wⁿ z`), so the spans coincide.
  `e₀ z ≠ 0` is necessary: `z = α₁` gives `span{α₁,…} ≠ U`. **It assumes a visible seed.** In the
  geometric reading `z = H.cycleClass p seedCycle` (`seed_hodge`), so the hypothesis is "a genuine cycle
  whose class is Hodge with nonzero `α₀`-coordinate", i.e. the acceptance instance at `(α₀, e₀)` —
  exactly the kind of `q`-visible cycle the work order asks to construct. Nothing in W35 constructs it;
  moreover the letters `e_i ⊗ α_{i+1}` are built from a basis of the Hodge fibre (a word preselected from
  the Hodge side). The W35 report says this in words (`:86-89`, `:150-152`) but never names the seed as
  an acceptance-target instance. Lean CI-RED (below).
* (d) W33's obstruction "p > dim X ⇒ fibre trivial is FALSE" — CONFIRMED from the structures:
  `AnalytificationData` ties `space` to `X` only by a bijection of types (`Stage2F:60-63`),
  `RationalSingularCohomology A n` is the homology of the singular complex of `A.space` (`:96-99`), and
  `HodgeBigrading` (`Stage2G:79-90`) forces nothing about dimensions; `rationalHodgeSubspace = ⊤`
  whenever `ppComponent = ⊤`, which is a legal choice. W33's paper witness (curve, `space := S²×S²×ℝ²`)
  is valid. Also confirmed: the orbit law is free at every trivial-fibre chart (`GLMS37W33.lean:258`) and
  fails at every nonzero-fibre chart of a zero cycle-class record (`:263-264`); `liveSeed_iff_range_ne_bot`
  carries its hypothesis `h : ∀ c, cl c ∈ U` openly (`:224-225`) — no vacuity.

### CI evidence (local job tables; GitHub API rate-limited, run ids as in `LEDGER.md`)
`work/ci-logs/run2/jobs.txt`, `run4/jobs.tsv`, `run5/jobs.tsv` (= run 53105773707 on `136ef5b9`):
`GLMJanAcceptance` success (run2, run4, run5); `GLMS37W02` success (run2, run4); `GLMW62` success
(run4, run5; file unchanged since `58c25b32`); `verify-glm-universal` success (run2, run4, run5) — the
job that gates `GLMSingleWord.lean`; `GLMS37W03/W04/W08/W19` success. `GLMS37W35` FAILURE (run5, 36
errors), `GLMS37W22` FAILURE (run4, run5). I could not read the green runs' `#print axioms` lines; the job
gate greps `error:|sorryAx`, so a pass excludes `sorryAx`.

## Lean file
None written (audit only).

## Places that supply the wanted cycle under another name
none found. W35 assumes the seed (`h0 : e 0 z ≠ 0`); W22 assumes the signal (`det ≠ 0`); GLMW62 supplies
only the zero cycle.

## Defects found (exact line at HEAD `136ef5b9`; the coordinator applies fixes)
1. `GLMProposed/GLMS37W35.lean:26-27` and `:83` — section `variable`s `hidem`, `horth`, `hsum`, `hα` are
   not auto-included in theorems whose STATEMENTS do not mention them (Lean 4 inclusion rule); proofs use
   them → `unknown identifier` at `:37 :38 :44 :46 :52 :54 :67` (Part A) and `:95 :106 :138 :168 :182 :207 :210
   :243` (Part B, incl. inside `cyclic_of_shift_supply`), with cascades at `:111-113 :131 :146 :159-167 :247`.
   Fix: insert `include hidem horth hsum` after `:27` and `include hα` after `:83`, or make them explicit
   arguments. NOTE: the working tree is being repaired concurrently in the second way (uncommitted diff,
   56+/29−); I did not touch it. Until a green run on that SHA, W35's Lean is `LEAN-UNCHECKED`.
2. `GLMProposed/GLMS37W22.lean:75-78` — the proof of `mulVec_readingMatrix` does not elaborate
   (`subscriptTerm` errors at `:75:27`), so the constant is missing and `:124`, `:138`, `:165` fail
   (`Unknown identifier mulVec_readingMatrix`). Fix: rewrite the proof as
   `funext i; fin_cases i <;> simp [readingMatrix, Matrix.mulVec, Fin.sum_univ_two] <;> ring`
   (`LEAN-UNCHECKED` suggestion); the three dependents then compile unchanged.
3. `GLMProposed/GLMS37W02.lean:17` and `:49` (and W02 report `:36`, `:114`) cite
   `GLMProposed/GLMJanAcceptance.lean:83` / `:95` for `AcceptanceTarget`; after the W37 repair the
   definition is at `:67-71`. Fix: replace `:83` by `:67` (twice).
4. Stale headers: `GLMS37W02.lean:2-8` and `GLMW62.lean:2` say "never compiled"; both are kernel-checked.
No mathematical defect in any kernel-checked statement; no hidden hypothesis, swapped quantifier or
vacuous `∃` found in `GLMJanAcceptance.lean`, `GLMS37W02.lean`, `GLMW62.lean`, `GLMSingleWord.lean`.

## What remains
Surviving statements, with every quantifier:
* `∀ V H p, (∀ α, α ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ∀ q : H^{2p} →ₗ[ℚ] ℚ, q α ≠ 0 →
  ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0) ↔ rationalHodgeSubspace (H.hodgeBigrading p) ≤ range (H.cycleClass p)` — proved.
* `¬ ∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)` — proved; witness `glmZeroInputs`,
  failure at weight `0` of every world with nonempty analytification.
* `∀ inp, (∀ V p, ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p) → GSTHypothesis (canonicalGenuineFamilyOf inp)`
  for records with GENUINE fields — OPEN (it is the rational Hodge conjecture on arbitrary `X` plus a cyclic
  word per chart; the fold supply of W35 needs honest shift letters and a visible seed, neither constructed).
* `∀ V H p, rationalHodgeSubspace (H.hodgeBigrading p) = ⊥ → NativeGSTSingleFoldOrbitLaw V H p` — paper
  only (`GLMS37W33`); the boundary grades `p > dim X` are NOT free for the owner's definitions.
* W35 and W22 Lean: unchecked until a green CI run on the repaired commit.
