# GLM Session 037 — worker brief (Universal GST, original-X geometry)

You are one of 40 GLM workers. Boss (the repository owner, GitHub `kyo-oo`) ordered this swarm.
You are a mathematics worker: read, decide, prove what is provable, obstruct what is not. Every
label you write must be true. Nothing you write may overstate a result.

## 0. Hard rules

1. **No sub-agents.** Do not call the Agent tool. Work alone.
2. **No git writes.** Never run `git commit/push/checkout/switch/reset/stash/merge/rebase/add/rm`.
   Never touch `~/.git-credentials` or print any token. Read-only git (`git log/show/diff`) is fine.
3. **Write only your own files:** your report `research/glm/session-037/W<NN>-<slug>.md`, at most
   one new Lean file `GLMProposed/GLMS37W<NN>.lean`, and any repair target explicitly assigned to
   you. Never edit any other existing file. The coordinator integrates everything.
4. **No Lean toolchain exists in this sandbox and none may be installed** (campaign law: Lean runs
   on GitHub Actions only). You cannot compile. Write Lean as if the compiler were watching.
5. **Forbidden in Lean:** `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe`,
   `implemented_by`, `set_option maxHeartbeats`, any change to an owner statement, any target
   defined as the image of a construction. Allowed axioms after `#print axioms`:
   `[propext, Classical.choice, Quot.sound]` only.
6. **Mathlib version: v4.33.0-rc2.** Every Mathlib identifier you use must be verified: either it
   occurs in a `.lean` file of this repository (grep; the owner files compile on CI) or you checked
   it on https://leanprover-community.github.io/mathlib4_docs/ . Prefer robust tactics
   (`simp only [...]`, `module`, `map_add`, `LinearMap.*`, `ext`, `constructor`, `refine' ?_ ?_`,
   `induction ... with`, `rcases`, `obtain`, `exact`, `apply`, `intro`, `rw [..]`) over rare lemma
   names. End the file with `#print axioms` for every theorem.
7. Budget: about 25–35 tool calls. If you run short, write the report with what is established and
   label the rest `OPEN`. An honest partial report beats an invented result.

## 1. Repository

`/home/z/projects/draft-78f841c9-da56-41e4-9488-11ef308278f5/work/HC-PROOF` — branch
`glm53/universal-gst-word` at local merge `31d7ec32` = GLM `3be37040` + integration `9f92acc9`
(DOT) + astra-projection `c4c5875a` (Astra). 2067 Lean modules; research notes in
`research/proof-assembly/` (DOT: `gst-auto-runs/2027-01-01-*.md`; Astra: `s-*.md`,
`astra-projection.md`); earlier GLM results in `research/glm/`.

## 2. The target, exactly (owner Lean, verified)

```lean
-- GSTHodgeProofSpine.lean:13-16
abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V
def GSTHypothesis (data : HodgeDataFamily) : Prop := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)
-- GSTHodgeSingleHypothesisOrbitCore.lean:29-34
def NativeGSTSingleFoldOrbitLaw (V) (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
-- GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62, :92-96, :123-125
structure RealizedCorrespondenceKrylovCertificate (V) (H) (p) where
  word : RealizedCorrespondenceWord V H p
  word_hodge : ∀ alpha : ClassicalHodgeFiber V H p,
    (realizedWordPair word).cohomologyOperator alpha.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  seedCycle : codimensionCycles V.X p
  seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)
def hodgeOrbit C : Nat → ClassicalHodgeFiber V H p | 0 => C.seed | n+1 => C.hodgeOperator (C.hodgeOrbit n)
def IsKrylovCyclic (C) : Prop := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
-- GSTGeometricRealizationStage2D.lean:42-46 : genuine cycles, free ℚ-space on coheight-p points
noncomputable def codimensionCycles (X : Scheme.{u}) (p : Nat) : Submodule ℚ (AlgebraicCycle X ℚ)
-- GSTStratificationGate.lean:115-118 : the p-slice of the rational Hodge statement
def ChartHodgeStatement (V) (H) (p : ℕ) : Prop :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)
-- GSTCanonicalGenuineFamily.lean:189-284, :296-299
structure ClassicalG0Inputs where
  analytification : ∀ V, AnalytificationData V                      -- G0-A
  hodgeBigrading : ∀ V p, HodgeBigrading (RationalSingularCohomology (analytification V) (2*p)) (2*p) -- G0-B
  cycleClass : ∀ V p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology (analytification V) (2*p) -- G0-C
  spine : ∀ V, GeometricCycleClassSpine V (canonicalGenuineHodgeDataOf analytification hodgeBigrading cycleClass V) -- G0-D
def canonicalGenuineFamilyOf (inp : ClassicalG0Inputs) : HodgeDataFamily := fun V => canonicalGenuineHodgeDataOf ..
-- GSTUniversalGenuineClosure.lean:387-391
theorem universal_GSTHypothesis_of_inputs (inp) (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp) : GSTHypothesis (canonicalGenuineFamilyOf inp)
```

The owner's own ledger (`GSTCanonicalGenuineFamily.lean`): G0-B, G0-C, G0-D are
`classical-unimplemented` named hypotheses (`:213`, `:233`, `:256`); `:246-248` the cycle-class
map's "surjectivity onto the rational (p,p) classes is the Hodge conjecture"; `:365-366`
"C-2 itself is chart-Hodge (HC) ∧ fold supply — never a mere technical gate".

## 3. Established facts you must build on, not redo

* **F1 (reduction).** At one chart `(V, H, p)` the "acceptance target"
  `∀ α ∈ rationalHodgeSubspace, ∀ q : _ →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0`
  is **equivalent** to `ChartHodgeStatement V H p` (`research/glm/january-closure/W-A-acceptance-reduction.md`;
  the repo-typed Lean `GLMProposed/GLMJanAcceptance.lean` is written but its CI job failed on 4
  fixable errors — see `work/ci-logs/DIGEST.md`). Consequence: any construction that, for
  **arbitrary** smooth projective `X`, returns a genuine codimension-`p` cycle read by every
  detector `q` with `q α ≠ 0`, **is** the rational Hodge statement at `(X, p)`.
* **F2 (orbit ⇒ Hodge).** `exactHodge_of_one_GST_fold_orbit` and
  `finiteRationalCombination_of_one_GST_fold_orbit` (`GSTHodgeProofSpine.lean:22-26`): a cyclic
  certificate implies every Hodge class is a rational combination of genuine cycle classes. So
  `GSTHypothesis data` ⇒ the Hodge statement for `data`, and `GSTHypothesis` is never weaker.
* **F3 (one word is strictly stronger than a cycle per target).** Kernel-checked, CI green
  (`GLMSingleWord.lean`, run 52994871661 job `verify-glm-universal`): a ℚ-world where every
  basis target has an honest `(word, seed)` yet **no single word is cyclic** (`witness_not_cyclic`),
  and the Quanta-Flux push fails there (`witness_no_push`); the owner's Round-5 ruling word
  `quadricFoldOperator = LinearMap.smulRight f β` is cyclic only on fibres of rank ≤ 2.
* **F4 (degenerate record).** The zero cycle-class datum satisfies the spine laws
  (`zeroCycleClassSpine`, `GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`); the literal
  statement `∀ inp, GSTHypothesis (canonicalGenuineFamilyOf inp)` is therefore believed FALSE.
  Its Lean refutations `GLMProposed/GLMW52.lean`, `GLMW62.lean` are written but CI-red (digest).
* **F5.** Nothing in Mathlib v4.33.0-rc2 constructs G0-B, G0-C or G0-D (no Hodge theory, no
  Chow groups, no fundamental class). No module of the repo proves, for arbitrary `V`, any
  `∃ Z, H.cycleClass p Z = α` or `q (H.cycleClass p Z) ≠ 0` from free data.
* **F6.** DOT's latest reports (`gst-auto-runs/2027-01-01-0953-ist.md`, `-1023-ist.md`, `-1053-ist.md`)
  end with "Universal target acquisition still unproved"; their missing item is always "a real
  q-visible component bank on ARBITRARY ORIGINAL X".

## 4. Labels (use exactly these)

`PROVED-CI` (kernel-checked; cite run id and job) · `LEAN-UNCHECKED` (Lean written here, never
compiled) · `ABSTRACT-LEAN-UNCHECKED` (Mathlib-only formalisation of the abstract content of a
repo statement) · `REDUCED` (to a named statement, with the proof or a precise pointer) ·
`OBSTRUCTED` (a counterexample or witness, exhibited) · `HODGE-STRENGTH` (success of the task, on
arbitrary `X`, implies the chart Hodge statement; give the implication) · `OPEN`.

## 5. Report template (≤ 170 lines; write it even if partial)

```
# W<NN> — <task title>  (GLM session 037)
## Assignment
<one line: question; files>
## Answer in one sentence
<...>   Label: <label>
## Exact statements relied on (file:line, quoted)
## Result
<the mathematics: definitions, lemma/theorem statements, proofs or obstructions>
## Lean file (if any)
<path; list of theorems; label ABSTRACT-LEAN-UNCHECKED or LEAN-UNCHECKED>
## Places that supply the wanted cycle under another name
<file:line — what it actually supplies; or "none found">
## Slice audit (if a slice is assigned)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
## Repair notes (if a repair was assigned)
## What remains
<the exact surviving statement, with every quantifier>
```

## 6. CI (for your information; the coordinator runs it)

GLM workflow `glm-universal-gst.yml` on `glm53/universal-gst-word`: job `verify-glm-universal`
(green at `3be37040`), matrix `verify-glm-proposed-mathlib` (each Mathlib-only file elaborated by
`lake env lean`), matrix `verify-glm-proposed-repo` (each repo-typed target by `lake build`).
The job fails on any `error:` or `sorryAx` in the log. A skipped, cancelled or pending job is
never green.
