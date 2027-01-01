# Success contract — Universal GST on the original X (GLM session 037, 2027-01-01)

Written per the MATHS → prove-that-shit chain (Phase 2). Every worker result in this session is
judged against this contract. The contract was frozen before any result was accepted.

## 1. The principal question (exact, owner Lean)

> Is there a term of `∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)`?
> Failing that, is there a term of `GSTHypothesis (canonicalGenuineFamilyOf inp)` for every record
> `inp` whose three fields G0-B, G0-C, G0-D are the genuine classical constructions, proved with
> axioms `[propext, Classical.choice, Quot.sound]` only?

Quantifier order of the target: `∀ V ∀ p ∃ (word, seed) ∀ α ∈ ClassicalHodgeFiber V (data V) p`.
The word and the seed are chosen before the Hodge classes of the fibre.

## 2. What counts as complete

* **Affirmative:** a kernel-checked Lean theorem with the conclusion of §1 and no hypothesis other
  than the record fields (and, for the second form, an explicit named hypothesis expressing that the
  fields are genuine). CI green on the exact commit; `#print axioms` shows only the three standard
  axioms.
* **Negative:** a kernel-checked Lean refutation of the first (literal) form — a record `inp₀` with
  `¬ GSTHypothesis (canonicalGenuineFamilyOf inp₀)`.

## 3. What does NOT count (recorded, never presented as closure)

* A construction of cycles on a *constructed* variety (quadric, double cover, product) instead of an
  arbitrary prescribed smooth projective `X`.
* A statement conditional on the chart Hodge statement `ChartHodgeStatement V H p` or on any
  equivalent (acceptance target, `canonical_live_chart_discharge`, `FinalPush`, a q-visible bank).
* A fixed or preselected bank of cycles; a bank whose columns are assumed to match.
* A reduction to another unproved statement of comparable strength.
* Finite computations, numerics, or paper arguments not formalised, when offered as proof.
* A target redefined as the image of a construction, or any renamed completeness premise.

## 4. Known position at freeze time (with evidence)

* The owner's ledger: `GSTCanonicalGenuineFamily.lean:246-248` (cycle-class surjectivity onto the
  rational `(p,p)` classes "is the Hodge conjecture") and `:365-366` ("C-2 itself is chart-Hodge
  (HC) ∧ fold supply — never a mere technical gate").
* The acceptance target at one chart is equivalent to the chart Hodge statement
  (`research/glm/january-closure/W-A-acceptance-reduction.md`; Lean repair pending, worker W37).
* `GSTHypothesis data` implies the Hodge statement for `data` (`GSTHodgeProofSpine.lean:22-26`) and
  is strictly stronger than "a cycle for each target" (`GLMSingleWord.lean`, CI green).
* The literal ∀-record form is refuted by the zero cycle-class record if that record satisfies the
  spine laws (`zeroCycleClassSpine`, `GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`);
  audit pending (worker W08).
* Mathlib v4.33.0-rc2 has no Hodge theory, Chow groups or fundamental class: G0-B, G0-C, G0-D have
  no constructor.

## 5. Selection verdict (prove-that-shit Phase 1)

The principal question is equivalent in strength to a major open statement (the rational Hodge
conjecture for arbitrary smooth projective complex varieties, plus three unformalised classical
theories). Verdict: **no-go for complete resolution; strongest attackable front follows.**

## 6. Strongest attackable front (what this session delivers)

1. A kernel-checked **debt ledger** of the target: exact equivalences, strict-strength witnesses,
   and the refutation or delimitation of the degenerate record.
2. For each of Boss's 40 construction tasks on the original X: the exact status —
   `HODGE-STRENGTH` (with the implication proved or pinned to an owner lemma), `OBSTRUCTED` (with a
   witness), `REDUCED` (to a named non-Hodge statement), or `PROVED` — with Lean where a statement
   is formalisable without the unformalised inputs (abstract, Mathlib-only form).
3. Repairs of the CI-red GLM modules, each green only on the commit that CI actually checked.
4. An audit of every module in the active proof cone (228 modules), one disjoint slice per worker.

## 7. Traps and edge cases

* A cycle for each target separately does not give one word before all targets.
* Rank-one words (`LinearMap.smulRight`) are cyclic only on fibres of rank ≤ 2.
* "Separation by a different pulse" is arithmetic, never geometric.
* Any statement of the form `q (cl Z) ≠ 0` obtained from an assumed `q (cl Z) ≠ 0` is circular.
* A skipped, cancelled or pending CI job is never green; an old green run never validates a new SHA.
