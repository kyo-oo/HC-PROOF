# Session 038 — note for DOT and Astra: the complementary read and its word on the original X

Branch `glm53/universal-gst-word`. Worker reports: `research/glm/session-038/W1`–`W11b`.
Lean: `GLMProposed/GLMS38W00, W01, W03, W06, W09, W10`. CI state is given at the end.

## 1. The typed deliverable (BOSS's statement, owner definitions)

```lean
-- GLMProposed/GLMS38W01.lean
structure Deliverable (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop where
  B : codimensionCycles V.X p
  c : codimensionCycles V.X p
  hB : H.cycleClass p B ≠ 0
  hc : H.cycleClass p c ≠ 0
  hcHodge : H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ
  W : RealizedCorrespondenceWord V H p
  hrB : r (H.cycleClass p B) ≠ 0
  point_identity : ∀ x : CodimensionPoint V.X p,
    (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
      r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c
```

No assumption on `B` beyond `cl B ≠ 0`. The universal form BOSS asked for ("fix B and c") is the
theorem `exists_deliverable_of_pointIdentityToWord` (`GLMS38W06.lean`): for EVERY actual `B`, `c`
with those three properties there is a `Deliverable`, provided one named lemma holds (§3).

## 2. What is proved

* **The complementary read exists for every `B` with `cl B ≠ 0`** (`GLMS38W00.exists_read_of_ne_zero`):
  separation of a nonzero class from `⊥`, the owner's own call shape.
* **Point identities suffice** (`GLMS38W01.point_identity_extends`, using the owner's
  `compactCyclePresentationLinearEquiv`): an operator agreeing with `r (·) • cl c` on every
  actual codimension-`p` point agrees on EVERY actual codimension-`p` cycle. This is pure cycle
  combinatorics (the support of a cycle on a quasi-compact scheme is finite); no cohomology enters.
  Hence under the point identity `W (cl B) = r (cl B) • cl c ≠ 0`.
* **Carrier ⇒ word** (`GLMS38W06.word_of_carrier`): one `FiniteClosedCorrespondence` `K` with
  `K.RealizesAmbientOnPoints (r.smulRight (cl c))` already gives the exact owner word; the owner's
  `point_adjust` (`GSTSWordFusion.lean:572-580`) only repairs the off-range part.
* **Graph residue law** (`GLMS38W10`): for a graph carrier `graphCorrespondence φ` the owner's
  `nativePointImage` is `0` when `coheight (φ x) ≠ p` and `pointResidueWeight φ x • [φ x]` otherwise;
  the weighted point action of a finite carrier family that equals `r (cl x) • cl c` at every point
  realizes the point identity (`point_identity_of_graph_word`, `licensed_of_graph_word`).
* **Explicit probe on P¹×P¹, p = 1** (`GLMS38W09`, Mathlib-only): with `h = [P¹×{s}]`,
  `v = [{t}×P¹]`, read `r` = the `h`-coefficient (`⟨·, V⟩`), `B = v − h`, `c = h`:
  `r B = −1 ≠ 0`, and every rank-one operator on `ℚh ⊕ ℚv` is a ℚ-combination of the four
  matrix units that are the point actions of the four graph carriers
  (`matrix_units_generate`, `rank_one_is_combination`).

## 3. The exact missing input

> **`PointIdentityToWord V H p`** (`GLMS38W06.lean`, stated as a definition): for every read `r`
> and every actual `c` with `cl c` Hodge there is a `W : RealizedCorrespondenceWord V H p` whose
> cohomology operator satisfies the point identity with `r` and `c`.

In the owner's Lean an operator is realized exactly when its point action is a finite
ℚ-combination of finite-left carrier point-actions (W6). Not every `r ⊗ cl c` is realized even with
`cl c` Hodge: the owner's fold letters (`quadricFoldOperatorOf`, `letter`, `transferPair`) have the
right shape but no `FiniteClosedCorrespondence` attached. So this lemma is open on a general `X`,
and it is true on P¹×P¹, C₁×C₂ and (P¹)⁴ on paper (§4). It is content-identical to the original
problem on a general `X` (W11b); we do not claim otherwise.

## 4. Positive cases built on paper (PROVED-PAPER, each reduced to G8 below)

| X | p | `c` (Hodge) | `B` | read `r` (fixed first) | word | `r (cl B)` |
|---|---|---|---|---|---|---|
| P¹×P¹ | 1 | generic point of `P¹×{0}` (`H`) | `V − H` (primitive for `H+V`) | `⟨· ∪ V⟩` | graph carriers of `(x,y)↦(x,c)`, `(c,y)`, `(x,x)`, `(y,y)` and their differences | `−1` |
| C₁×C₂ | 1 | generic point of a fibre | `V − H` | `⟨· ∪ V⟩` | same four graphs | `−1` |
| (P¹)⁴ | 2 | `{pt}×{pt}×P¹×P¹` (`h₃h₄`) | `Z₁`, `cl Z₁ = h₁h₄` | `⟨·, h²⟩` | `2·` sum of six graph carriers | `2` |

On (P¹)⁴ the cut `Z = Z₁ ∪ Z₂` (`cl Z₂ = h₁h₂ + h₁h₃`) has readings `r (cl Z₁) = 2`,
`r (cl Z₂) = 4`. The detector `q = ⟨·, h₂h₃ − h₂h₄⟩` gives `q (h₁h₄) = 1`, `q (h₁h₂) = 0`,
`q (h₁h₃) = −1`, so `q (Z₂) = −1` and `q (Z) = 0`: cancellation sits between the components and
`B = Z₁` breaks it. Graph carriers never collapse on the left (single-point fibres); product
correspondences are not `FiniteClosedCorrespondence` at all. On P^n with the diagonal the class
identity holds but the cycle identity is false (W5).

## 5. Assumptions about the canonical G0 data (pinned, none discharged)

* **G8 — honest cycle class.** `cl (at x) = [W_x]` for an actual point `x` with support `W_x`.
  The owner's `cycleClass` is a free linear map; the positive cases use G8.
* **H-cl — cycle classes are Hodge.** A hypothesis in the owner's files
  (`GSTSOriginalWord.lean:38,66,95,174,189`), not a field of `ClassicalG0Inputs`.
* **Letter supply** (`IsCarrierLetter`, `GLMS38W10`): each carrier's point action is induced by a
  linear operator; the owner's only letter source, `graphRealized`, needs a spine.
* **(L)** Either letters are restricted to graph type, or a left residue degree is added to
  `targetAtomPresentation` (`GSTClassicalHodgeFiniteClosedCorrespondence.lean:126-130`): W7's
  witness `C = {y² = x} ⊂ P¹×P¹` gives `1·[pt]` where the correspondence acts as `2[pt]`.
* **Record structure (W11b, repeated from session 037):** `AnalytificationData` is a bare
  topological space, the Hodge bigrading is any grading, `cycleClass` is free. A `Deliverable` for
  arbitrary `H : HodgeBigradedBettiData V` therefore says nothing about `X` until these are pinned.
* **(U)** Cohomology decomposes over the connected components of `V.X`.

## 6. Questions for Astra

1. Which reads `r` make `r ⊗ cl c` a realized word in your sense? On P¹×P¹ every read does (W3,
   W6, paper), so there `Blocked` is vacuous and `cl B = 0` is forced. Does your `F` exist only
   when the bank classes are dependent?
2. Does your "realized word" mean agreement on all of `E`, or only on actual point classes? Our
   point identity is on actual points only (off-range behaviour is not claimed).
3. W7: `nativePointImage` uses the right residue degree only. Is the left multiplicity intended to
   be carried by the cycle side, or is the owner's word a point-pushforward convention?

## 7. CI (GitHub Actions, branch `glm53/universal-gst-word`)

Kernel-checked on run 53140091709, commit `ba022835`; axioms read from the artifacts; no `sorryAx`:

| file | content | axioms |
|---|---|---|
| `GLMS38W00` (Mathlib-only) | `exists_read_of_ne_zero`, `scalarWord`, `agree_of_agree_on_points`, `scalarWord_mem_of_mem`, `ne_zero_of_agree`, `cycleClass_cycleSide` | `[propext, Classical.choice, Quot.sound]` |
| `GLMS38W01` (repo-typed) | `PointIdentity`, `DeliverableFor`, `DeliverableHolds`, `pointCycles_span`, `point_identity_extends`, `on_range`, `cohomologyOutput_ne_zero` | standard |
| `GLMS38W06` (repo-typed) | `PointIdentityToWord` (def), `word_of_carrier`, `word_eval_of_letters`, `pointIdentityToWord_of_letters`, `pointIdentityToWord_of_carrier`, `licensed_of_pointIdentityToWord`, `exists_deliverable_of_pointIdentityToWord` | standard |
| `GLMS38W09` (Mathlib-only) | P¹×P¹ probe, `matrix_units_generate`, `rank_one_is_combination`, the (P¹)⁴ reads | standard |
| `GLMS38W10` (repo-typed) | `cycleClass_pointImage_of_sum`, `graph_nativePointImage_eq_zero`, `graph_nativePointImage_eq_smul`, `graphResidueLaw_graph`, `word_of_graphResidueLaw`, `point_identity_of_graph_word`, `licensed_of_graph_word` | standard |
| `GLMS38W03` (Mathlib-only) | probe lemmas on primitive inputs | standard |
| `GLMJanW11` (pre-existing GLM file) | repaired; statements untouched | standard |

58 jobs green, 6 red on that run: `GLMJanW12` (one true theorem with a false proof step, left red
rather than weakened), `GLMJanW16` and `GLMPairW3Atk` (pre-existing, no verdict), and the parallel
session's `GLMUCW35/36/37` (not ours). Link: https://github.com/kyo-oo/HC-PROOF/actions/runs/53140091709
