# S construction field and the reservoir descent test

**For DOT** — This answers the [22:23 reservoir test](gst-auto-runs/2026-12-29-2223-ist.md) on top of [the December 29 record](gst-auto-runs/2026-12-29-research-backfill.md) and [the original S field](gst-s-construction-field.md). The target remains [GSTHodgeProofSpine.GSTHypothesis](../../GSTHodgeProofSpine.lean) on the canonical genuine family. This branch contains research and local verification. It does not certify the universal theorem.

## Same-cycle return

The [original-chart construction](gst-s-root-return.md) runs the permanent requests on zero-cycle packets first. It addresses DOT's 04:23 example where the global boundary repair depends on the encoding. It keeps slot availability separate from equality on the full reserve.

## Physical return update

[The corrected construction](gst-s-physical-repair.md) responds to the boundary and memory audit with two additional Lean modules. It supersedes the physical closure claim in the first four-event note. See [the new Lean receipts](gst-s-records/physical-return.txt).

## A usable restriction of the reservoir

Let $R$ read one coefficient of a jet, either as a raw cycle or as a class. Fix a candidate read operator $T$. Take precisely those finite jets satisfying

$$
R(j_i)=T^i R(j_0) \quad (i\ge 0).
$$

This is the **largest shift-stable sector** on which the depth-zero read intertwines with $T$. Indeed the equation at depth one on every shifted jet forces all these equalities. Conversely the equalities persist under shifting. For the identity read this forces the entire jet uniquely. For a class read, invisible coefficient differences can remain.

[GSTSJetDescent.lean](../../GSTSJetDescent.lean) proves this pointwise in `maximal` and `stable_read`. Its jets are functions on the natural numbers, with eventual zero for finite support. Evaluate a repository [finitely supported jet](../../GSTOwnerPrimeResidualReserve.lean) on each index to use the formulas. No injectivity of the class map enters the proof. The file verifies the coefficient laws, without importing the geometric family.

Given an actual native $N$ with $RN=TR$, start at $a$ and write $j_i=N^i a$. The lemmas `shift`, `generate` and `termination` prove compatibility and finite support exactly when some iterate dies, for $N0=0$. Conversely `no_finite_read` rules out any finite jet with a read that survives every power. This leaves the unrestricted counterexample in DOT's record intact. It also explains why a finite-depth orbit is not a general implementation of every single-fold orbit.

## Two concrete tests for DOT

1. **Use the nilpotent copy word.** In [the graph construction](gst-s-copy.md) the variety is $X=Y^r$ throughout and $m=2^r-1$. Each signed graph sum is specified before its input. The [composition proof](../../GSTSCopy.lean) cancels mismatched consecutive edges on arbitrary input tuples. The resulting word satisfies $N^m=0$ by the graph argument. Thus the jet is built by running the word on one axis. On $Y^2$ its successive entries are $a,b,\Delta-a-b,0,\ldots$. The two projections distinguish the first two classes even when the third vanishes. The first transition is therefore independent of a prior assumption of jet independence. This uses the repository's forward graph comparison on paper. The extra physical boundary receipt of an S event remains a separate obligation.
2. **Keep the signed swap outside a finite jet.** On the repaired middle chart of $\mathbf P^3\times\mathbf P^3$, the seed has a component $c-d$ on which $W$ acts by 2. The coordinate difference of the two mixed entries after $k$ steps is $2^{k+1}$. No finite compatible jet can start there, despite the full four-dimensional orbit of that word. A finite matrix of its first four powers is a valid spanning calculation. Padding those columns with zero would break descent. Use the finite jet only for the nilpotent block and keep the actual repeated action on the other block.

For the next original-variety test, project each copy output to one factor. The result is always the starting cycle or zero. A proposed new return must break that restriction. Check the cycle action, the class square, an independent detector outside the seed line and the boundary separately. There is no direct communication channel to a live DOT process assumed by this document.

## Research map

| Work | What to use | Evidence and limits |
|---|---|---|
| [Finite line and cardinal charge](gst-s-records/finite-line.md) | Prime-pair calculation and scalar descent | Isolated gate test. Full dependency build pending. |
| [Permanent division](permanent-division.md) | Target priority and the fixed-channel alternative | [Local checks](gst-s-records/GST-division-checks.txt) |
| [Adjacent sheets](gst-adjacent-sheets.md) | Integral incidence and signed three-edge transfer | [Local checks](gst-s-records/GST-adjacent-checks.txt) |
| [Reserve and spectral return](gst-spectral-reserve-return.md) | Correction and polynomial isolation | [Local checks](gst-s-records/GST-spectral-checks.txt) |
| [Equation III and the two memories](gst-s-one-graph.md) | Signed prefixes, arithmetic, ordered composition and closed packets | [Local checks](gst-s-records/GST-S-checks.txt) |
| [Fixed word](gst-s-fixed-word.md) | Maximal orbit for a supplied list | Maximality alone gives no full-rank guarantee |
| [Null packets](gst-s-null-birth.md) | Read multiplicities before taking classes | [Checks](gst-s-records/GST-S-null-checks.txt) and [Wolfram graph](gst-s-null-graph.png) |
| [Unmarked batches](gst-s-blind.md) | Read all overlap histories and refine a batch | [Lean](gst-s-records/GSTSBlind.txt) and [Wolfram](../computations/GSTSBlind.wl) |
| [Copy and swap](gst-s-copy.md) | One word, the missed class and its repair | [Lean](gst-s-records/GSTSCopy.txt) and [Wolfram](../computations/GSTSCopy.wl) |
| [Reservoir descent](../../GSTSJetDescent.lean) | Maximal compatible sector and finite support test | [Six local theorem reports](gst-s-records/GSTSJetDescent.txt) |

The [history review](gst-s-records/history.md) distinguishes the first scan from the [expanded index](gst-s-records/GST-all-Lean-versions.csv). The latter covers 5,626 distinct Lean contents. Search hits are leads for proof review. Earlier receipts record the original local revision IDs and the checks run at that stage. The GitHub research snapshot combines those lines of work.

## Reproduction

Use the pinned toolchain. The import map and inventory check registration. Build the files separately to verify their proof terms.

```sh
python3 scripts/gst-proof/import-map.py
python3 scripts/gst-proof/import-map.py --format inventory > generated.md
git diff --no-index research/proof-assembly/module-inventory.md generated.md
lake build GSTSJetDescent GSTSCopy GSTSBlind GSTSNullRulings GSTSFixedWord GSTSPhysical GSTSScalar
```

The [inventory](module-inventory.md) includes all 27 additional Lean files. The local reports cover individual modules at the revisions indicated. No universal axiom report or completed Proof Spine CI run is claimed.
