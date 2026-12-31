# GST source existence and the finite-line fold

**Universal status — open.** The target is `GSTHodgeProofSpine.GSTHypothesis (canonicalGenuineFamilyOf inp)` for the actual geometric data. It asks for a realized correspondence word with a native seed and cyclic orbit in every world and weight. The implication to the existence of native cycle preimages is one-way without further operator data.

These changes start at [ded3493](https://github.com/kyo-oo/HC-PROOF/commit/ded34934bebe77465211c96f8dd44721aa745bd8) on `integration/gst-hodge-proof-spine`. All mathematical inputs below are from HC-PROOF and its pinned Lean dependencies.

## An existence argument with one moving scalar

The [owner’s cardinal descent](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_owner_aleph1_Chow_specialization_originalX_source_birth_20261111.tex) asks for the *same flat target* on uncountably many other fibers. The new result lets each rational charge choose a different family. Only that scalar read has to move consistently. A fixed profile needs infinitely many distinct fibers. There is no requirement that even one other fiber realizes the prescribed vector.

Let A be the native cycles, H the independently specified rational target, and cl the native class map. For a rational linear charge f on H, fix allowed families through X with the following data.

* A profile p records the denominator, the two effective degrees and the connected component of the relative cycle-pair space. There are countably many profiles.
* The component has points over finitely many fibers or over every fiber. Its scalar read is constant. At the distinguished fiber, a point t gives an actual cycle a(t) on X and the read equals f(cl(a(t))).
* These are explicit family laws. In the repository's smooth projective curve setting, properness gives the finite-or-all image. A flat dual section gives a constant pairing with the locally constant cycle read on the component. The Lean result proves the algebra and quantifiers given these laws. It does not construct relative Chow spaces or a flat dual section on demand.

Fix the allowed families for each charge before choosing the target x. Let R be the rational span **in A** of original-fiber cycles from components meeting infinitely many fibers of these families. The new theorem `scalar_packet_or_sparse_charge` proves the following alternative.

1. There is a finite rational packet a in R with cl(a) = x.
2. One rational charge f with f(x) ≠ 0 has only finitely many responsive fibers in each profile of every allowed family for f. Each such family has at most countably many responsive fibers in total.

**Proof.** If x escapes cl(R), the separating read used in `GSTRelativeGramTrace` supplies f vanishing on cl(R) with f(x) ≠ 0. Fix any allowed family for this f. An infinite profile reaches the chosen original fiber. Its original point gives a generator of R. Its scalar read must therefore be zero, and constancy makes it zero throughout that component. Thus every responsive fiber comes from a finite profile. Take the countable union. This proof chooses f before the family and before the component.

**How this yields a source.** For each f with f(x) ≠ 0, it suffices to find a single profile responding on infinitely many distinct fibers in one allowed family for f. Alternatively, exhibit uncountably many responsive fibers without a fixed profile. Either rules out case 2. Different charges can use completely different cycles and base curves. The finite packet then lies on X itself.

**Check on the owner's two rulings.** On the repository’s P¹ × P¹ example let the ruling classes be u and v. Use separate copies of the constant family for the two rulings. For x = 3u − 2v every detecting charge must see at least one of u and v. Its corresponding constant profile responds on the whole base. Neither selected profile has class x. The packet is three times the first ruling minus twice the second. This check uses the already constructed ruling cycles.

**Where the universal proof stops.** The laws do not manufacture a nonzero response to an arbitrary separating charge. For example, take cl(t) = (t,0) over the rationals and x = (0,1). Projection onto coordinate two vanishes on every original cycle. Every family satisfying the scalar laws has zero read on every infinite profile for this projection. This abstract example tests the inference only. It says nothing against the genuine geometric hypothesis. Arbitrary cardinal repetitions, returning words, and sums of existing native classes still pair to zero with such a charge.

A further quantifier check is included in `G0QuantifierTest.lean`. The input record allows retaining the analytification and bigrading while erasing the cycle map. The repository's `zeroCycleClassSpine` still supplies the native principal-cut operator and the required squares. On projective zero-space the degree-zero Hodge fiber has a nonzero fundamental class. The erased map misses it. Thus a proof based solely on the fields of *every* `ClassicalG0Inputs` record cannot work. The genuine fundamental-class map is essential. This separate diagnostic is source-only and is excluded from the proof imports.

## The finite-line calculation

The count from `GSTAmbientSubspaceSource` works one step above the projective point. For a homogeneous prime Q, every degree-zero component of an element of Q belongs to Q. A nonzero constant would be a unit. Hence Q lies in the irrelevant ideal J. Relevance makes this strict. Projection onto degree zero identifies J with the ideal generated by the variables, and J is prime. In n variables the repository's height bound gives height(J) ≤ n, so height(Q) < n.

For two variables an intermediate prime 0 < I < Q would force height(Q) ≥ 2. This is impossible. The argument allows an arbitrary prime I, handles Q = 0, and uses no classification of linear forms or shear equivalences.

The chain in the submitted code is

`point_height_lt → line_prime_pair → projectiveLinePrimePair → blockPairLetter_fold_supply_of_primePair → lineOne_fold_supply → lineOne_fold_supply_allM → lineOne_liveCapacityChart`.

The one-component case uses the existing zero fold. Combining with the weight-zero result supplies `line_capacity_rows` for this world. This is the original span of single realized letters. No pairwise composition or source-completeness input was added. The proof of the prime-pair input was checked separately. The downstream 506-module line integration is unverified.

## Verification record

* Local commits are `63fe27b62ee07755e5106f0973e24c36c91948c7` for the finite-line work and `fe7abd9ccf08f695dcfc9df02c2115677bd295fb` for the charge theorem. These identifiers refer to the original local work. This record makes no GitHub CI claim.
* Lean 4.33.0-rc2 and Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` checked `GSTProjectivePrimeBound.lean`, the isolated exact gate, and `GSTCardinalChargeDescent.lean`. The printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The archive includes the raw successful reports.
* The local integration attempt stopped at the missing compiled dependency `GSTBlockPairLetterFiberRows.olean`. The complete Proof Spine build was not verified. There is no universal axiom report.
* The import check and inventory regeneration passed with 1,389 modules. The combined patch applied to an independent index at the base and reproduced the final tree `bcb2374cb89dee191004074ea19831e22a597980`.

## Reproduction

From the research branch, run the following checks.

```sh
python3 scripts/gst-proof/import-map.py
python3 scripts/gst-proof/import-map.py --format inventory > generated.md
git diff --no-index research/proof-assembly/module-inventory.md generated.md
lake build GSTProjectivePrimeBound GSTCardinalChargeDescent
lake build GSTLineOneSupplyDischarge
```

`ExactGate.lean` isolates the two definitions copied verbatim from the base and the exact application from the integration module. It is a test file, never an import of the production module. The full build still has to compile the actual correspondence dependencies. The earlier [Proof Spine run](https://github.com/kyo-oo/HC-PROOF/actions/runs/50848812381) failed with exit 143. It predates these local commits.
