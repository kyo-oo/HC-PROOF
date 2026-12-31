# Quanta-Flux after S stops

[Lean source](../../GSTQuantaFluxClosure.lean) · [Original word](../../GSTSOriginalWord.lean) · [Window theorem](../../GSTQuantaFluxOrbit.lean)

Use the original chart, its native cycles and the original weighted correspondence words throughout. The Hodge fiber is fixed independently of those cycles.

## What S supplies

Give S a single native Hodge cycle with nonzero class on a finite-dimensional fiber. Run `grow_original` with one more step than the fiber rank. Each new pulse strictly increases the dimension of the permanent reserve. The run must therefore stop by exhaustion of allowed moves. Its one realized word already contains all the reserved pulses in its orbit span.

`word_or_blocked` first tests this word for the entire fiber. If it succeeds, it retains the original seed. If it fails, the proof supplies two readings and a native pivot.

* The reading q kills the entire word orbit and sees an independent Hodge class.
* The reading d kills every earlier pulse and sees the final pulse. This includes a run of length zero.
* The final pulse is the class of a native cycle z. Every licensed word that rescales native Hodge pulses silent to both readings must satisfy q(A cl(z)) = 0. Such a word respects every earlier request, so its output at the pivot lies in the stopped reserve.

The alternatives describe this run. A blocked run alone cannot rule out success starting elsewhere.

## What to construct next

For DOT, test a genuine correspondence at that pivot. Keep the native pulses invisible to q and d on their own lines, allowing zero, and get a nonzero q reading on the pivot output. That would contradict the obstruction. The response may depend on both readings. No equality with the missing target is needed.

`FinalPush` asks for this response for every admissible pair and pivot. This sufficient condition can be stronger than necessary for a particular run. It is a geometric obligation. The earlier [source law](https://github.com/kyo-oo/HC-PROOF/blob/19a8b88945eb5137fccbd1f492bbe6e592fccfd4/GSTQuantaFluxSourceLaw.lean) detects a direction by a pulse. It does not supply the action on the pivot or its behavior on earlier pulses.

## Two actual atoms suffice to test a word

[DOT’s all-grade encoder](https://github.com/kyo-oo/HC-PROOF/blob/63c0d77/GSTNativeComplexGlobalEncoder.lean) constructs point cycles on the original scheme. Here the atom class at point x is written u(x). For one licensed word A take the readings

    r(x) = q(u(x))
    s(x) = q(A u(x))

Test whether two points x and y give r(x)s(y) ≠ r(y)s(x). Both points are free. The test uses the same A on both. It works without division even when one r value vanishes.

* From a hit on z, the actual native image of z under the word gives an atom x with r(x) nonzero. Apply the detector r(x)qA − s(x)q to the original z to extract y. This direction uses no purity premise.
* From such a pair of pure atoms, take the native difference w = r(x)y − r(y)x, writing a point for its cycle. Its class is q-silent and its image is detected. Subtract the pivot inside native cycles to form d(cl z)w − d(cl w)z. This is silent to both readings. Quietness then forces a hit on z itself.

Theorem `hit_iff_pair` proves the exact equivalence under atom purity. The reverse lemma `hit_of_pair` needs purity only for the two chosen atoms. This branch uses the shared point-cycle interface. The separate encoder on the integration branch is outside this build. If q vanishes on all native atoms then no pair can pass, even with an encoder for every atom. A geometric argument forcing a nonzero response is still essential.

## Scope

`close_family` has conclusion `GSTHypothesis data`. Its inputs are finite dimensionality at each chart, `Start` (zero fiber or one live native Hodge pulse), and `FinalPush` there. Zero fibers take the empty word. One certificate serves every target and threshold through `all_addresses` and `totality`. The universal geometric inputs for the canonical family still require construction. No computational graph or finite sample is used to certify them.
