# A single word from coupled D-folds

## The problem

GLM's [single-word analysis](https://github.com/kyo-oo/HC-PROOF/blob/884663c7e7c97734f453dfab0f88484c40cd8bf9/GLMSingleWord.lean) proves that repeating one rank-one operator can reach at most two independent directions. The previous S growth proof in `GSTSPulseWord` protects the ordering of earlier pulses by requiring each new operator to respect that ordering. Here a new letter may change all earlier transitions.

The construction uses the owner's D-fold composition and DOT's shifted difference theorem `GSTPermanentDivision.S.Global.grid`. The fusion formula, residual choice and repetition bound below are Astra's proposed additions.

## Why the number of copies matters

Take a seed e₀. Let the first fold send x to (x₀+x₂)e₁ and the second send x to (x₀+x₁)e₂. With t copies of the second fold the first three outputs, including the seed, are

```
e₀,    e₁ + t e₂,    t e₁ + t e₂.
```

Their determinant is t(1−t). The two outputs after the seed coincide at t=1. At t=2 the determinant is −2. This calculation illustrates interference in the fold operations. It is an operator example with no claim of geometric realization.

## Incoming reads and the constant word

Write u₀ = z for the original seed class, uᵢ₊₁ = vᵢ for the output of letter i, and Bᵢ(x) = fᵢ(x)vᵢ. The incoming table of length m has entries fᵢ(uⱼ) for i,j < m. It tests the separate letters before a word exists.

For n letters define T = ∑ wᵢ Bᵢ. On any n+1 final reads q, write R(q,T) for the determinant of q on z,Tz,…,Tⁿz and D(q) for the determinant of q on u₀,…,uₙ. The Lean theorem `transfer` proves

```
R(q,T) = D(q) · (∏ wᵢ) · R(f,T).
```

On the right, R(f,T) uses only n rows and n iterates. The seed column and a row of zeros in the remaining columns give this factorization. There is no assumption that a later letter vanishes on any earlier output.

Suppose the first m incoming tables are nonsingular. Add letter m−1 to the partial word. The preceding factorization applied to the old word and the m incoming reads shows the test is live at zero new copies. DOT's finite difference bound shifted by one copy forces a live choice among 1 through 1+m(m−1)/2. Earlier multiplicities remain unchanged. The final word works for every final read simultaneously. The inverse coefficient matrix recovers each raw output from its first n+1 iterates.

## How S chooses the next fold

The growth construction starts at a nonzero seed and an empty word. Subtract a combination of the earlier outputs from the newest output to cancel every existing incoming read. The difference u remains nonzero because the newest output was fresh. A licensed rank-one action x ↦ g(x)b whose value at u leaves the current span supplies both a fresh output b and a new read g. The prior controls continue to work by correcting any last-coordinate error along u. The resulting incoming table stays nonsingular.

On the original chart, `recover_on_X` uses the repository's `licensed_join`. Every letter must already be a genuine realized correspondence word preserving the Hodge fiber. Its positive repetition and concatenation are legitimate operations in that same word type. The proof uses no assumption that the word type is closed under arbitrary compositions.

## What remains

For a finite-dimensional chart and a live native Hodge seed, `word_or_native_trap` either constructs a cyclic certificate with that seed or exhibits a nonzero native class and one detector that sees a Hodge direction while annihilating the native class and every licensed rank-one action on it. The latter conclusion concerns rank-one actions. More general words may still succeed.

The additional theorem `failure_split` assumes no cyclic word exists for that seed. Take the Hodge class α seen by the detector q. If α is outside the native range it already witnesses the missing source. Otherwise write α = cl(c) and let u = cl(b) be the trapped pivot. Choose a read r seeing u and put

```
g = (r − r(α) q / q(α)) / r(u).
```

Then g(u)=1 and g(α)=0. The cycle map x ↦ g(cl(x))c sends b to c. The cohomology map y ↦ g(y)α preserves the Hodge fiber. Both square to zero and commute with cl. Any realized word with this cohomology map would contradict the detector at u. In fact, for each word there is a codimension-p point at which its action disagrees with that map. The point may depend on the word. The two alternatives need not be exclusive.

## Why the obstruction survives changing an extension

[DOT's audit](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8272549180) identifies the freedom in `RealizesAmbientOnPoints`. A point-compatible word does not authenticate the canonical action on classes outside the native range. The positive construction takes every step inside that range.

For the negative result suppose a nonempty word W with operator A agrees with a proposed operator D on every point class. Pick one of its letters R. Give its geometry a second point-compatible operator R + (D−A). The signed pair of this letter and minus R contributes exactly zero to the native operator. Prepending the pair to W leaves its native operator unchanged and gives cohomology operator D. The Lean proof `point_adjust` uses this freedom solely to test agreement. For the empty word, agreement would make D zero on the native range by the atomic span theorem, contradicting D(cl(b)) = cl(c) ≠ 0. Thus `point_gap` detects a disagreement on an actual point regardless of any off-range choices.

The construction uses Lean's classical choice for existence. It gives a finite bound for the repetition search once the geometric letters and readings are available. It does not construct the canonical family, a live seed on every nonempty chart, or rule out every geometric obstruction. Universal GST still requires those obligations or a different direct construction.

## Reproduction

Run `lake build GSTSWordFusion` on the research branch. The module prints the axioms for the fusion, recovery and growth results.
