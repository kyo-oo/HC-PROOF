# Dot continuation: exact parity compiler for auxiliary Fermat torsion lifts

Base: 152d86a976264b93c13828ba31daf78e5ce0a534.
Reconciles Dot's saved audit and proof pass (7 December 2026, no GitHub
push in its report) with the live distribution-lattice and source compiler.
The external geometric input on odd-prime standard distribution cycles
is Aoki's Theorem 2-1, as reported explicitly in Dot's saved
`gst-aoki-completion-two-prime-families.md`; the source proposition itself
has not been independently checked against that article in this turn.

## Exact parity shortcut, not tensor square-root extraction

At any degree d let E_d be the free signed residue group, R_d the
integral standard distribution lattice, and K_d=ker(F_d) the Hodge
imbalance kernel, in the notation of the live notes. We know

    2 K_d <= R_d,   K_d is saturated in E_d.

Let S_d be the integer span of all surface Hodge tuple imbalances.
Since S_d<=K_d, for ANY v in K_d the following equivalence holds:

    v in R_d+S_d  iff  v mod 2 in (R_d+S_d+2E_d)/2E_d.       (1)

The forward implication is immediate. In the reverse, lift the
mod-2 witness to an integer combination r+s of the listed actual
source generators. The difference v-r-s=2y lies in K_d. By saturation
y lies in K_d; hence 2y belongs to R_d. Therefore v=r+s+2y is an
INTEGER combination of the actual source vectors, with no division
in the geometric tensor-character assembly. This is valid for any
number of prime factors in d, not just the order-two torsion case.

For each pair p<q of distinct primes let d0=(4 if p=2 else p)*q.
Explicitly compute the minimal-conductor generator v of K_d0/R_d0
by the half-sum of the reduced pure relations, taking one representative
of each sign pair. Convert its integer vector into a Hodge tuple t
by signs, adding d0/2 only if required for even length. For a positive
integer k, the actual finite coordinate-power map from degree kd0
returns an algebraic representative on the original degree d0 if
the scaled tuple kt is algebraic upstairs. Apply (1) at kd0: the
whole search needs only independent GF(2) generators, and a single
surface can often suffice besides the standard distribution cycles.
This uses the branch's exact geometric concatenation and cancellation
and Dot's cited actual standard-cycle theorem, not only parity arithmetic.

## Executed result

The companion Python code tests all 41 pairs p<q<=35 with minimal
conductor d0<=300. It tries k in {1,2,3,4,5,6,8,9,10,12,15,18,24}
subject to kd0<=600, stopping when an exact certificate is found.
For each tested lift it spans all distribution masks and generates
the surface signatures exhaustively via compact packed integers.
The dictionary's hash is only an accelerator: every collision is
compared on the complete packed signature and all unequal signatures
are retained, so no unverified probabilistic equality is used.

Recovered the same seven prime pairs as Dot's report. The five
original-level surface witnesses and the two doubled-level ones
are certified by exact mod-2 membership, backed by (1).
In particular for p=3,q=11 and p=3,q=13 the compiler needs only
ONE non-distribution surface tuple at the doubled level:

| minimal d0 | auxiliary degree | single surface tuple |
|---:|---:|---|
| 33 | 66 | (4,22,65,41) |
| 39 | 78 | (4,5,76,71) |

The other selected masks are standard distribution tuples. The
original half-sum atom, the full list of selected generators, and
parity verification are emitted by the code. The correction term
2y is integrally in the distribution lattice by the already-proved
saturation theorem, so the single-surface statement concerns actual
geometric source generation, not an unproved square-root inference.
The formula does not assert that the exhibited parity combination
itself is the signed integer combination without that correction.

No lift was found for the remaining 34 pairs within this exact
finite menu. This rules out this particular distribution-plus-surface
source compiler at the examined auxiliary conductors, not other
algebraic cycle constructions or all larger conductors. Do not infer
any negative Hodge conjecture result or a bound on the universal GST
problem from this computation. The broader arbitrary-X advance is in
the separate split-binary geometric join and relative component frame.
