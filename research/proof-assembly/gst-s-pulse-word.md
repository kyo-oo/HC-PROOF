# Growing one genuine S word on the original chart

[Reverse division](gst-s-reverse-fold.md) constructs an operator pair.
The new construction goes in the other direction. Start with the
alphabet of actual finite closed correspondences. Build the pulses
from this alphabet and keep a single word that can reach them all.

## The request

Fix the original scheme, weight, cycle-class map and independent Hodge
fiber. The seed is an actual cycle a whose class lies in that fiber.
Set x(0) = cl(a). Write P(i) for the span of x(0) through x(i).

A word respects a prefix when, at every earlier link i, its read on
x(i) differs from some rational multiple of x(i+1) by a member of P(i).
This allows arbitrary feedback to earlier pulses. The word may kill
an earlier link. A live link means its read leaves P(i).

At the current end n, request a Hodge-preserving realized word B that
respects the earlier prefix and sends x(n) outside P(n). Let A be
the word keeping the earlier links live. Mix A + k B **before**
choosing the new pulse. Set x(n+1) to that mixture applied to x(n).

For a link where at least one read is live, two distinct bad weights
would put the difference of the two mixtures in P(i). Reserve
division then puts the B read in P(i) and subtraction puts the A
read there too. This contradicts liveness. Thus every such link
excludes at most one weight. The proof picks a natural weight above
all exclusions. Earlier links survive. At the new link the next
coefficient is exactly one. The actual list operation is append after
rescaling, as in GSTHodgeOrbitFrontier. No closure under composition
of correspondence letters is assumed.

## What the result gives DOT

* [GSTSPulseWord](../../GSTSPulseWord.lean) proves `one_word` for a
  prescribed order and `grow` when only the seed and step budget are
  given. `advance` forces each pulse into every invariant channel
  containing the seed.
* [GSTSOriginalWord](../../GSTSOriginalWord.lean) instantiates these
  laws with the full realized-word type. `grow_original` returns one
  RealizedCorrespondenceKrylovCertificate, a strictly growing sequence
  after the seed, and an actual native representative for each pulse.
  The native source proof uses the commuting square on that very word.
* At an early stop every allowed word preserving the earlier order
  sends the final pulse into its past. This tests one order. A change
  of order or seed can change the answer. A budget stop says only
  that the requested number of steps was reached. Neither exit
  identifies the past with the independent Hodge fiber.

Wolfram Language regression test using a seed in the first coordinate

```wolfram
Module[{a={{3,1,0},{1,0,0},{0,0,1}}, b={{0,1,0},{-1,0,1},{0,1,0}},
 x={1,0,0},w}, Table[w=a+k b;
 {k,MatrixRank[NestList[w.#&,x,2]],Det[NestList[w.#&,x,2]]},{k,0,4}]]
```

At weights 0, 1, 2, 3 and 4 the orbit ranks were 2, 1, 3, 3 and 3.
The unit mixture kills the first live request. The next weight keeps both.
This test concerns the mixing law only.
