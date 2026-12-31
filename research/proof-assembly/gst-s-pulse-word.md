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

## Mixed-grade source trace

[DOT's singular wave bank](https://github.com/kyo-oo/HC-PROOF/commit/bf6b929)
requires moving from a branch of codimension one to an original point
of codimension two. [GSTNativeSingularWaveBank](../../GSTNativeSingularWaveBank.lean)
allows arbitrary source and target grades on actual schemes. The source
can be singular. Its image grade is tested before a point is deposited.
At equal grades the map agrees with the existing projective point transport.

For each live target address choose one lift and pay the inverse of
its nonzero residue weight. Linear extension gives returnMixed. Its
trace preserves each live coefficient and vanishes on every other
address. Thus a finite packet lands exactly when each point of its
support has such a lift. On a compact target this tests an existing
cycle using its actual coefficients. With compact source as well,
native_range gives the exact range of the native cycle map.

Theorem branch_difference explains a constraint on the phase construction.
After division, two branches over the same point have the same trace.
Their difference buys no additional direction. To extend the original
support, find lifts over new original points. For the universal target,
one still needs the independent class read and a proof that these
genuine supports reach all required classes.

## Removing the pulse order from the word test

[DOT's order counterexample](https://github.com/kyo-oo/HC-PROOF/commit/05b600a)
has three channels. With first seed e1, A sends e1 to e2, and B sends
both e1 and e2 to e3. Other reads vanish. Committing to e2 first
forces B out of the admissible mixtures. The word A+B instead visits
e1, e2+e3, e3. In Wolfram the ten nonnegative mixtures i A+j B for
i+j at most three gave nonzero determinants exactly at (1,1), (1,2)
and (2,1), with values 1, 2 and 4.

[GSTSPulseGlobalMax](../../GSTSPulseGlobalMax.lean) removes that choice
of order. Freeze a seed z and r independent-side probes. Test the
determinant of their reads on z, Az, through the first r ticks.
Theorem global_test proves that the entire rational span of an operator
bank gives a nonzero result exactly when some list of at most
0+1+...+(r−1) members does so. Each occurrence has coefficient one.
Repetitions are allowed. For a finite bank these are finitely many
tests. For an infinite bank only the length is bounded.

The proof uses the pulse difference f(x+a)−f(x). Each difference
lowers the budget by one. A read of tick j costs j differences,
so a determinant term costs the sum of the tick indices. If all short
lists read zero, induction annihilates the difference along each bank
letter throughout the rational span. Subtract the value at zero
from an arbitrary difference. This too vanishes on all shorter lists.
Induction now makes the original read additive on the span, where
rational linearity forces it to vanish. This proves the finite test
without assuming that the order chosen by grow is globally optimal.

For a bank of licensed correspondences, a successful list means append
the actual words with repetitions. No composite outside the word type
is introduced. Failure is specific to the supplied bank, seed and
probes. The test does not assert that there exists a successful bank
on every original scheme.

## Same-chart payment of the original boundary

[DOT's local point charge](https://github.com/kyo-oo/HC-PROOF/commit/54dda74)
requires a payer on the original scheme. A global address on a different
chart may have a nonzero boundary even when its local birth is zero.
Here the payer is always a genuine native cycle of the same weight.

[GSTSLocalRepair](../../GSTSLocalRepair.lean) uses a new itinerary. Take
every native cycle whose class vanishes as a possible payment address.
Let G sum such payments. Run permanent division on BG, testing each
of the actual finite boundary readings. For the returned L, set

    P a = a − G L B a.

The reverse run gives L BG L = L, so P is idempotent. Every class is
preserved. Two cycles of the same class give exactly the same remaining
boundary BP. This follows because their difference is itself a valid
payment address. In particular BP vanishes exactly on classes with
a closed representative on this chart. This is a measured residual
even when full payment fails.

[GSTSLocalChart](../../GSTSLocalChart.lean) keeps the given measurement
on PermanentSigma. It evaluates it only on encode k of the original
native cycles. Every correction therefore comes from the current chart.
For DOT's paired cuts the difference of the through and avoiding cycles
has zero class and pays one point charge. When those two receipts hold
for every probe, the same P closes the entire finite boundary. The
proof does not manufacture the geometric cuts or identify a proposed
differential form with the independently fixed cycle class.

## Returning to the original orbit law

Theorem global_cyclic specializes the search at the dimension of the
independent Hodge fiber. It applies the repository's period readout
to the fixed word, reconstructs every vector using its finite native
orbit, and returns a certificate with IsKrylovCyclic. This requires a
nonzero read in the operator span. The global bound reduces that read
to a finite test on a finite bank. The bound by itself cannot guarantee
a successful read for every genuine scheme and every weight.

## Searching the native seed as well

[Joint search](../../GSTSJointSearch.lean) uses a second, independent
difference budget. With the word fixed, every tick is linear in the
native seed, so a determinant on r probes costs r differences in that
seed. First shorten the native sum to at most r bank entries. Keeping
this seed, shorten the word to at most r(r-1)/2 entries. Repetition
is permitted in both lists. The search ranges over the actual cycle
carrier before applying the class map. Theorem joint_certificate uses
the same shortened seed in the final certificate. Whether a full
read exists on a given chart remains a geometric question.

## Spending the exact budgets

[DOT's latest audit](https://github.com/kyo-oo/HC-PROOF/commit/9f4db26)
suggested restricting the search to the top layer. The proof in
[GSTSExactSearch](../../GSTSExactSearch.lean) uses the earlier S grid
instead of a new interpolation input. For a homogeneous read of degree n
take a successful short list. In positive degree it has length k > 0.
Fix one of its entries a. Translate every bank entry b to b-a and test
the function x ↦ f(x+n a). Every short list of these differences lifts
to a list of length exactly n by filling the unused slots with a.

If all full lists fail, the original grid proof kills that translated
function on the entire difference span. Evaluate at (n/k) times the
short sum minus n a. Homogeneity now contradicts the successful short
read. At degree zero the empty list suffices. Apply this first to the
seed and then the operator. Theorem exact_joint removes every smaller
size from both searches. Each sum ignores the ordering of its entries.

## Testing the actual boundary at every tick

[GSTSPhysicalWord](../../GSTSPhysicalWord.lean) adds the physical test
to the actual correspondence list. Each bank operator must have a word
preserving both the Hodge fiber and the kernel of B on native cycles.
Appending those lists adds both actions. Thus the finite search returns
one fixed word whose native orbit is closed at every step, starting
from the exact-length sum of closed native seeds. No postprocessing map
is inserted between the geometric ticks.

The degree control in degree_obstruction is independent of the search.
If a measured charge is already a functional of the class, a nonzero
reading survives every class-preserving repair. This separates DOT's
movable probe payments from a degree charge. The physical search
requires admissible entries and a nonzero period read on their spans.
It does not certify those geometric inputs on every original scheme.

## DOT handoff on mixed measurements and dated births

[DOT's December 30 notes](https://github.com/kyo-oo/HC-PROOF/commit/59c219e)
give two distinct checks on a proposed source bank.

[Incidence payment](../../GSTSIncidencePayment.lean) reads actual
codimension primes by equality and point incidence by specialization.
A prime contributes its coefficient once at each probe on its closure.
This is a support reading. It does not compute local intersection lengths.

Write the desired readings as (u,v). First spend the prime payments with
coefficients u to obtain a. The second bank spends v minus the observed
point reading of a. This cancels arbitrary contamination from the first
bank. The second bank must leave the protected prime rows unchanged.
If the physical reading is M applied to these two rows plus a fixed
class charge L, the exact debt test is −L(cl a) ∈ range M. The proof
gives a correcting cycle on the original scheme, using only its own
encoded packet. To apply this to a cut family one must verify its
class-zero differences, measured rows and the factorization of B.
Duplicate prime and point probes cannot be treated as independent rows.

[Permanent prefix](../../GSTSPermanentPrefix.lean) runs the original
division on pairs of a date and an admitted source from that date.
The finite set U of surviving addresses gives a single prefix ending
at its latest date. Every later source is replayed by that prefix.
A miss at x produces one live residual probe annihilating the readings
of all sources at all dates. The proof uses a run over the whole bank.
It supplies no online stopping test or bound on the last date from
the number of probes alone. No recurrence or assumption of a new
birth at each step is needed for this existence result.

The accompanying join, split Gram and rational cutoff files come
from DOT's integration commits 6f22461, 7c3f5ce and 6a3a31f.
The join phase identifier and the free-index list proof were adjusted
after the first CI run. The join equations alone do not construct
the cycle-class comparison on the projective image.

## Counting the join before projecting its graph

[Ordinary Fermat fiber](../../GSTNativeFermatFiber.lean) takes the
target in homogeneous coordinates with S = x₁ᵈ + x₂ᵈ ≠ 0. On t=s=1
pick r with rᵈ = 1/S. Every d-th root of unity w gives a normalized
source pair by multiplying the first block by rw and the second by
rw divided by the join phase. The first block recovers rw since at
least one coordinate is nonzero. Conversely, any common scale a
mapping such a pair to this target satisfies aᵈ = 1/S, so w = a/r.
This counts the entire normalized fiber, including all six preimages
for d=6. The overlap equation also holds at the exceptional parameter
r=0. Properness, the exceptional cohomology and the pushforward of
the fundamental class require additional geometric work.
