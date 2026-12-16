# Fixed-source stabilization cannot repair the split-Weil cancellation sign

Base a7a77e72b78c7cd061e8f2da5cf95d7bfebece46.
This is a bounded test of the symplectic source route, not a
premise in any of the CM/Fermat results. Checked sources:

- OpenAI withdrawal notice, Algebraicity of Weil classes on
  split abelian eightfolds, and the archived PDF at
  adc7f1241b42e322a6451854ab7e4b4c146bf78a, especially
  subsections 3.1--3.4 and the proof of Proposition 3.1:
  https://github.com/openai/math/blob/main/preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/README.md
- Y. Lekili and N. Sheridan, Rigidity, flexibility, and a sign
  error, arXiv:2610.30976, on the sign convention and the
  distinguished even-degree crossing.

## 1. The signed count does not depend on a local rewriting of a disk

Let f:L^n->M^(2n) be an oriented self-transverse Lagrangian
immersion from a closed even-dimensional oriented manifold.
Orient M by omega^n, and orient the normal bundle by the
tangent-then-normal convention. The standard self-intersection
formula is

    [f(L)] . [f(L)]
        = (-1)^(n(n-1)/2) chi(L) + 2 I(f).             (1)

Indeed a transverse normal perturbation counts the zeros of
the normal section plus both ordered branches at every double
point. For even n the two orders have the same sign. The
Lagrangian identification by a compatible J between TL and
the normal bundle has orientation sign (-1)^(n(n-1)/2):
the tangent-then-normal frame differs from the symplectic
interleaved frame by that sign. This proves the normal Euler
term and (1).

In particular for n=8 the sign is positive. Replacing an
oriented disk by another disk in the same relative homology
class, matching the outside collar, changes neither chi(L)
nor the pushed fundamental class. Thus it cannot change
the total I. Reversing the orientation of the *whole*
source also preserves it, since both double-point branch
orientations are reversed. Neither operation repairs an
individual sign in a count.

Applied to the archived exact domain and radial ball:
a forward and a reverse trace glued together with the
stated matching collars and then filled by the radial
disk must have net signed contribution zero, provided
there are no other crossings and the source is still a
disk. This follows by applying (1) after gluing to the
same exterior. If a convention assigns two equal
nonzero signs in that situation, at least one assertion
about orientation, boundary data, extra intersections
or the source disk fails.

## 2. What changing Euler characteristic does and does not do

The original framed construction adds copies of S^4 x S^4
to increase chi(L) by 2 while keeping the target homology
class. Equation (1) then decreases I by one per copy.
Adding S^1 x S^7 instead decreases chi by 2 and increases
I by one. These changes can tune the initial total,
but they change the source topology. The subsequent
cancellation and radial refill in the archived proof
explicitly keep that new source topology and homology.

The withdrawal identifies the reverse trace's needed
sign as -1 instead of +1. Hence for the archived choice
I(f_1)=-m<0, the proposed insertion reaches -2m and
does not satisfy the zero-count hypothesis of the exact
cancellation theorem. Choosing a different initial
Euler characteristic so that I>0 would permit the
scalar equation I-m=0 before refill, but it does not
give the stated conclusion of all negative double
points after refill with that same source topology
and class. By (1) the result after such refill still
has I>0. A new topology-changing surgery or a different
unobstructed geometric input must do more than cancel
the integer at the intermediate noncompact stage.

## 3. Product stabilization by a circle has its own parity test

For a graded self-transverse immersion, take its product
with an embedded circle in a separate symplectic surface.
Near a given original double point the product has a
clean intersection circle. In the local cotangent model,
a small exact graph perturbation by functions on the
two circle sheets resolves it into the critical points
of their difference. The new relative degrees are a
common shift of the Morse indices: this is the
standard graded graph index in that model. Any
nonconstant Morse function on a circle has at least
one index-zero and one index-one point. Therefore this
particular local product perturbation cannot make all
crossings odd, irrespective of the common shift.
Changing the overall grading does not alter relative
parities. Also a contractible extra circle gives zero
in the target Kunneth homology, so it cannot carry the
required nonzero degree-normalized return by itself.

This does not exclude nonlocal perturbations, different
smooth topology, or a bounding-cochain construction.
It shows that neither changing the sign of the initial
Euler budget nor the elementary product perturbation
supplies the missing graded geometric source. No claim
of correcting the withdrawn proof is made.
