# Finite GST period-error return (2026-12-06)

The target remains `GSTHodgeProofSpine.GSTHypothesis` on the canonical
original-X family. This derivation does not replace the single word with
a many-word orbit or assert that a numerical source is algebraic.

## New finite saturation criterion

Fix weight p and a finite rational Hodge basis b indexed by I, of size n.
Let U be a subspace of the same Hodge fiber and take actual members z_i
of U. It is sufficient to have, for all i,j,

    |repr_b(b_i - z_i)_j| ≤ epsilon,     n epsilon < 1.

This permits each source to differ from its target in every coordinate;
no denominator cap on a rational cycle is required.

Proof: if x lies outside U, use the existing GST atomic-annihilator
separator ell vanishing on U and detecting x. Write
S = sum_j |ell(b_j)|. By the finite GST basis reconstruction identity,

    ell(b_i) = ell(b_i - z_i)
             = sum_j repr_b(b_i - z_i)_j ell(b_j).

Therefore |ell(b_i)| ≤ epsilon S. Summing over i gives
S ≤ n epsilon S, forcing S=0. The separator then vanishes on every
basis vector and hence on x, a contradiction. Thus U is the full fiber.

The strict bound is sharp: with z_i = b_i - (1/n) sum_j b_j, the
coordinate error is exactly 1/n but every column has coordinate sum
zero. The matrix I - J/n has rank n-1. At half the budget, I - J/(2n)
has determinant 1/2. The exact Wolfram companion checks n=2,...,8.

## Native and exact single-fold uses

1. Set U to the genuine algebraic Hodge subspace of the original X.
   Independently produced actual cycles Z_i with classes z_i meeting the
   finite bound imply every Hodge class has an original-X native cycle.
   The construction requires neither an individual exact match nor
   bounded denominators. It does still require the actual Z_i.
2. Set U to the span of the hodgeOrbit of a fixed realized word and
   native seed C. Finite combinations of actual orbit outputs meeting the
   same bound imply exactly C.IsKrylovCyclic. Applying this at each
   (X,p) yields the unchanged GST hypothesis and then the pre-existing
   modus ponens. Native source span alone does not imply that the word
   is cyclic.

The source approximation criterion is a finite, quantitative version of
the previous cardinal-topological closure route, not a proof of universal
native-source existence. A source construction must certify the actual
original-X cycle class coordinates, rather than surrogate GST coordinates.
In particular, approximate finite signals wholly inside a missing-channel
annihilator cannot pass the strict budget.

## Tried original-X birth routes

- Graded incidence atlas: its degree law and canonical square are valid
  but its full-rank atlas is an independent input. Increasing cardinality
  of indices cannot manufacture a new component class.
- Target-coupled virtual K0: the exact sum of squares produces a positive
  period if some independently existing geometric source detects the
  target. If all those periods vanish, the sum remains zero.
- Controlled-excess splitting: the local ideal identity does not supply
  globally glued native components or a nonzero canonical period.
- Existing connected-curvature birth: the nonzero edge lifts a seed
  through the genuine native/Betti square, but the square for the
  all-X mixing map has not been constructed by the local wave identities.

The finite error-return theorem relaxes the required output of a native
geometric construction; it does not discharge the universal geometric
input. No axiom or hypothesis was renamed or weakened.

## Residual-dimension upgrade

Let W be any already reached subspace of U. Work in the quotient H/W
with residual dimension r. The same theorem applied to the images
q(z_i) in q(U) proves q(U)=H/W when their coordinate errors are
bounded by epsilon and r epsilon < 1. For any x in H select y in U
with q(y)=q(x); then x-y belongs to W, hence x belongs to U.

This upgrade means that existing ambient directions do not consume
the error budget. For the previous Weil case, if the ambient direction
is already reached, only the two-dimensional exceptional quotient
needs a frame. It is not necessary to solve all directions again.
The quotient must be of the genuine original-X fiber; the actual orbit
membership of the z_i is still required for the strict GST target.
