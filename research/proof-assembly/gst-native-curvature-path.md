# The owner's all-N curvature path, with one native fold

Baseline 74494bf21993b7e313aa1597fb8cb8a9da673540. Primary input is the
owner's GST wave, CM commutator and N-cohomology channel arithmetic.
No external Hodge-algebraicity theorem is used in this derivation.

## 1. Start at the original N-hole operator

`GSTHodgeWaveAllNHoleReadout.holeReadout_intertwines` identifies the
quotient of the actual 12-cell U+J+M wave in every hole: its readout
is null minus maximum, and its spectral coefficient in hole i is
lambda_i=2+channelShift(s,i). Here channelShift(s,i)=10*channel(s,i)
and addresses are injective by `channelShift_injective`.
`GSTAllNConnectedCurvatureBirth.quotientCurvature_exact` proves
that the owner's commutator with coefficientNeighbor has entries

    C_ij=(lambda_i-lambda_j)*adjacentWeight(i,j).

No 12-point seed or fixed-size geometric model is needed. Order the
n=s.holes holes by their original index. For i=0,...,n-2 set

g_i=lambda_(i+1)-lambda_i. All g_i are nonzero for an actual NShape.
Writing e_i for the coefficient unit, and suppressing nonexistent
endpoint terms, the exact quotient curvature gives

    C e_i = g_i e_(i+1) - g_(i-1) e_(i-1).                   (1)

Indeed the sum for column i has only j=i-1 or i+1 nonzero, with
opposite signed differences. No spectral projector is required.

## 2. New all-N exact pure-curvature Krylov law

Let n>=1. By induction, C^k e_0 has zero coordinates above k and
its coordinate k for 0<=k<n equals the product of g_0,...,g_(k-1).
The base case is e_0. In the induction step the only way to reach
k+1 from the support 0,...,k is the forward edge from k, and the
coefficient is g_k times the previous leading coordinate. This
proves the exact determinant, including sign in the natural order:

    det[e_0,C e_0,...,C^(n-1)e_0]
        = product_(i=0)^(n-2) g_i^(n-1-i) != 0.            (2)

For n=1 the product is empty, equal to 1. In particular for consecutive
addresses the determinant is 10^(n(n-1)/2), for EVERY n, without
requiring the original twelve-cell Krylov determinant or a uniform
seed across all channels. The endpoint seed alone is sufficient.

This is a hand proof with an independent exact integer check in
`gst-native-curvature-path-check.py`. It is an all-N GST statement,
not a statement about a chosen Hodge datum or geometric rank.

## 3. New explicit native source recurrence

Use the same original-X cycle-class map cl:A->B from the owner, where
B is the actual rational Hodge fiber and A is the actual native cycle
module. Suppose a realized word has native operator N and Hodge action
T. Write v_0=0, v_(i+1)=the actual Hodge channel e_i, and g(0)=0,
g(i+1)=g_i. The geometric task is to realize (1) as these exact
relations for T on the actual fiber. Let Z_0 be one actual seed with
cl(Z_0)=e_0. Define Z_(-1)=0 and

    Z_(i+1)=(N Z_i + g_(i-1) Z_(i-1))/g_i.                (3)

Then cl(Z_(i+1))=e_(i+1) because cl N=T cl and (1) gives the
forward edge after the backward term cancels. This is a constructive
formula for the actual native source in each channel, without choosing
any later native source, target inverse, or geometric spectral projector.
It works with a general nonzero list of gaps and all finite n.

The new Lean module `GSTNativeCurvaturePath` proves the recurrence
with its exact cycle-class identity, and proves the orbit-span assertion
using `GSTTriangularNativeOrbit`. `GSTHodgeNativeCurvaturePath` attaches
it to the original RealizedCorrespondenceKrylovCertificate and returns
the exact unchanged weight clause of NativeGSTSingleFoldOrbitLaw.
Zero-dimensional Hodge fibers use the current zero-word construction.
The recurrence is checked by the isolated diagnostic lane; the strict
adapter is checked by the triangular-orbit lane. See CI at this commit.

## 4. What the active construction must do on arbitrary original X

For every live weight, realize just ONE finite-left native word with
these or more general triangular pivots, selecting a first actual seed.
If the owner proposes separate actual fold and neighbor correspondences,
verify the commutator itself has a realization as a finite rational word
in the original correspondence type; reduced-fiber composition cannot
be silently equated with length-weighted convolution.
Alternatively construct the single required curvature word directly.

This does not require an actual basis of native cycles at the start.
The Hodge channels are only coordinates in the prescribed genuine fiber;
(3) is their actual cycle constructor after the geometric match. In the
absence of that geometric match an information-space equality is not an
actual source on X; a full-rank readout or any number of extra abstract
worlds does not fill this input. The source-existence construction must
still produce at least one new original-X primitive component whenever
there is one outside the reached span. The universal hypothesis has not
been discharged by (1)-(3).

## 5. New native pivot fusion: use multiple locally born words, not one prebuilt curvature

The original connected-curvature chain lets the native edge operator vary
with its channel. The exact GST target, however, wants one rational word.
A direct bridge needs no composition in the strict correspondence category.
Let v_0,...,v_r be an ordered spanning list, let F_k be the span of
v_0,...,v_k, and let S be a rational subspace of the already-realized
strict Hodge word span. Suppose each admissible operator is triangular:

    T v_k lies in F_(k+1) for all T in S and k<r.              (4)

For each k, different independently constructed actual words may be used;
require only that some T_k in S sends v_k outside F_k. No one T_k need
be cyclic. The set B_k={T in S : T v_k in F_k} is a proper rational
linear subspace. The existing finite hyperplane avoidance from owner
`GSTClassicalHodgeCoordinatewiseSeedAssembly` implies that finitely many
proper B_k cannot cover S. Choose T outside their union. Equation (4)
then gives a nonzero triangular pivot at every k, so the existing native
triangular elimination proves cyclicity. All T in S are already in the
strict word span: the existing exact rational-sum compiler returns the
word on original X without treating composition as a strict letter.

Thus one can construct the native edges independently, while the fusion
law returns the single fixed GST word required by the actual hypothesis.
The one initial seed is unchanged. `simultaneous_native_pivots` and
`weight_of_native_pivot_fusion` formalize these two steps.

As a special case, on the original all-N channels, D=diag(lambda_i) and
A=coefficientNeighbor both respect the ordered prefix. The rational sum
D+tA (t nonzero) has forward pivot t (not spectral gap). Its native
recurrence is Z_(i+1)=(N Z_i-lambda_i Z_i-t Z_(i-1))/t when both D and A
are realized strict words on actual X. This route needs NO realization
of the product DA, AD or their difference. The curvature construction of
sections 1--3 is still available if the actual curvature word itself can
be built. The missing universal original-X construction is the actual
edge visibility (and filtration condition), not the fusion equation.

## 6. Source-existence return without bounded denominators

The owner's separator law (`GSTClassicalHodgeAtomicAnnihilator`) also
improves the direct native source attempt, independently of the above
operator folds. Fix one actual finite rational Betti basis b_1,...,b_n
and a prescribed rational class alpha on X. Let U be the canonical
cycle-class image. If arbitrarily close ACTUAL rational cycles on the
same X exist, no bound on their denominators, degrees, or number of
components is necessary for exact return.

Indeed if alpha is outside U, the owner's rational separator supplies
ell with ell|_U=0 and ell(alpha)!=0. Put S=sum_j |ell(b_j)|, and define
a positive rational threshold epsilon=|ell(alpha)|/(S+1). For an actual
source class z with all coordinates of alpha-z bounded by epsilon,

    |ell(alpha)| = |ell(alpha-z)| <= epsilon*S
               < epsilon*(S+1) = |ell(alpha)|,

a contradiction. Therefore alpha is in U, which means an actual
rational cycle has class alpha. This replaces the earlier quantized
lattice return's bounded-denominator condition by arbitrary accuracy
on the original X. It does not assert that the approximants exist or
turn approximate analytic currents, worldtrace values, or varying
fiber signals into actual algebraic cycles. The required new geometric
construction is now allowed arbitrary degree and denominators, so long
as its canonical period error can be made arbitrarily small on X.

The precise Lean declarations are `mem_of_arbitrarily_close_native_sources`
and `actual_native_source_of_arbitrary_approximation` in
GSTHodgeOrbitFrontier.lean. They use the existing native separator, not
an additional geometric axiom.
