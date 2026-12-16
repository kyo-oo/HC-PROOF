# Exact polarized Atiyah obstruction rank for an exceptional Weil source

Base 0be5b98612709cfe9fba03590ee3f9c53c0a01fb. This audits the
trace-free unobstructed source criterion in
gst-determinantal-source-deformation.md against the original
exceptional Weil detector. It isolates a first-order obstruction
that every such bundle source must meet on the full polarized
deformation space.

## 1. Period derivative on a Weil direction

Let A be a polarized complex abelian variety of dimension 2m,
m>=2, with action of an imaginary quadratic K of signature
(m,m), such that the Rosati involution is complex conjugation
on K. Write H^1(A,C)=F direct_sum Fbar where F=H^(1,0).
The polarization identifies Fbar with F^*. The K-eigenvalue
decomposition is

    F=U direct_sum V,   dim U=dim V=m,
    H^1_sigma=U direct_sum V^*,
    H^1_barsigma=V direct_sum U^*.

The middle Weil space W_K=exterior_K^(2m) H^1(A,Q) is a
two-dimensional rational space. Over C it is spanned by

    w_U=vol_U wedge vol_(V^*),   w_V=vol_V wedge vol_(U^*).

Each is of type (m,m). The full polarized infinitesimal
deformation space of the abelian variety is Sym^2 F^*:
a form mu corresponds to the infinitesimal motion of the
Lagrangian subspace F in the fixed polarized H^1. View it
as a symmetric map F->F^*. The type-lowering derivative
on exterior powers is the derivation that sends x in F
to mu(x) and kills F^*. The overall sign convention on this
operator does not affect its kernel or rank.

Write mu as diagonal symmetric blocks A_U:U->U^* and
A_V:V->V^* and the two transposed off-diagonal blocks.
On w_U, replacing a U factor by the V^* part vanishes
because vol_(V^*) already uses every V^* direction.
Replacing a U factor by A_U(u) gives a sum in

    exterior^(m-1) U tensor (U^* wedge exterior^m V^*).

In bases, the coefficient of the monomial with u_i omitted
and u_j^* inserted is +/- (A_U)_(j,i). These monomials
are independent. Thus the derivative on w_U kills exactly
the missing A_U block. The corresponding formula for w_V
detects exactly A_V in

    exterior^(m-1) V tensor (V^* wedge exterior^m U^*).

The two images are independent because m>=2, so the
holomorphic wedges lie in disjoint summands of
exterior^(m-1)(U direct_sum V). A nonzero rational Weil
class w has both coefficients nonzero after extending to C
(the two lines are exchanged by complex conjugation). Thus

    ker(D_w : Sym^2 F^* -> H^(m-1,m+1))
      = U^* tensor V^*,
    rank D_w = 2 binomial(m+1,2) = m(m+1).          (1)

The kernel is the tangent space of polarized deformations
preserving the K-action: exactly the off-diagonal blocks
send the holomorphic sigma-eigenspace into the
antiholomorphic sigma-eigenspace, and similarly for the
other embedding. This is an equality of the first-order
kernels, not an assertion of global equality of Hodge loci.
For m=1 the two derivative images can coincide, so this
boundary case is excluded. The polarization power h^m
has zero derivative on the full polarized deformation
space by construction.

## 2. The lower bound on the bundle obstruction space

Let B be an actual algebraic vector bundle on A with
determinant extending on the full polarized local family.
For example, this condition holds if NS(A)_Q=Qh: the
determinant differs from a rational multiple of the
polarization by a finite-choice root and a Picard-zero
line. An appropriate local choice extends in the smooth
relative Picard group. One may instead assume explicitly
that a determinant extension has been chosen.

Assume

    ch_m(B) = lambda h^m + w,    w in W_K(Q), w!=0. (2)

On a (very general) Weil fourfold with middle rational Hodge
space Qh^2 + W_K, an actual bundle detector with nonzero
period against a Weil class necessarily satisfies (2): the
polarization-square term pairs zero with the primitive
Weil direction, and ch_2=c_1^2/2-c_2. The statement in
higher dimension requires (2) as a hypothesis when there
are additional Hodge directions.

For every polarized infinitesimal Kodaira--Spencer class
kappa the fixed-determinant obstruction is

    o_B(kappa) = kappa contraction At(B)
                in H^2(End_0 B).

This is trace free because its scalar trace is precisely the
obstruction of the extending determinant line. The
first-order derivative of ch_m factors as

    kappa -> o_B(kappa)
          -> trace(o_B(kappa) At(B)^(m-1))/(m-1)!.

The factorization is the Atiyah-class Chern-character
identity and the derivation rule (the m trace terms
are equal by cyclicity), as in gst-k0-deformation-source.md.
The output is the variation in H^(m-1,m+1), with the
standard identification H^(m+1)(Omega^(m-1)).
By (1),(2), the rank of the composite is m(m+1).
Therefore

    dim_C H^2(End_0 B) >= m(m+1),                       (3)
    fiberwise rank(o_B) >= m(m+1).

Every such source-bundle has at least six trace-free
obstruction directions on the full polarized base in the
fourfold case. Ample twisting preserves End_0 B and changes
ch_m only by multiples of h and lower Chern terms; in the
codimension-two rank-one Neron--Severi case those terms
are polarization multiples. It does not evade this bound.
For higher-dimensional specializations the twisted
bundle is covered by (3) whenever it still satisfies (2).

Proof status: a first-order theorem for actual bundles
under the stated hypotheses. It leaves open the construction
of a detecting bundle on an arbitrary X. It also leaves
open all-order lifting along the Weil locus when a source
exists. The result rules out the previously sufficient
vanishing H^2(End_0 B)=0 as a universal way to transport
exceptional-Weil detectors on the full polarized base.
