# GST complementary-radix original graph and shifted block fusion

Base: 0d79900fc0090afcca5ae3dd42159f5c8d998a14 (previous Coprime Wave Fusion, GitHub CI #211 green).

Two independent checked modules, `GSTProductRadixGraphOrbit.lean` and `GSTShiftedBlockWave.lean`, with 16 theorem declarations. The original GST statement is untouched. The local Lean checks use the pinned toolchain and Mathlib. The standard axiom receipts contain only propext, Classical.choice, and Quot.sound.

## A genuine geometric family: all finite products of complex projective spaces

Let X = product of P^{n_i}, i=0,...,r-1, with any finite r, and let p be a nonnegative codimension. Put B = 2 + max_i n_i (B=2 for an empty list). Let I_p consist of all a=(a_i) with 0<=a_i<=n_i and sum a_i=p. For p above dimension this is empty and the Hodge fiber is zero.

For each a in I_p, let Z_a be the product of fixed coordinate linear subspaces of dimensions n_i-a_i. On the genuine complex product the standard projective-space cohomology calculation and Kunneth formula give a rational basis e_a=[Z_a] of degree 2p, all of Hodge type (p,p). These are explicit algebraic subvarieties, not prescribed target preimages. Set Z_0=sum_a Z_a.

For each i choose integer d_i=2^(B^i). The homogeneous coordinate-power map

    F_i([x_0:...:x_{n_i}])=[x_0^{d_i}:...:x_{n_i}^{d_i}]

is a well-defined morphism because its coordinate polynomials have equal degree and no common projective zero. On standard affine charts the coordinate rings extend by adjoining roots of the monic equations t_j^{d_i}-y_j=0; hence it is finite. On the chosen coordinate P^{n_i-a_i} its generic degree is d_i^{n_i-a_i}, by independent roots of the nonzero affine coordinates in characteristic zero. Thus the product F=product_i F_i maps Z_a to itself and has generic degree product_i d_i^(n_i-a_i) on Z_a. Proper cycle pushforward gives

    F_* Z_a = mu_a Z_a,
    mu_a = product_i d_i^(n_i-a_i) = 2^(sum_i (n_i-a_i) B^i).

The graph of F is a closed immersion into X x X with left projection an isomorphism (one-point fibers), so it avoids the reduced-left-fiber ramification issue of a transpose correspondence. Proper pushforward cycle-class naturality is precisely the independent geometric input used by `RealizedFiniteClosedCorrespondence.graphRealized` in `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean` and the forward graph lane. Since all e_a are Hodge and span H^{2p}, the pushforward preserves the Hodge fiber.

The radix digits n_i-a_i are all less than B. Equality of exponents forces equality of every digit and hence a=b. Therefore mu_a are pairwise distinct. By the explicit polynomial

    P_a(t) = product_{b != a} (t-mu_b)/(mu_a-mu_b)

we obtain P_a(F_*) cl(Z_0)=e_a. Native polynomial return gives cl(P_a(F_*^native) Z_0)=e_a. Thus the orbit of ONE native seed under ONE genuine forward graph spans the entire rational Hodge space, and each prescribed alpha=sum_a c_a e_a is represented by

    Z_alpha = sum_a c_a P_a(F_*^native) Z_0.

The empty/zero-dimensional weight is handled by the empty seed and zero vector space. For nonempty weights the proof requires no new source assumption: every seed atom is the coordinate product cycle constructed above. It establishes the single-fold geometric statement on this family by the displayed mathematical derivation, using standard projective-space cohomology, Kunneth, and cycle-class naturality. The NEW LEAN module checks the radix arithmetic, polynomial extraction and native orbit algebra, NOT a new canonical scheme/analytic Betti construction or the global genuine-family G0 gate. In particular it is not claimed as a CI-checked `GSTHypothesis` theorem over all varieties.

Example: P^2 x P^2, p=2, B=4, d=(2,16). For a=(2,0),(1,1),(0,2) the forward eigenvalues are respectively 256,32,4. The single seed is the sum of the three coordinate products. The primitive class (1,-1,1) in the usual h_1^2,h_1 h_2,h_2^2 order has native source (P_1-P_2+P_3)(F_*^native) Z_0. This is not the user’s universal arbitrary-X primitive source theorem; the family is explicitly restricted.

## New arbitrary-block separation law

Suppose one original fold T has finite nonzero annihilators f_i on block seeds v_i. There may be repeated roots, irreducible factors of arbitrary degree, and collisions between the f_i. Suppose a second actual fold S acts as scalar lambda_i on the whole cyclic block W_T(v_i), with distinct rational lambda_i. Set U=T+t S.

Translation g_i(x)=f_i(x-t lambda_i) annihilates v_i under U, because U-t lambda_i I restricts to T on that block. The wave spans are equal: W_U(v_i)=W_T(v_i). Both inclusions follow by stability and the equations U=T+t lambda_i I, T=U-t lambda_i I on that block.

In an algebraic closure, a common root of g_i and g_j would give a root u of f_i and root v of f_j satisfying

    t = (v-u)/(lambda_i-lambda_j).

There are finitely many roots and pairs. The embedded rational field is infinite, so some rational t avoids all these forbidden values. The resulting g_i are pairwise coprime over Q. This proof is formalized in Lean via AlgebraicClosure, finite root sets and Euclidean gcd; no diagonalizability assertion is used.

If v_i sum to the class of one actual native seed Z, and N,R are native lifts of T,S, respectively, with exact class compatibility, let Q=N+t R. Then cl(Qw)=U cl(w). Bezout extraction recovers each v_i as a genuine cycle class, even when none of the individual sources were supplied. The fused wave contains the join of all original block wave spaces. When this join is the whole Hodge fiber, Q and Z meet the exact single-fold orbit condition. If each v_i separately comes from an actual cycle, the summed native seed works as well.

This is a genuine extension of joint-character one-dimensional separation: nonsemisimple and irreducible multi-dimensional blocks are permitted. The exact remaining geometric questions on general X are native mixed-source detection, access to enough genuine block dynamics, and access to a distinct scalar grading fold where collisions occur. Nothing here assumes an unknown class to be native merely because it is rational or is stored in Sigma.

## Registry and checks

`GSTProductRadixGraphOrbit` and `GSTShiftedBlockWave` are registered in the main spine Lake library. The inventory is generated from the tracked/proposed files without loose drafts. Local checks: `lake env lean GSTProductRadixGraphOrbit.lean`, `lake env lean GSTShiftedBlockWave.lean`. The geometric derivation above is separate from the formal abstract checks; no statement of all-X universality is changed.
