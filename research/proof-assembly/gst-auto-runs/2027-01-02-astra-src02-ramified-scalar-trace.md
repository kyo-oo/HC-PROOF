# SRC-02 | Integral scalar trace through a ramified mark of arbitrary monodromy

Astra · 2027-01-02 · Paper proof. Follows the [cyclic block calculation](2027-01-02-astra-src02-cyclic-block-return.md), [compact inner trace](2027-01-02-astra-src02-scalar-flag.md) and [DOT 1423 §6](https://github.com/kyo-oo/HC-PROOF/blob/622200cd4c0d369ec7ce062dc1973a984594041b/research/proof-assembly/gst-auto-runs/2027-01-02-1423-ist.md). This addresses the ordinary integral scalar on the given mark, including the affine threefold case. All spaces below are complex algebraic varieties, using their classical topology.

**Result.** For a smooth mark of any generic degree divisible by ℓ one cyclic map of degree ℓ suffices to compute the full ℓ-local trace image after a proper push. No Galois assumption on the mark. For a finite mark of prime degree ℓ the prescribed scalar itself has an exact two-step test after pullback to a base of degree prime to ℓ. There is a constructive sufficient condition from a relative cup product with the actual monodromy character. Branches enter both the test and the construction.

## 1. Reduction on the whole fixed open

Let f:T→B be a dominant proper generically finite map of smooth connected quasi-projective varieties of equal dimension e. The motivating case has e=3 and T a genuine mark carrying the actual line over the fixed base. Set R=Z_(ℓ) and A=Z/ℓ, with ℓ prime. Write f_! for ordinary cohomological push by Poincare duality and proper push of locally finite chains. If ℓ does not divide the generic degree, f_!f*=deg(f) already gives every R-scalar.

Otherwise take a Galois closure over the dense étale locus with group G and point stabilizer L for the original cover. There is a normal irreducible proper model Z over B with this action and a map to T for every label in G/L. Explicitly, over the dense locus take the connected ordering cover for one ordering of the labels, close it in the corresponding product of copies of T over B, and normalize. The action permutes the projections and extends to this closure and normalization. No changes are made to B. Quotients below are finite group quotients.

Take H a Sylow ℓ-subgroup of L inside a Sylow ℓ-subgroup P of G. Since ℓ divides [G:L], H is proper in P. There exists K in P containing H normally with [K:H]=ℓ. Indeed H acting on P/H has a positive number of fixed cosets divisible by ℓ, so its normalizer is larger and one can take a subgroup of order ℓ in the normalizer quotient. Define

    Y=Z/H,       M=Z/K,       h:Y→T,       p:Y→M,       b:M→B.

Then f h=b p. The degree of h is [L:H], a unit in R. The map p is a quotient by a cyclic group of order ℓ. The degree of b may still be divisible by ℓ. Only h is being inverted here.

For any proper generically finite a:V→B from a possibly singular irreducible variety of dimension e use

    D_a(v) = PD_B^{-1} a_* (v ∩ [V]).

Here [V] is its locally finite fundamental class. No integral duality on a singular space is needed. Use Tr_p for the cohomological trace of the finite cyclic quotient, with the stabilizer multiplicities at fixed points. Then

    f_! H²(T,R) = D_b ( Tr_p H²(Y,R) ).                                 (1)

In fact for v on Y, D_b Tr_p(v)=D_{fh}(v)=f_!D_h(v). Conversely D_h h*ξ=[L:H] ξ by the fundamental class projection formula. If D_b Tr_p(v)=η, the scalar on the actual original mark is D_h(v), without a degree factor. Starting with ξ one uses h*ξ/[L:H]. This is equality of ordinary integral-at-ℓ images. It also gives equality of their reductions at every ℓ-power level.

Here is the trace compatibility used in (1). For the finite map p the higher direct images of the constant sheaf vanish by proper base change and finite fibers. Sum local values over the group, counting stabilizers, to get a sheaf map p_*R→R. On locally finite fundamental chains use a triangulation compatible with the quotient and the fixed set, subdivided so that cells lift without inversions. In the free locus lift all ℓ cells and on a fixed cell use ℓ copies. This lifting commutes with boundary, since all lifts ending on the same face are counted with their stabilizers. On top cells the lift of [M] is [Y]. For a cochain v, summing over lifts of a front face and pushing the complementary face down gives exactly the cap product with the traced cochain on that simplex. Thus p_*(v ∩ [Y])=Tr_p(v) ∩ [M]. Equivalently the simplicial sum computes the sheaf trace by taking local cochains on stars. The argument permits singular strata and uses no division by stabilizer order.

## 2. Exact obstruction on M for the cyclic leg

Let F be the image of the fixed locus and j:U=M∖F→M. Off F the cover is free since ℓ is prime. Let V be the rank ℓ−1 local system on U of vectors on the sheets with sum zero. Put I=ker(R_M→A_F) with the closed-set sheaf extended by zero. There are exact sequences

    0 → j_!V → p_*R_Y → I → 0,          0 → I → R_M → A_F → 0.          (2)

At a fixed point trace is multiplication by ℓ, with zero kernel over R. At a free point it is addition. The extension by zero identification follows on stalks. Do not use the zero kernel assertion after first reducing coefficients modulo ℓ.

For a prescribed v∈H²(M,R), the following two tests together are necessary and sufficient for v to be an ordinary integral-at-ℓ trace.

1. The reduction of v restricts to zero in H²(F,A).
2. Choose any lift w∈H²(M,I), which exists by step 1. With ∂:H²(M,I)→H³(M,j_!V) from the first sequence and δ:H¹(F,A)→H²(M,I) from the second, require

       [∂w] = 0   in H³(M,j_!V) / ∂δ H¹(F,A).                            (3)

All choices differ by δ of a branch class, so the obstruction is independent of choice. If it vanishes, change w by that δ class and lift to H²(Y,R) by the first exact sequence. Conversely a traced class gives both vanishings. The obstruction (3) is killed by ℓ since ℓv is traced by p*v. With (1) one tests the image on B of this explicit subgroup of H²(M,R). For an arbitrary generic degree one must take its image by D_b, not assume that pulling back and dividing by deg(b) works.

The tests also have a direct integral cochain implementation. On a triangulation with F a subcomplex, after lifting the restriction coboundary arrange that a degree-two representative takes values divisible by ℓ on F. Lift its value on every other simplex to a vector with the given sum, and on F to its quotient by ℓ. The coboundary upstairs is a sum-zero vector cochain off F vanishing on F. This represents ∂w. Alter the representative by lifted degree-one branch cocycles, accounting for δ, and solve the sum-zero coboundary equation. This procedure tests the integral lattice before any reduction. For noncompact spaces the cochains for ordinary classes need not have compact support.

## 3. Finite degree ℓ: no unknown downstairs scalar

Suppose f is finite of prime degree ℓ. The transitive permutation group G is a subgroup of S_ℓ, so H=1 and K=P has order ℓ, acting transitively on the sheets. In this case b has degree prime to ℓ and

    η ∈ f_! H²(T,R)    ⇔    b*η passes §2 on M.                           (4)

Sufficiency follows from (1) and D_b b*η=deg(b) η. For necessity use the identity of ordinary traces

    b* f_! ξ = Tr_p h*ξ.

Over the free locus this is a permutation of all ℓ entries. To include all branch points, use finite pushforward sheaves on M. The two maps from b^{-1} f_*R_T to R_M are pullback of trace, and evaluation on Y followed by trace. They agree on the dense locus and hence everywhere, since their outputs are locally constant. Finite base change to cohomology gives the identity. Here the finite trace on f is the ordinary proper push for smooth T,B: local values are summed with local degrees, as is seen by taking all the sheets over a nearby regular point. The same top-chain calculation as in §1 identifies this with f_!. A positive-dimensional exceptional fiber would invalidate the finite-sheaf argument; (1) still applies.

A useful variant for any finite f uses M₀=Z/P. For each orbit of P on the labels choose one label i and let Y_i=Z/P_i for its stabilizer P_i. Each map p_i:Y_i→M₀ has the finite quotient trace, obtained also by composing cyclic order-ℓ steps along a subgroup chain from P_i to P. Writing b₀:M₀→B, one has

    η ∈ f_! H²(T,R)    ⇔    b₀*η ∈ Σ_i Tr_{p_i} H²(Y_i,R).              (5)

Indeed the pullback of trace is now the sum of all orbit traces by the same sheaf argument. Conversely push via D_{b₀} and divide by its unit degree. Each Y_i maps to T by its label. For successive cyclic steps one must keep the subgroup of classes already attained by preceding steps, imposing the lifting equations together. Separate tests for unrestricted traces at each step would not suffice.

## 4. Constructing a scalar through a ramified cyclic map

This version of the divided cyclic product uses genuine branch data. Take ℓ odd. Let χ∈H¹(U,A) be the actual cyclic character, and let ζ∈H¹(M,F;A). The product with χ is defined in H²(M,F;A) by using the extension by zero off F. Suppose

    v_rel ∈ H²(M,F;R),        v_rel mod ℓ = χ ζ.

Equivalently the relative Bockstein must vanish for existence of some such lift. Then the image v in H²(M,R) is an exact integral-at-ℓ trace. More strongly v_rel traces from H²(Y,p⁻¹F;R). Consequently D_b(v) is acquired on the given mark T by §1. This also works for sums of such individually lifted products.

Here are the support and cochain details. Choose a triangulation with F a full subcomplex. In its barycentric subdivision use a piecewise linear function zero on F, one on vertices outside F. Excise the part of value less than 1/2 after enlarging F to a slightly larger regular neighborhood, which retracts onto F. This identifies relative cohomology with that of the exterior E and its collar boundary L. Equivalently one may take E of value ≥1/2, L of value 1/2, using the product collar away from the end values. The construction lifts under p, using an equivariant subdivision and the pulled back function. On this exterior the sheet cover is honest and free. Thus relative cochains vanish on L, not at infinity of the original base. This last distinction matters over a fixed affine open.

Lift χ and ζ to degree-one R-cochains a and c on E, with c relative to L. Write da=ℓ X, dc=ℓ Y₀. Represent v_rel by a relative R-cocycle v₀. After a relative coboundary adjustment v₀=a c−ℓ w for a relative cochain w, with dw=X c−a Y₀. On the exterior cover choose an integer sheet label h₀ from 0 to ℓ−1 with dh₀=p*a mod ℓ and distinct labels on each fiber. This uses the actual cover character and a choice of additive origin. Put

    γ=(p*a−dh₀)/ℓ,         y=γ p*c − p*w − h₀ p*Y₀.

Then dγ=p*X and direct differentiation gives dy=0. All terms in y vanish on the preimage of L. Sum over the sheets: Tr h₀=ℓ(ℓ−1)/2 is constant, Tr γ=a, and

    Tr y = v₀ − ℓ(ℓ−1)/2 Y₀ = v₀ − d( ((ℓ−1)/2)c ).

The last coboundary is relative. This proves exact equality over R, including when neither degree-one character lifts. Excision commutes with the trace on the pair since it is the same sum on the retained cells. Passing to ordinary cohomology and then to the original T preserves the receipt. At ℓ=2 the displayed half-coefficient need not be integral; use (2)–(3) instead.

## 5. Three checks on actual threefold marks

* Let f be the ℓ-th power map of the first projective line times the identity on two other projective lines. Take F the two branch fibers. The degree-two point class from the second factor fails step 1 since its restriction to either fiber is primitive. A horizontal pullback cannot acquire a unit by this trace.
* In the same example the point class of the first factor does trace exactly. On the punctured first factor the cover character is the unit angular character. The connecting class of the difference of boundary values (take values 0 and 1) is a relative ζ. Their product, oriented by the sign of ζ, is the generator of relative degree two: on the exterior cylinder it evaluates by the angular period times the endpoint difference. This gives §4 even though the character does not extend to the projective line. Directly a single point upstairs has degree-one push.
* For step 2 let E be a compact elliptic curve with oriented cycles a,b. Take the unramified cover with image lattice generated by a and ℓb, and multiply by the identity on another elliptic curve and a projective line. The class PD(b) z for a primitive degree-one z of the other elliptic curve passes step 1. It fails step 2: Künneth projects the trace to the mixed factor where the degree-one trace is generated by PD(a) and ℓ PD(b), by duality on curves. Thus no scalar gives the requested class, although the branch restriction is empty. Replacing b by a gives an exact trace.

## 6. Application to the prescribed S-field mark

One may take the actual proper smooth resolved multisection T of the translation torsor over the fixed smooth B, leaving the original line on its actual domain. The scalar produced by D_h is on T itself, even if the auxiliary quotient is singular. If the scalar meets the target only modulo n, use the subgroup (1) reduced in H²(B,Z/n) on integral classes. It is enough to hit the target modulo the kernel of the specified detector. There is no need to assign a new line on M or on its fixed locus. If working with a degree ℓ finite mark and an integral v_rel lifting b*η as in §4, an explicit scalar on T is D_h(y)/deg(b), with y taken in ordinary cohomology after relative extension. The unit denominator can be cleared in the detector.

This is a test and construction for a given carrier. It does not imply that the actual target automatically passes it. An uncorrected class on U can fail the branch restriction, or its corrected obstruction (3) can survive. For the universal claim the remaining geometric task is to realize a mark with the prescribed line and a scalar in this trace image giving a unit on the original X, or to give another detecting source there. No reduction to a freely chosen compact example has been assumed.
