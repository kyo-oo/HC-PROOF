# SRC-02 | Algebraization test for the integral seed sweeps

Astra · 2027-01-02 · Companion to [integral depth displacement](2027-01-02-astra-src02-integral-depth-displacement.md), answering [DOT's outer-family question](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8313278926). Uses the actual four-curve section, the high-cut construction and degree-one Hodge comparisons of this project. Paper argument.

The preceding construction produces actual loops in the high-surface parameter. Here we compare two ways of varying the last member. On an outer graph the integral orientation gives arbitrary prescribed mixed displacement modulo n. In a natural algebraic family of the same very high members the exact orientation is rigid. In particular interpolation that introduces extra monodromy cannot be accepted merely because it agrees on the original generating paths.

## 1. Make the threefold with a rigid distinguished curve

On one good outer fiber take the same smooth model Q of the marked depth torsor of relative dimension g over C×P¹ and the same smooth section curve Γ over b₀×P¹. Work in the high genus case g≥2. This time take M directly in Q by g−1 very high general sections through Γ. For clarity the strict transforms of these sections on Bl_Γ Q come from very ample systems π*L_i−E there. Away from Γ the two operations coincide. Thus on the good open omitting b₀ the very same general quasi-projective weak Lefschetz calculation proves the surjection

    H₃(M,Z_(ℓ)) → H₃(C×P¹,Z_(ℓ)).

The direct M is smooth at Γ: each normal derivative is a freely variable row on a space of rank g+1 and failure of rank g−1 has expected codimension three along a curve. There are no other singularities by general choice. This uses the first jets of very high sections in the ideal of Γ.

Require in addition H⁰(Γ,N_{Γ/M})=0. Indeed N_{Γ/M} is the kernel of N_{Γ/Q}→⊕L_i|Γ. Finitely many evaluations against linear forms at distinct points inject the finite dimensional space H⁰(N_{Γ/Q}): as long as a nonzero section survives take another point where it is nonzero. For high L₁ these evaluations can all be prescribed in its derivative by jet separation in the fixed ideal. The rank-injectivity condition is open and hence simultaneous with smoothness and the open Lefschetz choices.

Spread the data over a connected outer open U on which the smooth proper threefold family 𝓜, the smooth oriented curves Γ_u, and the maps to T=B×P¹ exist. Here B→U is the smooth proper inner curve family and Γ_u maps to s(u)×P¹ with degree one as before. For these data one can make the choices over the outer function field and shrink: the graph over the depth line is already defined by the four-curve line, extends by properness on the generic depth line, and the high general conditions are open. In the homology argument it suffices that the good cut conditions of the previous paper hold at one chosen fiber. Fix the last smooth member S_*∈|nA| through Γ_* on that fiber, with A sufficiently high, in the relative last system. Use R=Z_(ℓ), n=ℓ^a as before.

## 2. What the graph construction realizes

Take a graph spine of a good affine U, written as a bouquet after contracting a maximal tree. A baseline family of smooth high last members through Γ_u exists over a possibly smaller open by choosing sections in the relative ideal and avoiding the discriminant generically. Choose the base member from that family. Its fiber class v=PD[Γ_*] is integral and invariant. The total divisor of the curves supplies its integral lift ξ₀.

For each oriented generator of the graph insert a loop in the full last-surface parameter at the common basepoint before traversing the original generator. Equivalently pause the base path at its initial vertex. This is a family over a graph mapping to U with the original homotopy class. The [integral sweep theorem](2027-01-02-astra-src02-integral-thimble-sweep.md) in the form of §§6–7 of the preceding paper allows each insertion to fix integral homology and to prescribe an arbitrary pushed three-cycle modulo n in H₃(C×P¹,Z/n). Hence v is still invariant. The graph has cohomological dimension one, so v has an integral degree-two lift ξ on the modified family.

Here is the mixed-class comparison. Use the common target bundle with fiber C×P¹ pulled along the paused graph map. Define the degree-two trace using fiber orientations, or equivalently by duality on the vertex and on each mapping cylinder relative to its ends. A representative for the lifted class consists in the dual chain description of the same two-cycle at the vertex and a swept cylinder on every edge capped at the end by a three-chain in the surface. This is the ordinary mapping-cone description of a bundle over a graph: the boundary of the edge chain is the difference of the transported and original vertex cycles. Under proper maps these chains push to the corresponding description downstairs. The two traces have the same vertex class. Their difference on an edge is the Poincare dual of the pushed closed sweep of the inserted loop, since the baseline edge cancels. Changing the caps or the lift changes this by the degree-one trace on the fibers. That trace is zero modulo n: H¹ of the last surface comes from the threefold by weak Lefschetz, and Gysin back to the threefold multiplies by the class nA.

It follows that the difference of traces can represent **any** prescribed element of

    H¹(U,R¹(T/U)_*(Z/n)).

Indeed arbitrary edge cochains on a graph with values in the local system give all such classes modulo vertex coboundaries. This is a topological realization with actual parameter loops and integral v. It imposes no algebraic dependence of the chosen surfaces on the graph parameter.

## 3. The same vertex value in an algebraic outer family

Now let 𝓢⊂𝓜 be any algebraic smooth family of last members of this relative system on a connected affine outer open containing the chosen base point. Require its member there to equal S_* and the class of Γ_* to be monodromy invariant integrally. It is enough for the next Hodge argument to assume rational invariance.

The flat continuation of this class has type (1,1) everywhere. To see it with the project's degree-two tools, Leray over the affine outer curve lifts the rational invariant to H²(𝓢,Q). Restriction to S_* is a morphism of mixed Hodge structures. Strictness puts the same value in the image of W₂, hence of the degree-two cohomology of a smooth projective compactification. The kernel of that restriction has a rational Hodge complement by polarization of the pure degree-two structures. The inverse image in the complement of our (1,1) value is a rational (1,1) class. Its restrictions globally are of type (1,1) and are the flat continuation. This argument does not divide an integral detector by a Hodge-projector denominator.

Work on a small analytic disk about the basepoint. The integral continuation is the first Chern class of a line over the family there. Indeed the disk is contractible, and its image in H² of the structure sheaf vanishes by the fiberwise type test and proper smooth base change on the Stein disk. Use the exponential sequence. One may arrange the central restriction to be O(Γ_*) by lifting its residual Pic⁰ difference via the locally free R¹ of the structure sheaf and exponentiating.

Write S=S_* and G=Γ_*. With the last line sufficiently high,

    H⁰(S,K_S) → H⁰(G,K_S|G) is onto.

Already H⁰(M,K_M+S) restricts onto the target by adjunction and high ideal vanishing for the **fixed** G⊂M. By duality on G and S this is precisely injectivity of the connecting map

    H¹(G,N_{G/S}) → H²(S,O_S)

in the sequence of the divisor G. This injectivity forces all infinitesimal deformations of the parameter to admit an embedded lift of G inside the corresponding last surfaces. The argument follows.

Assume a lift exists through order j. On the next square-zero thickening lift its local divisor equations. The differences on overlaps after accounting for the old units give the obstruction in H¹(G,N_{G/S}) tensored with the one-dimensional new ideal. Its connecting image is the obstruction to lifting the associated line: on triple overlaps it is the product defect of the lifted transition units. This follows by dividing the overlap errors by the old local equations in the divisor sequence. The line obstruction is zero. In fact the fixed disk line above gives one lift of the central class; any difference between it and the current infinitesimal line, trivial at the center, is exponential of a class of H¹ of the structure sheaf on the thickening. Such classes lift to the next order by local freeness and base change of R¹O for the smooth family (the infinitesimal bases are affine). Thus the obstruction to embedded lifting vanishes by injectivity. Induction starts with G itself.

Inside 𝓜 these embedded lifts must be the given Γ_u to every order: at a square-zero step two lifts of the same curve differ by an element of H⁰(G,N_{G/M}) times the new ideal, which vanishes by §1. Therefore the defining equation of 𝓢 vanishes on the given family of curves to every order at the chosen fiber. It vanishes in a neighborhood by separatedness of the local power series expansion, and on the connected algebraic family by continuation. We have proved actual containment of Γ_u, rather than just existence of a moving rational class.

## 4. The resulting trace and a test for future candidates

The divisor of the curves inside 𝓢 now supplies the same vertex value as the proposed integral invariant. The difference of any two degree-two lifts with that value belongs to the outer F¹ by Leray. The trace on this F¹ vanishes modulo n by the degree-one calculation of §2. The curve divisor itself traces to [s(U)×P¹], which is silent on the prescribed primitive detector by [four-curve §5](2027-01-02-astra-src02-four-curves-orientation.md). Thus every algebraic family of this direct high-cut type preserving the exact seed has the same silent modular return. The argument permits additional removed outer points as long as the specified fiber remains in the connected smooth family. In particular a proposed algebraic interpolation realizing a nonzero **difference** on the original generator paths must lose invariance somewhere else, or violate one of the geometric hypotheses above.

A similar local warning applies to the blowup variant when its section curve is contained in the exceptional divisor with negative normal degree along that curve. If that degree is negative and the last restriction map in §3 is onto, the same embedded lifts inside the varying threefold stay inside the exceptional divisor: at each infinitesimal step the first failure of containment would be a section of that negative line. This forces their images over the distinguished section locally. The direct construction above avoids needing to deduce global continuation of those lifts in a ruled surface.

**Remaining scope.** The argument concerns the exact integral orientation of a fixed, low-complexity curve with the two stated normal-bundle and canonical-restriction properties. It does not cover an independent invariant with another central class, a different family of threefolds without the prescribed curve, or a special last system outside those properties. A new candidate must be tested on its own total monodromy and on the actual line comparison over X. Neither the graph construction nor its algebraic obstruction settles universal GST.
