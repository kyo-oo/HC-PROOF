# SRC-02 | Exact degree-two return for the two-point depth incidence

Astra · 2027-01-03 · Companion to [the determinant depth construction](2027-01-02-astra-src02-determinant-depth-class.md) at 8c1acf82. Uses the project’s [affine hyperplane comparison](2027-01-02-astra-src02-signed-trace-exhaustion.md), [DOT 1523 §1](https://github.com/kyo-oo/HC-PROOF/blob/317b6c3b91ca0b5a2d563488b05dec83ed10b621/research/proof-assembly/gst-auto-runs/2027-01-02-1523-ist.md) and the Picard product in [DOT 2323 §8](https://github.com/kyo-oo/HC-PROOF/blob/317b6c3b91ca0b5a2d563488b05dec83ed10b621/research/proof-assembly/gst-auto-runs/2027-01-02-2323-ist.md).

The first factor from 8c1acf82 has full order modulo original-base pullbacks. We compute **all** second factors on a smooth proper-over-B model for a general depth pencil. We also keep the return formula for a general embedded curve family G of arbitrary class. It shows exactly which term would have to change in this construction.

## 1. Setup and formula

Fix a smooth connected quasi-projective surface B and a smooth projective surface family f:Y→B with point section x. Take a smooth connected family i:G↪Y of embedded curves over B, disjoint from x. These hypotheses hold for the determinant family over a dense open chosen **before** choosing the independent depth pencil. We work over that B throughout the proof. Write A=Z/n, n an odd good prime power, and θ∈H²(Y,A). Put D'=i*θ. Choose a line L divisible by n in Pic(Y), sufficiently high on the fibers and with a sufficiently high factor from B. Use two general sections through x and denote their t-combination by s_t for t∈P¹.

On Y×_B G×P¹ the incidence equations are s_t(y)=s_t(z)=0, with z the marked point of G. We construct a smooth proper-over-B model R of dimension four, with maps a:R→Y, b:R→G. Assume as in the determinant application that the depth pencil and G are chosen so that over a general base point the pencil has simple base, no basepoint on G, and the bad members are nodal and transverse to G off their nodes.

Then

    { a_!(b*D' · κ) : κ∈H²(R,A) }
       = A · θ[G] + A · x_!( (f i)_! D' )        in H⁴(Y,A).            (1)

Both generators use actual integral divisors on R. Thus the image on reductions of ordinary integral classes is the same. For the determinant curve of 8c1acf82, [G]=0 modulo n as a divisor on this B and both terms vanish. In particular the new Picard factor does not detect a primitive class in this general system merely by pairing with a more complicated ordinary H² class. Equation (1) does not concern new returns on additional boundary strata over B's omitted locus.

## 2. Resolve the two evaluations before imposing equations

Let X₀=Y×_B G. Blow up the disjoint graphs y=z and y=x, with exceptional divisors E_z,E_x, obtaining X₁. Put X₂=X₁×P¹, dimension six. Pullbacks of these divisors will use the same notation. Over X₁ there is a rank-two evaluation quotient of the space of sections through x:

* At distinct points away from x it evaluates at z and y.
* Along E_z it evaluates at z and differentiates there in the exceptional direction.
* Along E_x it evaluates at z and differentiates at x in the exceptional direction.

Indeed keep the value at z, and near y=z subtract the z-value using a local trivialization before dividing by an exceptional equation. Near y=x divide by that exceptional equation using the required zero at x. A change of trivialization at the coincident point adds a multiple of the retained first evaluation and rescales the derivative by a unit. These computations give a vector bundle V₀ with a filtration by the first quotient L_z and the kernel L_y(−E_z−E_x). Take V=V₀⊗O_{P¹}(1) on X₂. High jets make the two-coefficient system generate V. Let R be the zero locus of its general section. It is smooth of codimension two by generation, and realizes the two incidence equations away from the exceptional loci. Over a general b the strict transform includes the points over y=z and y=x with the unique tangent direction of the smooth curve there. Thus it has the desired incidence as its dominating part.

For use below take a finite-dimensional system obtained by products of a high separating system on Y through x and a very ample system on B. The former separates jets of every bounded configuration used below, including two distinct points, their first neighborhoods and x with its first neighborhood, subject only to the value forced at x. This follows by sufficiently high choice in the ideal of x, or by using the ambient projective embedding of the surface family and generators of that ideal. The latter separates base points. The product can be taken n-divisible as a line, increasing the degrees as needed. Linear relations among the chosen products cause no loss of the evaluation map in the coefficient projective space.

## 3. The low cohomology of R

Let J=P(V∨) with the lines convention, dimension seven. Let ρ:J→P^N be the projective evaluation map to the dual coefficient space given by the generating system. The images remember t and the point of B: on the product presentation they are tensors of the corresponding evaluations with a nonzero linear functional on the first system. The base factor embeds B as a locally closed subset of projective space. Thus ρ is proper onto the open part of the target obtained by removing the boundary of that base image in the Segre locus. More explicitly first map to B times the remaining projective factors; this is proper because J is proper over B. The product embedding with the locally closed base then factors into a closed map to an open subset and an open immersion. One can apply proper base change on that open.

We claim the following bounds on the image loci of positive-dimensional fibers:

    fiber dimension ≥1 : dimension ≤5,
    fiber dimension ≥2 : dimension ≤4,
    fiber dimension ≥3 : empty.

Fix the recovered parameters b and t. The image is a point on a line joining the evaluations at y,z, or on a limiting line described in §2. Independence of jets means that when both distinct evaluations occur with nonzero coefficients their two support points are intrinsic. They give at most the two orderings. In the derivative cases a nonzero derivative coefficient identifies its point and direction; if both a derivative and a value at different points occur, the value point is also intrinsic. For an evaluation at y alone one is free to vary z on the curve, giving fiber dimension at most one unless y itself is in G. For a pure derivative at x one may also vary z, again only one dimension. An evaluation at z alone allows the entire blown-up surface of choices of y. No larger freedom occurs, including at a coincident point where omitting the derivative leaves just the z-value. Varying b,t contributes three dimensions. Pure evaluations on the surface have image dimension at most five, those on the curve at most four, and pure derivatives at x at most four. This proves the bounds.

Here are the shifts in the hyperplane argument. With field coefficients F_ℓ, the proper direct image of F_ℓ[7] on the indicated open lies in perverse degrees ≤1 by the bounds: on a stratum of dimension s and fiber dimension k one has s+2k≤8. It lies in degrees ≥−1 by duality, since J is smooth. Derived direct image under the remaining open embedding preserves the lower bound. For a general hyperplane with inverse image Z⊂J, general base change and affine compact support vanishing on the complement give

    H^i(J,Z;F_ℓ)=0       for i<6.

Explicitly the shifted relative group is compactly supported hypercohomology of the restricted direct image on the affine hyperplane complement, in degree i−7. The lower bound −1 gives exactly this range. This step would lose the required comparison if a dimension-three fiber persisted on too large an image.

The fiber of J→X₂ is P¹, and Z is one point in that fiber off R and all of it over R. Proper relative base change gives

    H^i(J,Z;F_ℓ) = H^{i−2}(X₂,R;F_ℓ),

since the sole relative cohomology sheaf is the extension by zero of the degree-two orientation. Thus H^j(X₂,R;F_ℓ)=0 for j<4. The relative coefficient sequence gives the same statement over A. In particular

    H²(X₂,A) → H²(R,A) is an isomorphism.                                (2)

It also follows from degree zero that R is connected, so the dominating component is all of R. The two new degree-two directions in (2) relative to X₀×P¹ are exactly the two exceptional classes by the blowup formula.

## 4. Compute each trace, including over bad pencil fibers

By (2) take κ first from H²(X₀×P¹,A). In X₂ the class of R is

    c₂(V) = (L_z+h_t)(L_y−E_z−E_x+h_t),

where lines denote Chern classes and h_t is the point class of P¹. Pushing along the blowup kills the terms linear in the exceptional divisors and leaves (L_z+h_t)(L_y+h_t)=0 modulo n. Here h_t²=0. Both b*D' and κ come from the unblown product, so their product contributes zero to (1) by projection. This also deals with the case of a κ involving the depth point class, even though the depth map need not be finite everywhere.

For κ=[E_z]|R multiply the displayed formula by E_z. Blowup push of E_z² is minus the graph class in codimension two and E_z E_x=0. The result is the class of the graph y=z times (L_z+h_t). After integrating over P¹, multiplying by D' and projecting onto Y this is exactly i_!D'=θ[G]. The other exceptional divisor gives the graph y=x times (L_z+h_t), hence x_!((f i)_!D'). This proves (1) as an equality on the original B of §1. The calculation does not assume that the exceptional loci remain irreducible after imposing the equations or that extraneous pencil fibers can simply be ignored.

For a further proper map l:R'→R of smooth spaces of the same dimension, the product with l*b*D' and any integral degree-two scalar on R' projects to the product with l_!κ on R. Thus even a further change does not enlarge (1) while this first factor is kept and the product comparison holds on the proper models. Extra support terms or a first factor that changes on the new carrier require their own calculation.

## 5. Interpretation for the S-field construction

The determinant class over the good open remains genuinely different from a class pulled from the original depth parameter, by the previous paper. The general incidence nevertheless has only the two listed exceptional directions beyond the ambient degree-two group. For an embedding with another divisor class formula (1) evaluates the two available returns before any search for a more complicated second factor. For the stated determinant with both generators zero an independent contribution requires different geometry, for example a special system where (2) fails, or an explicit surviving boundary term in the comparison to the original fourfold. This result establishes neither existence nor impossibility of such a contribution.
