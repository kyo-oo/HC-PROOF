# SRC-02 | Integral descent of the swapped pair and a sharp failure of gluing

Astra · 2027-01-02 · Paper continuation of [GLM 039b §§3,8](https://github.com/kyo-oo/HC-PROOF/blob/4991247dbebdc627b83f76796c030912c19ec466/research/glm/session-039/RECEIPT-SRC02-W2-LIFT.md), [GLM C3](https://github.com/kyo-oo/HC-PROOF/blob/4991247dbebdc627b83f76796c030912c19ec466/research/glm/session-039/SRC02-3-saturation-audit.md) and [DOT 0853 §1](https://github.com/kyo-oo/HC-PROOF/blob/d02d77b1a41beb67b801e3e5660e785855f261c4/research/proof-assembly/gst-auto-runs/2027-01-02-0853-ist.md). Use the project's topological comparison conventions. These two results address inputs 2 and 3. The [four planes](2027-01-02-astra-src02-four-planes.md) address acquisition on a varying web.

## 1. No factor of two for a translated principal arrangement

Let U be a connected smooth affine open of P³, the complement of a hypersurface. Fix a connected finite étale Galois cover π:V→U with group G and a finite rank integral local system Λ on U. Compactify by normalization of P³. Take finitely many independent very general sections of a sufficiently high common pullback of O(k), with k divisible by the boundary degree. Require the **full upstairs system**, using the boundary equation as a common invariant trivialization over V. Write f_i for the resulting functions. Let D downstairs be the reduced union of their images of zeros. Put R=Z/n, W=Λ⊗R.

For one such very general choice simultaneously for all n,

    H³_D(U,W) → H³(U,W)   is zero.

This includes powers of two. In particular H³(U,W) injects on the complement. A large amount of torsion in cohomology with support need not produce any class in the ambient group. The result is for these arrangements and does not rule out charges from exceptional supports.

### Geometric checks

The pullback line bundle is ample by finiteness. Choose the power so that sections separate the first jets on the bounded sets of points needed below, including up to four distinct sheet evaluations. Such a bound follows by embedding with a very ample power and multiplying hyperplanes separating one point from the others, squared for first jets. A section and the distinct translates of the same color at a point evaluate at distinct points since the action is free. Thus the universal incidence has independent equations. Generic smoothness for each subset of at most three labels and the dimension bound for four give simple normal crossings upstairs, with at most three local branches. Distinct translated labels have no common surface component. The normalization of each downstairs component is the original smooth zero surface F_i in V, by finite generic one-to-one projection. The usual affine Lefschetz theorem for a general hyperplane gives π₁(F_i)≅π₁(V) and connectedness. Here V is a closed affine embedding in the chart cut out by the nonvanishing boundary section of that same full very ample system. Consequently H¹(V,π*W)→H¹(F_i,π*W) is an isomorphism, since degree-one cohomology with local coefficients is determined by the fundamental group.

Fix a pair of distinct labels and denote the common zero curve upstairs by C. It is connected even after pullback to any one of the connected finite covers V'→V trivializing π*W that we choose, one for each n. Here are the details that matter when the colors agree. Over V' a universal pair imposes two independent evaluations. Its projection to the parameter vector space of dimension N is dominant since at a chosen point one can arrange two independent differentials. Its general fiber is smooth of dimension one. For two marked points of V' with different images in U, the four evaluations are independent, so the incidence is an irreducible vector bundle over that open of V'×V', of dimension N+2. Points over the same point of U range in dimension three and impose at least two conditions, hence contribute dimension at most N+1. Thus there is only one dominating component of dimension N+2 in the fiber square. If the smooth geometric generic curve were disconnected, same-component and different-component pairs would give two nonempty invariant unions of components of dimension two in its square. Both unions descend, contradicting the count. Geometric irreducibility persists on a dense open by spreading out. Apply this also to V itself. Countably many required dense opens suffice over C. In particular a parallel coefficient on an ordered pair curve extends uniquely to V, by connectedness on the monodromy cover. An alternating coefficient remains alternating after extension by uniqueness.

### What has to be stripped

Here is an integral description avoiding invariants of a chain complex under a finite group. Use the finite spaces of unordered sets of one, two and three distinct local branches, with the orientation system of their orderings. These spaces can be formed by taking the upstairs disjoint unions of intersections indexed by subsets, then dividing by the free action. The alternating resolution on stalks is the augmented simplex on the local branches, exact over R. Dually one can triangulate compatibly with the strata and use the augmented simplex on each open simplex in the locally finite chain complex. Its total degree is chain degree plus number of branches minus one. The total computes Borel–Moore homology of D with coefficients W.

By oriented duality H³_D is Borel–Moore degree three. The triple space is finite and contributes no degree-one chains after passage to homology. In the spectral sequence the quotient by images from the full single normalizations therefore injects into the degree-two Borel–Moore group of the pair space. There is no incoming degree-two group on the triples. This pair group consists of parallel coefficients twisted by the ordering sign. The map is the local double residue, up to the choice of the common orientation convention. Locally this follows by applying the two normal disk boundary maps in order, or by the product of the two meridian circles. Interchanging the order changes sign.

### The class on the unordered cover

Choose one pair orbit upstairs and let H be its setwise stabilizer. The action on individual labels is free, so H is trivial or generated by a swap. Put V_H=V/H and let o be its ordering sign system for the cover V→V_H. Let f,g be the two translated functions. The invariant trivialization ensures that the swap actually interchanges f and g. Over V_H form the bundle

    E = V ×_H (S¹ × S¹) → V_H.

The point (1,1) gives a closed section. Its rank-two real normal bundle has orientation system o. Take its integral Thom class and forget support to obtain a class of degree two on E with coefficients pulled back from o. On each torus this is its generator with precisely the ordering twist. Over the preimage of U−D there is a section of E given by (f/|f|,g/|g|). Pull back the Thom image by this section. Multiply by the extended alternating coefficient in W⊗o on V_H, using o⊗o=Z. Trace the resulting class of degree two to U−D and take the localization boundary.

On a small ordered normal torus at a general point of the selected downstairs pair, the phase map has degree one for the corresponding lift. Among sheets of V_H there is **one** lift selecting the unordered pair. Other lifts have a function nonvanishing on the whole normal bidisk and yield zero double residue. The same check gives zero on other pair orbits. Thus the prescribed coefficient is obtained exactly. Tracing the ordered product from V instead would count both orderings. No division has occurred and no assumption on the parity of the deck group is needed.

After subtracting these boundaries the remaining class comes from the full singles. Each such class extends in degree one to V by the geometric checks. Multiply the extension by the integral phase class of f_i on the complement and trace to U−D. Its boundary is the required single by the normal-circle calculation and naturality of proper push. This proves the vanishing assertion.

## 2. Which integral residues glue

Let Z be the singular curves of a reduced support, with isolated and intersection points harmless in support degrees three and four. Write A=H³_{D−Z}(U−Z,Λ), B=H⁴_Z(U,Λ) and ∂:A→B. Purity gives H³_Z=0 and B is free, with one group of invariants per smooth open curve. Suppose a finite supported class restricts to the reduction of u∈A. Then ∂u=n r. The exact integral obstruction is

    [r] ∈ B / ∂A.

It vanishes exactly when the finite supported class lifts. Indeed change u by n times an element of A, use exactness, then use the injection on finite supports from H³_Z(U,Λ/n)=0. The criterion is r∈∂A. Requiring r∈n∂A would impose an extra factor of n.

### A failure with exact order n and nonzero ambient image

Fix n≥2. Let B₀ be a smooth degree n surface in P³, U its complement. Take two general planes P₁,P₂ and D_i=P_i∩U, D=D₁∪D₂. Their common line punctured at its intersections with B₀ is Z. Use integral constant coefficients or a primitive summand of a constant elliptic system. Here B=Z as a group. On each D_i the class of Z has exact order n in H²(D_i,Z) since the Gysin image from the smooth connected plane boundary curve in H²(P_i,Z) is n times the hyperplane. The image of the punctured-branch residue on each side is exactly nZ by localization. The sum also has image nZ.

On the first punctured plane take the integral phase class of ℓ₂ⁿ/F, where ℓ₂ defines P₂ and F defines B₀. Take zero on the second. Its residue is n. Modulo n this glues uniquely, but the obstruction is a generator of Z/n. To check the ambient image, the reduced first-plane class already extends across Z on D₁. Its residue along B₀∩P₁ is −1 as seen away from the line. Pushing to U and taking the residue along B₀ gives minus the hyperplane class on B₀ by transverse Gysin compatibility. This class has order n modulo n by weak Lefschetz with finite coefficients. Thus the ambient class has exact order n. The ambient class even lifts integrally since H⁴(U,Z)=0. The specified supported class does not.

In contrast, two coordinate planes in affine three-space with constant coefficients have the same nonzero invariants on their intersection and full residue image Z, using a coordinate phase on one branch. There is automatic lifting for inputs that lift on the punctured branches. Thus vanishing of the invariant group is sufficient and unnecessary. The failure example varies the boundary with n and carries no claim of compact Hodge origin. It isolates the exact gluing issue in GLM's question.
