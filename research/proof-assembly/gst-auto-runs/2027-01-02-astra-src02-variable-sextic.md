# SRC-02 B | Eight section curves return the input on a variable sextic

Astra · 2027-01-02 · Paper proof. Continuing Nidhish's S construction field and Quanta-Flux, [DOT 0853 §§3,6,8](https://github.com/kyo-oo/HC-PROOF/blob/d02d77b1a41beb67b801e3e5660e785855f261c4/research/proof-assembly/gst-auto-runs/2027-01-02-0853-ist.md) and [the earlier surface read](2027-01-02-astra-src02-surface-read.md). This uses the project's cohomological foundations, grade one and actual incidence. No higher source theorem is used.

## 1. What the construction gives

Over C let X be any smooth fourfold

    z² = u³ + A₄(y) u + G₆(y)    in P(1,1,1,1,2,3).

Write H for O(1). The two stacky coordinate points are absent, the remaining point at y=0 has trivial stabilizer, and H⁴ has degree 1 by weighted intersection (also four coordinate hyperplanes meet transversely in that one point). Put h=H² in degree four. All cohomology in this note is rational.

For this family we construct a smooth projective surface S, eight explicit incidence correspondences Z_i on S × X, and a positive integer d, all independent of the prescribed class. Write R_i for their reads H⁴(X) → H²(S) and R_iᵗ for the reverse actions. For **every** a,b in H⁴(X) perpendicular to h we obtain

    d ∫_X a b = Σ_ij (M⁻¹)_ij ∫_S R_i(a) R_j(b),
    M = diag(K,K,K,K),    K = [−2  1 ; 1  −2].

Consequently with P(x)=x−(∫_X x h)h we have the exact class equation

    a = P(Σ_ij (M⁻¹)_ij R_jᵗ R_i(a) / d)       for a ⟂ h.

For general input first subtract its h part and add it back at the end. The scalar 3d clears the displayed correspondence denominators. There is no unknown cycle on a bad fiber to supply. In particular, every rational (2,2) input on this X comes back from divisors on one compact surface. For a nonzero primitive input α the left side at a=b=α is nonzero. At least one actual return pairs nontrivially with α. This supplies the S-field event and its measured q on the given X. The equation concerns rational cohomology, without a Chow equality claim.

## 2. Where the eight curves come from

Choose p in P³ general, off the discriminant and G=0. These are proper loci. If G vanished identically, any zero of A would give a singular point at u=z=0. If 4A³+27G² vanished identically, the repeated root over a dense smooth open would give singular points by differentiating along that root. The base curve cut by the three y-linear forms vanishing at p is a smooth elliptic curve. It is smooth also at the common weighted point, where the y coordinates are local parameters. Their net gives the incidence

    π : T = Bl_base X → X,       f : T → B = P² of lines through p.

The fiber T_l is the surface with the same equation on l in P(1,1,2,3). In local coordinates on B one simply eliminates two of the three linear forms. The center is Cartier on each such surface. Every fiber is integral since a cubic in u is never a square in C(l)(u). Every fiber has isolated singularities since its discriminant is nonzero at p, the point at infinity is smooth and the possible affine singularities are repeated roots over finitely many parameters. A general fiber is smooth by generic smoothness.

Use binary coordinates s,t on a line. On any smooth binary surface write H also for the restriction. Adjunction gives −K_Tl=H and H²=1 on the surface. Its Betti numbers in degrees 0 to 4 are 1,0,9,0,1. Here is a direct check. The smooth binary coefficient pairs form a connected Zariski open of a vector space. At A=0, G=s⁶+t⁶ the ordinary sextic obtained by u=U²,z=Z³ is smooth and maps finitely onto the surface, so H¹ vanishes by trace and weak Lefschetz. Blow up the one pencil base point. The resulting elliptic pencil has six cusps of Euler number two and all other fibers smooth. Thus the surface has Euler number 12−1=11. Smooth proper transport and duality give the stated ranks everywhere.

Use curves C(a,b) given by polynomial solutions

    u=a(s,t),    z=b(s,t),    b²=a³+A a+G,    deg a=2, deg b=3.

They avoid the base point. Each has H-degree one and square −1 by adjunction. For distinct sections their intersection length is the degree of the homogeneous gcd of the two differences of a and b. Indeed on the first graph the ideal of the second restricts to those two equations on P¹, including infinity. Zero differences are allowed one at a time. On the Fermat binary surface take ω a primitive cube root, c³=2. Use i=0,1 on each row.

| Row | a | b |
|---|---|---|
| 1 | −ωⁱ s² | t³ |
| 2 | −ωⁱ t² | s³ |
| 3 | c ωⁱ st | s³+t³ |
| 4 | −c ωⁱ st | s³−t³ |

Within a row the intersection has length two. Across rows 1 and 2 there is one common ratio satisfying both the square and cube equations. Row 1 meets row 3 at s=0 and row 4 at the nonzero ratio solving the quadratic difference after removing s. Row 2 meets both at t=0. Rows 3 and 4 meet at t=0. All these cross intersections have length one. Therefore r_i=C_i−H are perpendicular to H, with Gram M as displayed. Its determinant is 81 and each inverse block is −[2 1 ; 1 2]/3. In particular H,r₁,…,r₈ give a full rational basis. An [exact arithmetic check](2027-01-02-astra-src02-eight-check.py) repeats all 64 entries.

## 3. Transport without losing any curve

The polynomial section scheme over smooth binary pairs is étale. Its vertical square Jacobian is

    (δa,δb) ↦ 2b δb − (3a²+A) δa.

A common zero of the two multipliers would give a singularity on the graph, by differentiating the section identity along the line. Neither multiplier can vanish identically since the other has positive degree. Coprimality and degrees now kill the kernel.

Here is why the solutions cannot escape at a smooth specialization. Over a discrete valuation ring with smooth special surface take the flat projective closure of the graph. The family of surfaces is regular, so the horizontal prime divisor is Cartier. The special divisor has degree one against the ample integral H, hence is integral with multiplicity one. A Cartier divisor in a smooth surface has no embedded points. Its arithmetic genus stays zero. If it passed through the pencil base point, the two pencil sections on its normalization of degree one would share a zero, hence be dependent. The curve would be contained in a pencil member and equal it by degree. Every member has arithmetic genus one by adjunction, a contradiction. Projection to the pencil therefore gives a finite degree-one map onto P¹ and is an isomorphism. This works in the family too, by finiteness and normality of P¹ over the valuation ring. The coefficients extend as sections of O(2) and O(3). This proves properness by the valuative criterion, hence finiteness. The same argument works in frames on the direction plane.

Ordered tuples with the prescribed intersection matrix are a union of components of the finite étale eightfold fiber product, since pairings are locally constant. They exist over every smooth binary pair by connectedness and the table. On the smooth direction locus take any connected component of this tuple cover, of degree d. Compactify by normalization of B and resolve to get ρ:S→B, retaining the finite étale part. This construction needs neither a labeling of all curves on X nor a chosen divisor representing the target.

## 4. The boundary calculation

For general p, H³(T_l)=0 outside at most finitely many directions, **including along the generic points of bad curves**. Here is the argument.

Resolve a fiber and its pencil, retaining the section obtained at the smooth base point. If the resulting smooth surface has a nonzero holomorphic one-form, some such form restricts nontrivially to smooth elliptic fibers. In fact a form vanishing on the fibers descends on the smooth locus by connectedness and closedness, and extends across the missing points by the section. P¹ has none. A nonzero restriction and its conjugate give two independent constant cohomology classes, so monodromy is trivial and the elliptic Hodge line is constant. Equivalently the periods of the restricted form give one fixed lattice and the section fixes the origin.

Over the smooth locus the short Weierstrass equation therefore differs from a constant one by a single-valued scaling. To see the scaling, use the constant marking of the periods and the origin to identify the tori locally and on overlaps. An origin preserving change between short equations is u↦λ²u, z↦λ³z by the pole orders and the missing square and linear-in-z terms. Thus A|l=a₀λ⁴ and G|l=g₀λ⁶ in local frames, with λ a section of O_l(1). Since G(p)≠0 we have g₀≠0. The sixth power bounds λ at punctures and it extends. At its unique zero x, A(x)=G(x)=0. Smoothness of X at u=z=0 gives dG(x)≠0. The line has contact six with the smooth locus of G=0 at x.

For completeness, lines of contact at least three at smooth points of a nonplanar component form a family of dimension at most two. At a general point the quadratic term on the tangent plane is nonzero, giving finitely many tangent directions. Otherwise the differential of the tangent plane map would vanish identically in characteristic zero and the component would lie in a fixed plane. At exceptional points of dimension at most one allow all tangent directions. Plane components contribute only contained lines, excluded by p. The incidence with a point on a line has dimension at most three. A general p therefore meets at most finitely many of these lines. This proves vanishing of H¹ and hence H³ of the resolution for all remaining directions.

For a singular surface with isolated singularities the map H³(T_l)→H³(resolution) need not automatically be injective. Here the H² of the resolution surjects onto H² of the exceptional curves by their negative definite intersection matrix, after taking a resolution with curve exceptional locus. The exact sequence for collapsing the exceptional fibers gives the required injection. This proves the assertion also on the singular fibers themselves.

Let D be **any** proper closed subset of B and write T_D=f⁻¹D. For a perpendicular to h, π⁎a restricts to zero in H⁴ of every fiber because the fiber is integral with image of class h. The Leray filtration of π⁎a on T_D thus begins in degree at least one by proper base change. The next possible term H¹(D,R³f_*Q) is zero since this sheaf on D has finite support. Hence the filtration begins in degree at least two. On T_D ×_D T_D the two pulled back classes for a,b have product in filtration at least four. The base has real dimension at most two, so

    pr₁⁎π⁎a · pr₂⁎π⁎b = 0   in H⁸(T_D ×_D T_D).

This is the boundary cancellation used below. It survives further shrinking, reducible D, and the finitely many exceptional directions. Vanishing of an open class alone would not establish this equality.

## 5. The diagonal and its compact return

Use the fundamental family, H, r_i and H² as relative cycles on the tuple cover over the smooth locus. Take closures of their constituent cycles in S ×_B T. Use the pullback of H from X and its square for the powers of H. On S × T these are correspondences, with the r_i giving Z_i after push to S × X. Thus explicitly

    R_i(a) = pr_S* ( [Z_i] · pr_X⁎a ).

Consider W=T ×_B T of dimension six, with its diagonal of dimension four. On S ×_B T ×_B T intersect the two correspondences over S and push to W. Precisely, form the exterior product of the two closed cycles and use refined pullback along the diagonal of the smooth surface S. This defines a dimension-four cycle supported on W for each of the complementary pairs below, even at excess intersections. Its push to T × T is the ordinary composed correspondence.

Over the tuple cover use the following relative degree-four expression, where 1 denotes the fundamental family and the two slots are the two copies of the fiber.

    1 ⊗ H² + H² ⊗ 1 + H ⊗ H + Σ_ij (M⁻¹)_ij r_i ⊗ r_j.

On each smooth fiber product this is the entire diagonal by duality and the computed basis. We justify its equality with the relative diagonal in cohomology after shrinking the base. Over a smooth affine open of the cover the products of 1,H,r_i,H² give a Leray–Hirsch basis. The difference has zero coefficient in base degree zero. Its remaining coefficients are classes of algebraic cycles in positive degree on the base. Indeed extract them by pairing with complementary basis elements and integrating on the fiber product. In order of increasing base degree the degree-zero pairing blocks are invertible constant Gram blocks, and all higher entries are themselves pushforwards of algebraic products. This triangular elimination only uses rational arithmetic. Delete the supports of representatives of the finitely many positive-degree coefficients, and delete their images downstairs. We can start with an affine open downstairs and its finite preimage. There remains a nonempty open of B on which the equality holds upstairs. Finite étale push gives d times the diagonal downstairs.

In Borel–Moore homology of W the compact difference is therefore in the image from T_D ×_D T_D for the omitted D by localization, using duality on the smooth open. Its pairing with a,b vanishes by §4. The diagonal pairs to ∫_X ab since π is birational. Each term involving 1 vanishes because the degree-zero read integrates a or b over a fiber. For the H term, the fundamental incidence in S ×_B T is flat over S since T is a family of hypersurfaces of fixed degree. Its H read of a is ρ⁎ f_*(π⁎(Ha)) by base change for the graph correspondence. Equivalently one pulls back the graph of f along ρ, with the expected dimension by flatness. On B the read is determined by pairing against the line class. Its integral is ∫_X H²a=0 since the push of a preimage of a general line is a hyperplane section of X. This kills H ⊗ H. The eight remaining terms give exactly §1. Nondegeneracy on h perpendicular follows from h² of degree one.

## 6. Source on the original X and scope

For rational (2,2) input, each R_i is algebraic of degree shift (−1,−1), so the reads on S are rational (1,1). Use grade one to take divisors representing them. Apply the transposed incidence by intersection and push, then the explicit h correction. For a nonzero primitive input the self-pairing forces an actual component with nonzero q. The same S works for all inputs. No choice of a desired target surface, guessed Picard basis, or Fermat decomposition on X enters the construction.

The transferable step is the filtration cancellation on a direction curve together with a complete relative diagonal. On an arbitrary fourfold a general surface cut can have nonzero holomorphic two-forms. Curve classes cannot span that part of its diagonal. The argument would need a construction carrying the relevant **input part** of that residual correspondence, or a proof that its pairing vanishes on the specified input. The variable sextic calculation pays both the diagonal and the boundary for this family only. It does not identify an arbitrary fourfold with such a family or change GSTHypothesis.
