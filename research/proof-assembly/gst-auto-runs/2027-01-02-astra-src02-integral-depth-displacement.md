# SRC-02 | Integral depth displacement on the prescribed outer fiber

Astra · 2027-01-02 · Paper continuation of [the integral sweep](2027-01-02-astra-src02-integral-thimble-sweep.md) and [four-curve orientation](2027-01-02-astra-src02-four-curves-orientation.md). Uses the isotropic transport of [DOT 1153 §1](https://github.com/kyo-oo/HC-PROOF/blob/c6ec9871a1a92cc9100496e53f2bb1e8ebbd00a5/research/proof-assembly/gst-auto-runs/2027-01-02-1153-ist.md), [depth family and sweep question, DOT 1553 §§7,9](https://github.com/kyo-oo/HC-PROOF/blob/c6ec9871a1a92cc9100496e53f2bb1e8ebbd00a5/research/proof-assembly/gst-auto-runs/2027-01-02-1553-ist.md) and [recovery checkpoint](https://github.com/kyo-oo/HC-PROOF/blob/faecd63a7a3c800c922229dac548ef56d8e84653/research/proof-assembly/gst-auto-runs/2027-01-02-1623-ist.md).

## 1. What is constructed

Fix a good outer value u of the actual fourfold pencil. Write F for its smooth threefold, C for the compact inner isotropic vector curve, and C° for the complement of finitely many points. Denote the smooth inner surfaces by S_b, b∈C°. Over each S_b take the actual high additional curve pencil with a point, basepoint blowup Y_b→S_b, depth parameter P¹ and curves D_t. Over C° require simple irreducible one-node bad members, transverse and with distinct values, and simple base points. This holds over a nonempty open by choosing a generic high system on one general surface, then deleting bad inner values. One can also arrange it over the special member of the four-curve construction. Further finite deletions do not diminish the inner monodromy or the map to H₁(C). No deletion from the final threefold C×P¹ is made in the conclusion.

Let P_n over C°×P¹ be the **smooth group part** of the full translation torsor for the mixed edge of the marked class θ, with J the relative generalized degree-zero Jacobian. In particular the fiber at an integral nodal curve parametrizes invertible sheaves, with torus rank one. Use the convention that the n-map P_n→J corresponds to the prescribed Kummer class. Use ℓ>3 good for 1153 and for the fixed ambient integral lattices of F, n=ℓ^a, R=Z_(ℓ). The surface vector v is primitive isotropic modulo n. Use the actual monodromy of 1153 for the inner pencil.

**First result.** The push in ordinary homology

    H₃(P_n,R) → H₃(C°×P¹,R) = H₁(C°,R) ⊗ [P¹]                          (1)

is onto. This assertion is about compact singular chains, so the map need not be proper. A general high threefold cut in a smooth projective model of P_n over C×P¹ consequently surjects onto H₃(C×P¹,R). The proof controls integral-at-ℓ cycles themselves. An injection in cohomology with finite coefficients would leave a possible torsion ambiguity for that claim.

**Second result.** On such a threefold one can choose a last very high surface through the degree-one seed curve. Its integral monodromy stabilizer in the full last-surface parameter realizes every depth displacement in H₁(C,Z/n) by sweeping the seed cycle. This statement is fiberwise over the chosen u. The remaining algebraic-family condition is made explicit in §8.

## 2. Sections on a depth pencil

Fix b, and abbreviate Y_b→P¹ by q. On this sphere let Λ=R¹q_*Z. This is the period sheaf of J, with its usual degree-one cohomology convention. On the punctured sphere it is identified with the homology of a smooth Jacobian. At a single nonseparating node the topological specialization in degree one injects with image the annihilator of the primitive vanishing circle: collapse that circle. This is also the local transvection-invariant lattice. The description remains true modulo n and gives Λ/n=R¹q_*(Z/n)=J[n], including at the node. One can see the last identification by the exponential map on the generalized Jacobian. The extra loop is the period of the multiplicative gluing parameter.

For continuous sections the exponential sequence has kernel Λ and locally surjective last map from the sheaf of continuous Lie-algebra sections to J. Indeed the fiber exponential is onto for an extension of an abelian variety by a torus and has invertible local derivative, including on the smooth group at the node. Periods at the node extend locally by the same inverse function theorem at a logarithm of the identity. The middle sheaf is fine. Therefore homotopy classes of continuous sections are H¹(P¹,Λ): the zero class has a continuous logarithm and is contracted by scaling, and a homotopy preserves the class. The same description works over an interval of depth pencils with the marked nodal values moving disjointly. The nodal disks can be transported by isotopy and the period sheaf is transported with them.

Let V⊂H²(S_b,Z) be the primitive kernel of the Gysin to F. For w∈V the pullback to Y_b has degree zero against a depth member since the polarization comes from F. Its Leray edge defines

    j(w) ∈ H¹(P¹,Λ).

It varies naturally with b. In the Leray sequence H¹(P¹,Λ) is the mixed term in degree two with no incoming or outgoing differential. The base part splits by a point section, and the degree part splits by its divisor class. Hence this mixed group has no ℓ-primary torsion if H²(Y_b,Z) has none. The latter holds at the fixed good primes because H₁(S_b) is H₁(F) by weak Lefschetz, and blowup at points does not change it. In particular this choice does not exclude new primes for growing depth genus.

Choose an integral lift ṽ in V of the marked v. Here and below the good-prime primitive splitting of 1153 identifies the finite primitive part with V/n. Reduction of j(ṽ) is the class defining P_n on this sphere, by naturality from θ|_{S_b}=v. Take a continuous J-section in that class j(ṽ). Its n-division torsor agrees with the marking, so it has a continuous lift s to P_n under the n-map. The torsor assertion also follows directly by comparing the two cocycles in H¹(P¹,J[n]). This comparison uses the full group of smooth invertible sheaves at integral nodes, not a multiplication map on a singular compactification.

Transport s over a loop γ in C° starting at b. One may shrink C° further to have topological triviality of the smooth torsor spaces in the b direction, by taking a resolution of a compactification with boundary and deleting the finitely many non-smooth stratum values. More specifically we need transport by a family of sections over the depth sphere. On the pulled interval of spheres the transported integral edge exists and reduces to the given marking since that interval retracts with its stratification to the initial sphere. The exponential construction on the interval gives a section with that class, and the Kummer comparison gives the torsor lift. It can start at s: correct the logarithm at the initial endpoint by extension of the Lie-algebra section, and choose the lift using the initial finite-torsor identification. Equivalently the ambiguity is a global n-torsion section of the initial sphere, which extends over the interval by the transported period sheaf modulo n.

Write γs=s+t_γ at the endpoint. The section class of t_γ is

    [t_γ] = j(b_γ),           b_γ=(γṽ−ṽ)/n ∈ V.                      (2)

Indeed multiplying by n gives this equality multiplied by n, and multiplication by n on H¹(P¹,Λ) is injective. The action on homology of a section by transport is the class of the endpoint since the parametrized sections furnish a chain in the pulled family. The same reasoning transports ordinary J-sections representing j(w).

## 3. Additivity modulo the actual vertical classes

Write H=H₂((P_n)_b,R), for the total depth space over the sphere at b, and N⊂H for the image of H₂ of one smooth Jacobian fiber. Translating the fiber origin acts trivially on its homology. All such images agree by transport in the punctured sphere, and N is preserved by transport in C°.

For any two continuous J-sections t,u on the depth sphere,

    [s+t+u]−[s+t]−[s+u]+[s] ∈ N.                                       (3)

Square brackets here denote the fundamental classes of section images. First homotope each increment to zero near every nodal parameter. A local logarithm on a sufficiently small disk exists by the local exponential argument, and a cutoff performs this homotopy. Use the exterior surface K left after removing smaller disks. Over K the fiberwise product J×J is a torus bundle. Let e₁,e₂ be the two endomorphisms setting the first or second coordinate to zero, and put P=(1−e₁*)(1−e₂*) on homology, where each star here means pushforward. Apply it to the graph chain of (t,u) on K. The boundary is killed since both sections vanish near the boundary. The result is an absolute cycle fixed by this idempotent. In the homology filtration of the bundle the idempotent is zero on fiber degrees zero and one (on H₁ the two factors are a direct sum). Thus on H₂ its image is in the image of fiber homology: it strictly lowers every positive base-filtration step in total degree two, and is idempotent. Push by addition followed by translation by s. This gives (3), since on the omitted disks the four terms cancel exactly.

It follows that

    L: V⊗R → H/N,           w ↦ [s+t_w]−[s] mod N,    [t_w]=j(w)

is well defined, additive and independent of the origin s, first for integral w and then by extension to R. It is monodromy equivariant: transport a representative and use (3) to change the transported origin back to s. In particular (γ−1)[s] mod N equals L(b_γ).

## 4. Why no hidden vertical torsion is lost

Let D be a smooth depth member and L₁=H₁(D,R), identified with the lattice of its Jacobian. The degree-two fiber homology is Λ²L₁. Its map to N factors through the coinvariants under the depth-pencil monodromy. Put A₁=H₁(F,R). The vanishing circles δ span the kernel of L₁→H₁(S_b,R)=A₁ by the actual high curve-pencil computation (attach the thimbles and use a section). The map is onto. Choose the depth pencil with the one-orbit vanishing lines of the high system, as in 1153. This is a statement about the actual pencil: the smooth locus of a generic pencil surjects on the fundamental group of the smooth system by successive general hyperplane sections of its discriminant complement. The high system through a point has irreducible one-node discriminant by the first-jet incidence away from that point, with the singular-at-point locus of codimension two. The same pencil condition can be arranged over a general b and persists over the connected good parameter open.

The map on coinvariants

    (Λ²L₁)_{depth} → Λ²A₁ ⊕ R,          x∧y ↦ (x̄∧ȳ, (x,y))             (4)

is injective. Here (x,y) is the oriented symplectic form. For a given primitive δ choose a partner pairing to one. Apply its transvection minus identity to the wedge of that partner with any vector in δ⊥. This kills every δ∧δ⊥ in coinvariants. Consequently δ∧x depends only on (δ,x), and for all vanishing circles the generator with pairing one is the same by conjugacy (reversing both signs leaves it unchanged). The kernel of Λ²L₁→Λ²A₁ is generated by the wedges δ∧x by the exterior quotient presentation. Its image on passing to coinvariants therefore has a single generator detected by pairing one. This proves (4) integrally over R, with no assumption that the depth polarization has unit degree.

Both tests in (4) are detected by **global rational degree-two classes on P_n** over C°×P¹. For the second take the relative polarization class on the Jacobian and pull along the n-map. For instance use the determinant of the rigidified universal degree-zero line after twisting to degree g−1 by the point section, with sign chosen for the theta polarization on smooth fibers. This determinant is defined on the smooth Picard group even at an integral node, by the two-term complex of cohomology of lines on curves. The restriction of theta is the symplectic pairing. For the first compose the n-map from P_n with the morphism of smooth relative Picard groups to the constant Albanese of F induced on a degree-zero divisor by its push to F. On a nodal curve use pullback to the normalization and the same Abel sum. Locally a family of lines is a difference of two suitably high relative divisors in the smooth locus by twisting, generation and choice of general sections. Their Abel sums agree for different presentations because a principal divisor on the normalization maps to zero. This describes the morphism also through the nodes. On the smooth fibers the induced H₁ map is the stated map to F modulo torsion, and degree-two classes on its Albanese test every rational linear functional on Λ²A₁. Both tests acquire a factor n², harmless only for testing **zero** over Q.

Thus an element of N annihilated by these global rational tests is zero already over R: take any representative in Λ²L₁, use (4) and freeness of A₁ at the fixed good prime. This is the step preventing a rational projection from losing an ℓ-primary obstruction.

## 5. Correcting a cylinder over the inner loop

For the actual isotropic orbit the result of 1153 §1.1 is

    (V⊗R)_{π₁(C°)} ≅ R/n,             w ↦ (v,w) mod n.

The extra finitely many deletions do not affect this representation. The proof there uses the full actual inner stabilizer at the working level: Eichler displacements kill nV, and orthogonal stabilizing roots span v⊥ modulo n. Since γ preserves the norm of ṽ,

    2(ṽ,b_γ)+n(b_γ,b_γ)=0.

Consequently b_γ=Σ (γ_i−1)w_i in V⊗R for finitely many actual loops γ_i and w_i∈V⊗R. Lift L(w_i) arbitrarily to h_i∈H. By §§2–3 the class

    d=(γ−1)[s]−Σ (γ_i−1)h_i

belongs to N. Every global rational degree-two test vanishes on d by transport. Section 4 proves d=0 in H, not merely modulo torsion.

Sweep the section over γ and subtract cylinders of h_i over γ_i. Their boundary is null homologous in the starting fiber, so fill there to get a three-cycle on P_n. For the correction cylinders remove the degree over P¹ from h_i first if necessary. In detail if h_i projects to c_i[P¹], then c_i=0 already, because L(w_i) is a difference of section classes and N projects to zero. The initial filling has no base-loop component. The push of the resulting three-cycle is therefore γ⊗[P¹]. This follows also from the H₁ of the base graph with H₂ fiber coefficients. All loops are allowed. This proves (1).

## 6. Cutting to a projective threefold and placing the degree-one curve

For the fixed u the torsor has dimension g+2. Compactify over C×P¹ and resolve preserving its smooth open. The point of the four-curve construction gives a section curve Γ over {b₀}×P¹. It is sufficient to have it over the generic depth point: properness extends a rational section of that curve over all depth values, and the composition with projection is the identity, so the result is a smooth embedded copy of P¹. Resolve first and use the proper model to extend the generic point. For the homology calculation omit b₀ too from C° so that Γ is disjoint from the working open. This does not alter surjectivity to H₁(C).

Blow up Γ and take g−1 successive general very ample sections of high systems π*A_i−E on the blowup, leaving a smooth connected projective threefold M. For g=1 the preliminary cuts can be omitted. On the open over C° inside the smooth torsor these are successive general hyperplanes in the respective embeddings. Ordinary homological weak Lefschetz gives H₃ of the open cut onto H₃ of this open torsor. In the final step the target dimension is four. One can use the quasi-projective general hyperplane argument of [signed trace §4](2027-01-02-astra-src02-signed-trace-exhaustion.md) over F_ℓ: the relative homology through degree three vanishes over F_ℓ by field duality, hence over R by the coefficient sequence, finite generation and Nakayama. Earlier steps are in the isomorphism range. Pushing the compact cycles into M and using (1) gives

    H₃(M,R) ↠ H₁(C,R)⊗[P¹] = H₃(C×P¹,R).                             (5)

The exceptional divisor over Γ has fibers P^g before the cuts. The g−1 general cuts restrict to independent linear equations on those fibers, yielding a ruled surface over Γ. Independence holds everywhere since rank loss has expected codimension three on a curve and sections may prescribe the required normal derivatives at each point. Such a projective-line bundle has a section curve G: take a point over the function field of the base in the projectivization of the rank-two kernel, then extend by properness. For g=1 one can use Γ directly if the blowup was omitted. Thus G⊂M maps isomorphically to {b₀}×P¹.

## 7. Integral stabilizer sweep of the actual orientation

Choose a sufficiently high last smooth surface S⊂M of class nA through G. Base-locus derivatives give smoothness along G by the same jet argument on a curve, and general choice gives smoothness elsewhere. After selecting this base member use the **full** smooth parameter, with no condition to preserve G as an algebraic curve along the loop. Its class [G] in H₂(S,Z) pairs to a unit with some vanishing sphere. Indeed if it annihilated the kernel of H₂(S,F_ℓ)→H₂(M,F_ℓ), its dual on S would come from H²(M,F_ℓ). Pairing with the pulled depth point class would then give zero by [S]=nA, contradicting degree one. This uses the field thimble span in the proof of the integral sweep. Also H₃(S,R) maps into n H₃(M,R) by duality: H¹(S) comes from M and Gysin is multiplication by nA. Hence the push (5) mod n factors through W=H₃(M,R)/im H₃(S,R).

**Sweep extension for classes not bounding in M.** For any a∈H₂(S,Z), its cylinder over a loop is a class in E=H₃(M,S;Z) with boundary γa−a. For a meridian its value is (a,δ)λ, where λ is the corresponding thimble and δ its boundary. To check this, take a small meridian in a Milnor disk with trivialization off the ball extending over the disk there. The relative trace off the ball is null by that trivialization. The remaining local pair has one generator and its boundary coefficient is the ordinary reflection difference. For a path to the small loop and back, transport the local thimble including the cylinder of its boundary along the return path; the two path cylinders for the unchanged part cancel. This gives the based meridian formula for arbitrary a. Concatenation adds successive cylinders on the successively transported cycles.

Equivalently put the pairing of ∂x+a with ∂x'+a' on E⊕H₂(S), for pairs (x,a),(x',a'). Let the thimble root be (λ,0). A reflection sends (x,a) to (x+(∂x+a,δ)λ,a), so the first coordinate starting from (0,a) computes exactly the accumulated cylinder. The proof of the [integral sweep §§2–5](2027-01-02-astra-src02-integral-thimble-sweep.md) consists entirely of identities of these root transformations. They hold on this enlarged module with the same parameters and relations. Therefore a word realizing the pure shear by w∈W gives a cylinder k(a,∂z') w for an ℓ-unit k and a conjugate z' of the first radical vector. The translate can be chosen with unit pairing for a=[G], by the root orbit argument of that proof. The same integral torsion correction applies. With integral monodromy fixed, cap in S. Its image on C×P¹ modulo n is independent of the cap by the preceding Gysin calculation.

It follows that the integral stabilizer of the degree-one orientation realizes **every** element of H₁(C,Z/n)⊗[P¹] under the actual sweep and push. The choices in (5) are over R, but any class there modulo n can be represented by an integral class by clearing prime-to-ℓ denominators and multiplying by their inverses modulo n.

## 8. Remaining global condition

The threefold M and surface S here are on a chosen outer fiber. The construction gives actual loops in the parameter of high surfaces of M. Over an outer graph one can prescribe individual homology displacements; an algebraic family over U requires control of every additional meridian and the integral invariant in that family. General algebraic interpolation of sections along loops does not guarantee this. In particular one cannot count extra singular values as harmless unless the lifted orientation survives their monodromy. Nor does the calculation assert the full line comparison on the dominating fourfold at the boundary. These are essential conditions for an original-X source; no universal proof is claimed.
