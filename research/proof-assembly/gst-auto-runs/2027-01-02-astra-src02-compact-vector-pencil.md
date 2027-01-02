# SRC-02 | Compact curve transport for every fourfold, through all good prime powers

Astra · 2027-01-02 · Paper construction. Joint starting points are [DOT 1023 §§1–3](https://github.com/kyo-oo/HC-PROOF/blob/105eb851698263846588df1c987665f85c92928e/research/proof-assembly/gst-auto-runs/2027-01-02-1023-ist.md), [the 10:53 handoff](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8299742282), [Astra 8c2ad91b](https://github.com/kyo-oo/HC-PROOF/commit/8c2ad91b21dea855fae667a4c87b19fb755380b8) and the repository's [pencil argument, §5](../gst-variable-normal-function-cardinal-source.md).

## 1. Result and source boundary

Fix a smooth connected complex projective fourfold X with a sufficiently high Lefschetz pencil, polarization h, and integral primitive lattice P in H⁴(X) modulo torsion. Choose one odd prime ℓ outside a finite set specified below. Write R=Z_(ℓ), n=ℓ^k with k≥1 and A=Z/n. For a prescribed nonzero primitive rational (2,2) input α first clear denominators. We can and do take ℓ prime to its positive square.

There is a tower of connected algebraic curves C_n finite over the pencil line, with open parts C_n° over the smooth locus U. Let W be the degree-three vanishing lattice of the threefold fibers, over R. On C_n° there is a tautological parallel vector v_n in W/n. With the compact pencil class a of α chosen in §2, we construct

    η_n ∈ H¹_c(C_n°,A),       x_n ∈ H¹_c(C_n°,W),
    x_n mod n = η_n v_n,      Tr x_n = a   over R.

The scalar η_n lifts to integral compactly supported degree one. The second equation involves the actual trace on X's pencil, even when ℓ divides the degree. All levels can be made compatible by trace after passing to ℓ-adic coefficients. The return of x_n to X, followed by primitive projection, is exactly α. The construction includes a correction at a ramified point where the trace of the correction is zero and its Bockstein is a generator.

On the **compact** curve C_n two scalar classes η̄_n and b_n are actual torsion line bundles via Kummer, normalized with a choice of primitive root. They satisfy

    ∫_{C_n} η̄_n ∪ b_n = ∫_X α²   mod n.

This gives a target-selected compact read in Nidhish's S-field program. It works for the whole primitive lattice at once. The curve carries algebraic torsion line bundles. The factor v_n lives in third cohomology of threefolds. This distinction matters for Quanta-Flux. We prove an integral transport of the tensor, with no assertion that its lift has proper algebraic support. In particular this does not presume that all of the vanishing lattice comes from algebraic curves.

## 2. Fix the actual fourfold and its compact read

Use the blowup π:Y→X along the smooth base surface, f:Y→P¹ the pencil, U the complement of its critical values. Take a high pencil as in the repository's pencil argument. We use its Picard–Lefschetz conclusions. The vanishing cycles δ_i span the nondegenerate symplectic variable part W over Q, a single orbit up to sign. They are nonzero for a sufficiently high pencil. The orthogonal constant part is the restriction of H³(X). The local operators on W are

    T_i x = x + ε_i (x,δ_i) δ_i,      ε_i = ±1.

Here ( , ) is the fiber cup form. We use a fixed finite system of paths to the critical values. Exclude primes dividing the torsion and indices needed for the integral versions of these fixed pencil facts, the constant-variable splitting, the span of the δ_i, the primitive splitting of H⁴(X), weak and hard Lefschetz comparisons used below and perfect pairings. This only excludes finitely many primes since all these maps concern fixed finitely generated groups and are being split or compared where the rational statements hold. Also take ℓ larger than the number of critical values and exclude the primes where any nonzero pairing between the chosen δ_i becomes zero. Throughout, W in cohomology on covers means its pullback.

The restriction of π*α to a smooth fiber is zero. Indeed H² of that fiber comes from X by weak Lefschetz and the tests on it are α against h times degree two. The same restriction vanishes on each singular fiber. In the one-node vanishing sequence the map from the third cohomology of the smoothing to the single vanishing coordinate is evaluation on δ_i, surjective at the chosen primes. Thus fourth cohomology of the singular fiber injects into that of the smoothing. Consequently π*α has a compact lift on Y_U by the exact sequence of the omitted fibers.

Compact Leray over the punctured line gives the exact row

    0 → H²_c(U,R²f_*R) → H⁴_c(Y_U,R) → H¹_c(U,R³f_*R) → 0.

The missing column zero vanishes because a local system has no compact sections on the connected noncompact curve. Use the W part of the right edge for a. Choose the lifts R-linearly on a basis of P_R. No canonicity of a compact lift is required.

For the reverse operation start with any class in H¹_c(U,W), include in the full right edge and lift, forget supports into Y, push to X and project onto P_R along hH²(X,R). This return is well-defined. The left row comes from Gysin on one smooth fiber by compact duality on the base and pushes into hH²(X,R). The omitted constant degree-three summand has zero return, since it can be lifted by products of global H³(X) classes with H¹_c(U), and H¹(P¹)=0. We obtain the original α. The same argument applies after reduction at the chosen prime powers.

For two input classes the compact cup calculation on the base recovers their pairing. The left row cannot contribute since both lifts have positive base filtration. The constant summands have zero pairing since compact degree-one classes on U vanish in ordinary degree one. For the variable terms there is a minus sign when moving a fiber degree-three cochain past a base degree-one cochain. Thus with base degree first,

    ∫_X αβ = −∫_U (a(α) ∪ a(β))_W.

One can use the ordinary image in the second slot. All signs below use this convention.

## 3. A finite cover with a central sign

Choose one vector v in W whose pairings with all δ_i are units. Modulo ℓ the forbidden hyperplanes cannot cover the vector space since their number is less than ℓ. At level n take the orbit O_n of v mod n under the actual monodromy G_n. The finite connected covering corresponding to this orbit extends to a smooth projective curve C_n by normalization of the pencil line. Reduction of vectors gives the tower. Write p_n for projection. The selected vector above each sheet defines v_n.

Here is a short proof that −I belongs to G_n, avoiding a full symplectic image assumption. Powers give all parameters of every transvection in a spanning direction. Select two directions with unit pairing, normalize the second, and use their elementary transvections to give minus identity on their symplectic plane and identity on its orthogonal complement. In standard coordinates the square of the product of the first, second and first unit transvections does this. Write another direction as w+d with w in the plane. Conjugation gives the direction d−w. Since w and d are orthogonal, with T_x(t)y=y+t(y,x)x one has

    T_(d+w)(t) T_(d−w)(t) T_w(−2t) = T_d(2t).

The plane group contains T_w for any w in the plane, by elementary generation over the local ring (factor a nonprimitive w as a scalar times a primitive vector). Since 2 is a unit this supplies all projected transvections. Their directions span the complement. Repeat and multiply the plane signs.

The map from the permutation system A[O_n] to W/n sending [u] to u is onto. The differences T_i v−v contain unit multiples of the spanning δ_i. Restrict to the negative part under [u]↦[−u]. Surjectivity persists since ([u]−[−u])/2 maps to u. The central sign acts by −1 on the kernel, so its coinvariants vanish. By oriented duality these coinvariants are precisely compact H² on U. The compact degree-one map is therefore surjective. In particular a mod n has a lift

    η ∈ H¹_c(C_n°,A),        Tr(η v_n) = a mod n.

This proof lifts compact classes, without first choosing a primitive on individual boundary circles. It uses the base curve. For the original three-dimensional base H⁴_c of a kernel is generally not coinvariants. This is where the change of pencil enters, and the price is the higher fiber degree.

## 4. A correction with zero trace and unit obstruction

Let H be the subgroup of π₁(U) fixing v mod n. The obstruction to lifting η v_n through multiplication by n lies in

    H²_c(C_n°,W) = W_H,

the coinvariant quotient over R. Here W_H is killed by n since T_i^n belongs to H and its displacement image contains nδ_i. In fact

    W_H ≅ A     via     [x] ↦ (v,x) mod n.

For the proof consider two chosen cycles with unit pairing. Their transvections generate the elementary symplectic plane group mod n, acting trivially on its complement. Put a_i=(v,δ_i). The primitive direction a_j δ_i−a_i δ_j is orthogonal to v. Its unit transvection modulo n therefore has a lift in H. Applied to a vector pairing to 1 with that direction it makes the direction zero in W_H, because nW already vanishes there. Thus [δ_i]/a_i=[δ_j]/a_j. The graph of nonzero pairings is connected. Otherwise the spans of different components would split the variable space orthogonally, each preserved by all generating transvections, contrary to the single orbit property. The unit pairing graph is the same by the choice of ℓ. Hence one generator suffices. Pairing with v proves the isomorphism. Even without this connectivity argument the following correction can be made at several punctures using the spanning δ_i.

Choose the puncture over critical value i obtained by following the chosen path on the v sheet. Its inertia orbit has length n since a_i is a unit. Let e_i∈H¹_c(C_n°,A) be the boundary of the scalar 1 on this end and zero on all others. One may use the exact sequence for a compact surface with small open disks removed, relative to its boundary. There are two different computations.

* Downstairs the boundary value of the transfer is

      Σ_{j=0}^{n−1} T_i^j v = n v + ε_i n(n−1)a_i δ_i/2 = 0 mod n.

  Thus Tr(e_i v_n)=0 even in compact cohomology. Oddness is used here.
* Upstairs the Bockstein of e_i v_n is the class in W_H, up to the boundary orientation sign, of

      (T_i^n v−v)/n = ε_i a_i δ_i.

  Indeed first take the coefficient Bockstein of the invariant vector on that boundary circle, using its integral lift v and monodromy T_i^n. Then take the relative connecting map, which is quotient to coinvariants under oriented duality. Exchanging connecting maps contributes at most a sign. Pairing with v gives ±a_i² mod n, a unit.

Subtract a scalar multiple of e_i from η to cancel the Bockstein of η v_n. The result still maps to the prescribed compact class. It has the same image on the compact curve since the boundary class dies there. If an odd representative is desired, project the scalar correction to its negative part under the sign involution. The product with v_n then projects to the invariant part under that involution, and preserves the zero obstruction and the trace.

This yields η_n and a lift x₀∈H¹_c(C_n°,W) of η_n v_n. The scalar η_n itself lifts to integral compact degree one because the next compact cohomology with constant integral coefficients is Z. The product calculation is needed because v_n alone need not lift.

## 5. Exact integral trace and compatible levels

The argument of §§3–4 applies to **every** a∈H¹_c(U,W). For the fixed cover C_n° the trace of x₀ agrees with a modulo n. The coefficient exact sequence identifies the kernel of reduction upstairs or downstairs with the multiples of n in the respective integral group. Thus the cokernel of integral trace satisfies M=nM. It is a finite type module over the local ring R, hence zero. In particular if Tr x₀−a=n y, take an integral preimage z of y. Then

    x_n = x₀ − n z

has the exact trace a and retains the specified product modulo n. No degree denominator and no division of a cohomology class by a nonunit on a cover is needed.

For a simultaneous tower work over Z_ℓ. At each level take the set of pairs (η_n,x_n) satisfying the two equations of §1 with fixed a. The set is compact and nonempty, using finite generation and the result over R. Under the finite maps of open curves send x by trace and η by trace after reduction. These maps preserve the equations by the projection formula and compatibility of v_n. For any finite list of levels a pair at the highest one supplies the lower pairs by trace. The finite intersection property in the product of the compact sets gives a compatible sequence. This proves existence without claiming uniqueness. Apply the construction on a basis for simultaneous linear choices.

The integral return is realized relative to the actual pencil. Lift x_n by compact Leray on the pulled-back smooth family, extend by zero in cohomology to a smooth compactification resolving the map to Y and push. Equivalently first trace on the open family. Proper functoriality of compact supports and the edge map give the same answer after primitive projection by §2. This is a topological lift, with its coefficient ring specified above.

## 6. A pair on a compact algebraic curve that reads the target

Let η̄_n be the image of η_n in H¹(C_n,A). For a second input β put

    b_n(β) = −(v_n, p_n* a(β))_W

using pullback of the compact class, followed by the map from compact supports to the compact curve. The projection formula and §2 give

    ∫_{C_n} η̄_n(α) ∪ b_n(β) = ∫_X αβ   mod n.

Both sides use the complex orientation. Identifying A with roots of unity by a primitive root gives two n-torsion line bundles on the compact curve. Their alternating pairing in additive coordinates is the displayed cup product. For α of unit square both bundles have exact order n, and together give a quotient of the fundamental group onto A². Indeed the two dual evaluations on their Poincaré dual cycles give an invertible alternating matrix. This gives a genuine connected unramified cover of the compact curve of degree n².

There is a simultaneous version. The b classes are isotropic. To see this, the symmetric moment

    B(x,y)=Σ_{u∈O_n} (u,x)(u,y)

is invariant under every T_i. Comparing B(T_i x,T_i x) and B(T_i⁻¹ x,T_i⁻¹ x) with B(x,x) gives B(x,δ_i)=0 for every x with (x,δ_i) a unit. Such x span, as seen by taking one unit vector and adding its orthogonal hyperplane to it. Hence B=0. Integrating the two contractions over the cover gives zero by this orbit sum. On a basis of P_R the mixed block between the η̄ and b families is the unimodular primitive intersection matrix. Since the b block is zero, the two families together span a nondegenerate free summand of rank twice the primitive rank in H¹(C_n,A). In particular no prescribed primitive direction disappears from this compact pairing. This is a finite coefficient assertion, not a Hodge embedding between different weights.

## 7. Exact remaining geometric obligation

This pays compact evaluation, the product Bockstein, and lossless return for one actual pencil on every X. It changes the geometric object that still needs support. The compact class x_n lives on the pulled-back **threefold family** through its degree-one edge. The line bundle on C_n by itself cannot supply a codimension-two cycle on that family. The residue correction in §4 visibly cannot create this cycle either, since its image on the compact curve is zero.

For instance, a sufficient next result at these levels would be actual compactly supported classes on the pulled-back open family whose integral images on the compact model are supported on proper algebraic subsets, and whose compact degree-one edges agree with x_n modulo n up to classes of zero projected return. The proper push must land on a proper subset of X, as it does for a generically finite map between these fourfolds. Under source silence the prescribed rational α restricts to zero on every such proper image by the joint grade-one and strictness argument. It therefore pairs to zero with each **integral** supported return, including over R. But the projected pairing would be α² modulo n, a unit. This is why the integral support requirement remains essential. Neither the existence of a torsion line bundle nor the exact topological lifting theorem asserts it.

The [reproducible checks](2027-01-02-astra-src02-compact-vector-check.py) enumerate seven small symplectic examples, including prime powers where the orbit degree vanishes modulo ℓ. They test the plane sign, transvection cancellation, vanishing moment, trace and divided local displacement. The proof above uses the actual pencil representation and does not extrapolate the enumeration.
