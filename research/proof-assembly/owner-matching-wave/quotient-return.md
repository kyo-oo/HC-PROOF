# GST mixed-wave finite quotient birth (same original target)

## Existing owner inputs, no new classical source theorem

Use `GSTFiniteDominantAllCodimensionDescent.lean`, the original owner `GSTCardinalConnectedNavigation.lean`, the finite-group free-action quotient construction already used in `gst-affine-cover-ramification-localization.md`, and the actual diagonal/CM graph primitives of `GSTPrimitiveProductTowerStabilization.lean`. We combine the new mixed primitive frame with an exact finite quotient action. The scheme and actual Betti transfer facts have their original geometric hypotheses; the new formal module checks algebraic return identities separately.

## 1. Free cyclic birth of a nonsplit presentation

Fix m>=2 and any positive-genus elliptic curve E, with actual algebraic group law as in the owner's CM modules. Write S=E×E and X=S^m, with factor coordinates s_0,...,s_(m-1). Choose an actual point tau∈S of exact order m, available in the branch's elliptic torsion worlds. Define the one genuine affine permutation event

    g(s_0,...,s_(m-1))=(s_(m-1)+tau,s_0,...,s_(m-2)).

Its m-th iterate is translation by the same tau in every slot. Its order is m²: if g^k is identity, its permutation on the blocks forces m|k, after which the translation forces m²|k. More strongly its cyclic group of order m² acts freely. If 0<k<m² and g^k fixes some point, put d=gcd(m,k). Applying the fixing operator m/d times forces the same point fixed by the diagonal translation by (k/d)tau. A nonzero translation has no fixed point (cancel the point using the group law), so m divides k/d. For every prime l|m, write a=v_l(m)>0 and b=v_l(k). Since v_l(k/d)=b−min(a,b)>=a, one has b>=2a. Thus m² divides k, contradiction. This proof is elementary divisibility and group cancellation; it does not assume a primitive cohomological representation.

The existing finite free-action quotient construction gives an actual smooth projective quotient Y=X/⟨g⟩ with finite étale cover q of degree m². Even though the cover is a product, the quotient chart is the original destination Y, and no replacement of its Hodge data is allowed. We do not claim the quotient is never isomorphic to a product. The semidirect affine construction supplies it without assuming a split product presentation of Y.

## 2. Genuine mixed primitive frame on the cover and its descended source sector

In each block let W be the actual coordinate-plus-graph algebraic sector of §9 of proof.md. Its degree dimensions are (1,2+r,1), where r=1 for the universally available diagonal graph on E×E or r=2 in the owner's Gaussian CM case. The polarization h=x_1+x_2 acts by raising, graph factors freeze in middle weight. The full mixed sector is W^⊗m. Its explicit primitive basis in every weight comes from freezing graph factors and globally matching active slots, as already proved. Translation of an elliptic curve acts trivially on Betti cohomology: along any continuous path from the origin to tau, translation gives a homotopy from the identity, a direct consequence of the group law. Therefore g acts on this graded sector precisely by cyclic block permutation, not by a formal unknown Hodge matrix. The action preserves the total polarization H and commutes with both local graph birth/death operators U,D.

An ample class on Y pulling back to an integer multiple of H is supplied by the norm of the original ample bundle on X: the pullback tensor product of all translates has numerical class m²H. Equivalently use the existing finite-cover ample invariant sum and descent. Hence primitive classes on the invariant sector descend to actual primitive classes on Y: the pullback is injective by the owner's push-pull degree law; and the primitive power of the descended polarization pulls back to the corresponding nonzero multiple of the primitive power of H.

For each actual primitive wave cycle Z on X, define its finite group average and its genuine original-Y return:

    Z_av = (1/m²) sum_{a=0}^{m²−1} g_*^a Z,
    R(Z) = (1/m²) q_* Z.

The actual finite-cover pull-push class identity gives

    q^* cl_Y(R(Z)) = (1/m²) sum_a g_*^a cl_X(Z)=cl_X(Z_av).

This is not an assertion that Z itself must be invariant. Averaging all spanning primitive packets spans the invariant primitive subspace, since an invariant class is fixed by the averaging map. Thus the explicit proper-push cycles R(Z), selecting a basis by their independently computable invariant primitive rank, give actual algebraic source cycles on the original quotient Y. No source for a prescribed class on Y has been assumed as a premise. At other weights the same return produces the entire descended mixed native sector, not only middle.

## 3. Exact invariant primitive rank via world-cycle trace

For the cyclic permutation g^a on m blocks let d=gcd(m,a), c=m/d. Its permutation consists of d cycles, each length c. A basis vector of W^⊗m contributes one to the trace precisely when its block-address labels are constant on each such cycle. All our classes are in even real degrees, so permuting these basis tensors creates no negative sign. The trace-generating polynomial of this action is exactly

    T_a(t) = (1+(2+r)t^c+t^(2c))^d.

Because g^m acts trivially on this sector, average the m permutation variations rather than m²:

    J_m(t) = (1/m) sum_{a=0}^{m−1} T_a(t).

The coefficient at k is the invariant degree-k dimension; one can prove this without a character theorem by counting actual orbits of the finite block basis. Indeed the sum over all powers of their fixed-label counts counts exactly m pairs (word,power fixing it) per orbit. Averaging also preserves the recursion of proof.md: in each degree k<=m, D is onto the previous degree on the whole mixed sector, hence onto on the invariant sector (average any preimage). As primitive equals kernel D there, the original-Y primitive source rank at weight k is at least

    [t^k] J_m(t) − [t^(k−1)] J_m(t).

Every term in that rank has an actual geometric source: its lift is a finite sum of independently constructed mixed primitive waves, and its return is their proper pushforward divided by the cover degree. Pullback injectivity preserves independence. This extends the recursively constructed sectors to actual smooth quotients of unbounded dimension. It does not assert these sectors exhaust Y's true rational Hodge space for arbitrary E,m.

## 4. Exact single-fold landing status

The earlier matching folded action is an ordinary Chow correspondence. On Y the strict `FiniteClosedCorrespondence` category still requires independent individually realized letters. For the above explicitly descended source frame, the actual dual probes descend by the same averaging transfer whenever the restricted pairings are nondegenerate (the primitive invariant part is nondegenerate for the positive signed primitive pairing). The existing branch strict rank-one construction `universal-strict-converse.md` then supplies the mathematical strict-word action on these source frames with no new source theorem; `GSTHodgeOrbitFrontier.weight_of_realized_span_cyclic_fold` handles the exact formal span-to-word step given its genuine realization premises. This note is a source result, not a new fully typed global strict certificate.

These quotient targets are genuinely outside the abelian-product class for m>1. The finite-cover rational degree-one cohomology is the invariant subspace (the pull-push average gives the reverse inclusion onto invariants). On H¹(X,Q)=⊕_j H¹(S,Q), g is the block permutation, since translation is homotopic to the identity. Its invariants are the diagonal copy of H¹(S,Q), dimension four. Hence b₁(Y)=4 while dim_C(Y)=2m. An abelian variety of that dimension has b₁=4m; therefore this original quotient is **not an abelian variety**, in particular not a product of elliptic curves. This conclusion needs no assertion that Y admits no other type of product decomposition.

## 5. Full original strict GST on every weight of the CM affine quotient family

There is a stronger actual-family result than the lower-bound sector in §§2–3. It uses the **existing owner CM pairing-generation mathematics** (`GSTLawStackRound35.lean` supply model and its accompanying `research/derivations/GST_cm_pairing_generation_round35_2026_11_03.tex`, together with the true CM graph divisor classes of `GSTPrimitiveProductTowerStabilization`). In the same original Y construction take E to be any CM elliptic curve, with a nonreal algebraic endomorphism eta. For simplicity Gaussian eta=i, but the argument works in every imaginary quadratic order. This section does not introduce a new classical algebraicity theorem.

### 5a. Full source frame, not only the previously counted sector

Let n=2m. On the cover E^n, over the CM field or over C the two eigenspaces of eta on H¹(E) are its + and − Hodge lines. Each degree-(p,p) monomial of the exterior coordinate algebra contains p plus and p minus letters. Pair each plus with one minus. At the same factor, the pair is a scalar multiple of the factor point divisor. At different factors, the pair lies in the span over the CM field of the two **actual** graph-divisor classes of 1 and eta after subtracting their two coordinate divisor components; their 2×2 coefficient determinant is nonzero because eta and its conjugate differ. This is the owner's Round-35 CM pairing-generation calculation, with actual graph sources (not the formal `True` fields in the scaffold). Multiplying the p actual pair sources gives the whole monomial. Thus the finite rational products of the actual graph/coordinate divisors span the entire genuine rational Hodge space of the cover: complexification has full span and the source span is rational. No unknown class is a generator of this frame.

Apply §2's quotient return to the *full* cover native frame in each weight, not just its primitive graph sector. Since q^* identifies the genuine quotient Hodge fiber with the invariants under the deck action (push-pull gives the reverse inclusion), the pushforward of this frame spans every rational Hodge class on Y. For the finite basis select a rational independent sublist after return. This proves actual source existence on Y, including every primitive direction, for this complete infinite CM quotient family.

### 5b. One individually strict forward graph on the original quotient

We now avoid the ordinary exterior-product correspondence entirely. Let P be cyclic block permutation on each of the two sets of m E-coordinates. Choose two endomorphisms of E^m of the form

    F_1 = I + m sum_{j=0}^{m−1}(a_j+eta b_j) P^j,
    F_2 = I + m sum_{j=0}^{m−1}(c_j+eta d_j) P^j,

with integer coefficients. Their direct sum F on E^(2m) commutes with block permutation and is congruent to identity modulo m; hence it fixes the actual order-m translation mark. It follows directly that Fg=gF on the cover. If F is an isogeny it descends to an actual finite endomorphism f:Y→Y: equivariance gives the quotient morphism; properness and finiteness of the fibers follow from finiteness of F and the cover. In particular the graph of f in Y×Y is a closed immersion with **left projection an isomorphism**. This is an individually genuine strict graph letter of the exact branch `FiniteClosedCorrespondence`, unlike a positive-dimensional exterior-product fiber.

The original owner's radix/dense-parameter spectral ideas give a single such F with simple spectrum on EVERY Hodge degree at once. Here is a completely finite construction, without a new group irreducibility theorem. Over C let ζ range over the m-th roots of unity and diagonalize the cyclic shift using the independent Fourier vectors (their distinct-root Vandermonde matrix is invertible). On the + and − Hodge eigenspaces the first block's eigenvalues are

    lambda_(1,+,ζ) = 1+m sum_j(a_j+eta_+ b_j) ζ^j,
    lambda_(1,−,ζ) = 1+m sum_j(a_j+eta_- b_j) ζ^j,

and analogously c,d for block 2. There are 4m eigenvalues in total. Treat the 4m integer parameters temporarily as independent **complex** formal variables. Since eta_+≠eta_-, the plus/minus coefficient change is invertible; evaluation at all m distinct roots is invertible too. Consequently these eigenvalues, simultaneously over all blocks and signs, are independent affine-linear functions: one can prescribe any list of 4m complex numbers at this stage. This is simply the same mixed-embedding density argument already recorded for CM matrices in the branch; the additional constraint F≡I mod m is an invertible affine change of variables.

For every Hodge monomial with p plus and p minus letters denote its eigenvalue product by mu_A,B. Form the explicit polynomial of the 4m parameters

    Q = (product of all lambda) × product_(distinct Hodge monomials M,N)(mu_M−mu_N),

including all 0<=p<=2m simultaneously and taking one factor per unordered pair. This polynomial is not zero: prescribe the 4m formal eigenvalues to be 2^(2^j), 0<=j<4m. Every subset of the eigenvalue list has a different product by the owner's binary radix uniqueness, and all are nonzero. Thus no factor vanishes at that complex specialization. A nonzero polynomial in s variables over an infinite characteristic-zero field cannot vanish on the integer grid {0,...,L}^s when each variable degree is <=L: induct on s, choose values of the first s−1 variables where a nonzero coefficient polynomial of the last variable does not vanish, then the last nonzero one-variable polynomial has at most L roots. Hence testing that finite grid (for instance use the total degree of Q as L) supplies actual integer a,b,c,d with Q≠0. This yields a genuine isogeny F, and on the cover every Hodge-monomial eigenvalue is distinct. Crucially we did not assign independent eigenvalues to a single actual integer parameter tuple by assumption: polynomial avoidance produces it.

Because g acts by block permutation on cohomology, it commutes with this spectral action. The invariant Hodge subspace therefore consists of a subset of these one-dimensional eigendirections. By q^* the same simple spectrum holds for f^* on the genuine Hodge fiber of Y. The genuine proper forward push f_* acts as deg(f) times the inverse of f^* by the finite degree identity already used in the branch; its eigenvalues are likewise distinct and nonzero.

For each live weight, let Z_0,...,Z_(s−1) be the explicit native source family on Y from 5a with span the genuine rational Hodge fiber. Choose ONE native seed

    Z(t)=sum_{j=0}^{s−1} t^j Z_j.

On each eigenline of f_*, projection of this sum is a nonzero polynomial in t because the actual Z_j span. Only finitely many integers make any projection vanish. Choose the first integer t that avoids all roots (the owner's shifted-wave finite collision avoidance law). Then every eigenline is present in the same native seed. Lagrange interpolation in the one eigenvalue list gives each eigencomponent as a polynomial in the one f_* applied to cl(Z(t)); the orbit span is the entire genuine complex Hodge fiber and therefore its entire rational form by rational dimension. The branch `GSTVandermondeKrylov` is the existing spectral-span core; the same proof over C applies and rationality descends. Dead weights use the zero seed. The original actual `graphRealized` construction supplies the native-to-Betti commuting graph action. Hence for every p there is a single genuine forward graph of f and one native seed meeting precisely the original `NativeGSTSingleFoldOrbitLaw` mathematics. This is a **mathematical GST-family discharge for these genuine CM affine quotients**, including every weight; the new canonical actual scheme/Betti Lean bundle has not been constructed, so it is not claimed as a kernel-checked term of the global `GSTHypothesis`.

This family is infinite in dimension, and for m>1 its underlying variety is not abelian by the b₁ calculation above. This final part uses the owner's actual CM graph sources, cardinal permutation wave, finite degree return, radix spectral uniqueness and fixed-seed cyclic construction; it does not invoke a new external algebraicity theorem, or change the strict word category. It does not imply the same source construction on every smooth projective variety.

## 6. Evidence and formal boundary

- `GSTOwnerAffineQuotientWave.fullSquarePeriod_of_div_gcd`, `fixedTwistedChain_impossible_before_return`: actual all-order arithmetic and abstract additive-group twisted-period proof, no finite enumeration assumption.
- `waveAverage_invariant`, `waveAverage_idempotent`, `waveAverage_primitive`: exact finite group projection and primitive preservation.
- `nativeQuotientReturn_pull_class`, `invariant_frame_return`, `actual_quotient_source_of_invariant_frame`: formal return of an independently constructed native cover frame to the actual destination cycle in the original quotient, given the genuine norm and injective pullback interfaces.
- `nonzero_on_affine_integer_grid`, `avoid_all_affine_spectral_zeros`: formal algebraic lattice avoidance, independent of any representation assumptions.
- Exact Python `quotient_check.py` checks 1,378,000 small order pairs and all averaged primitive packet ranks for m=2..6 at three primes. The count formula checked also through m=8 and independently in Wolfram through m=9.
- `spectral_quotient_check.py` produces explicit small Gaussian block-circulant integer coefficients and verifies all Hodge-monomial eigenvalue products exactly in integer cyclotomic coordinates, including 70, 924, 12,870 and 184,756 distinct eigenvalue products for m=2,3,4,5 respectively. The search is a finite audit only; the all-m proof is the nonzero polynomial and lattice argument above. No extra external Python dependency is required.
- The actual free quotient geometry, cover Hodge realization, CM graph divisor pairing, and strict forward graph interpretation are mathematical applications of the named branch interfaces. They are not newly constructed as fully typed Lean scheme instances. We preserve the original canonical hypothesis and its unrestricted source problem, with no assertion of universal source existence from the quotient example.

## 7. Broader strict source family: all free finite affine quotients of CM elliptic powers with abelian linear holonomy

The cyclic construction above uses no special property of blocks of size two. Replacing S by E^b for any b>=1 gives smooth projective quotients of dimension bm with b₁=2b, with the same free marked shift. In particular b=1 and m=N supplies a nonabelian original chart in **every complex dimension N>=2**, not only even dimension. All source and simple-spectrum steps extend by using b independent circulant polynomials in place of two.

There is also a rank-free version without choosing a cyclic block partition. Take A=E^n with E a CM elliptic curve and an actual free finite group of affine algebraic automorphisms

    h(x)=L_h x+t_h,

where L_h is a CM matrix automorphism. Assume only that the linear image {L_h} is abelian. The group itself need not be abelian. Let H be its finite deck group and Y=A/H the genuine smooth projective quotient.

**Mark reduction (new affine GST law).** Put M=|H| and T=sum_h t_h in the actual abelian point group. The composition identity t_(gh)=L_g t_h+t_g gives T=L_g T+M t_g. Choose a genuine division point a with M a=T (multiplication by M on the elliptic power is an isogeny, the same division operation used in the owner's torsion worlds). Translate the origin by a. The new mark is t'_g=L_g a+t_g−a, so M t'_g=0 for every g. This permits arbitrary initial affine marks without assuming they were torsion. The identity is an elementary finite group sum; its exact abstract additive-group version is checked in `affine_marks_torsion_after_recenter`.

**Independent spectral parameters.** Let K be the CM field and C_K={D∈M_n(K): DL_g=L_gD for every g}, the solution of a finite system of homogeneous linear equations over K. Take a rational basis D_1,...,D_s of this centralizer regarded as a Q-vector space. Multiply each basis element by a suitable positive integer to place every matrix entry in End(E); scaling does not change its rational span. Consider one actual endomorphism

    F=I+M sum_i z_i D_i,

with z_i integers. It commutes with all L_g, fixes all M-torsion translation marks, and therefore commutes with every affine deck action in the recentered chart. It will descend to Y if chosen nonsingular.

Over C the two CM embeddings separate the centralizer into the two independent matrix centralizers, because the centralizer is defined by linear equations and scalar extension commutes with their kernels. Each family of commuting finite-order L_g matrices is simultaneously diagonalizable: a finite-order matrix has distinct-root minimal polynomial (divides x^ord−1 in characteristic zero); its decomposition is invariant under all commuting matrices, then recursively decompose each remaining invariant eigenspace. Thus in each of the two complex centralizers there are arbitrary diagonal matrices in a fixed common linear-holonomy eigenbasis. This shows that a complex specialization of the independent parameters z_i can choose any desired list of 2n diagonal eigenvalues for the two H¹ Hodge halves, independently. No assumption of an actual complex diagonal matrix over the CM integer order is made.

On each (p,p) exterior space, form the discriminant of the ordinary cohomological F^* characteristic polynomial (a polynomial of the parameters because the exterior entries are polynomial in the entries of F). Multiply the discriminants across the finitely many live degrees and the determinant of F on H¹, ignoring zero/one-dimensional discriminants. At the independent diagonal complex specialization λ_j=2^(2^j), every relevant exterior monomial has distinct nonzero eigenvalue. Consequently the product polynomial is not identically zero. The exact affine-lattice avoidance theorem gives a single integer tuple z_i avoiding all degeneracies. The resulting genuine CM isogeny commutes with the full affine deck group and descends to a genuine finite endomorphism of Y.

Apply the existing complete CM pairing generation and native finite degree return exactly as in §5a, so the original quotient's Hodge fiber has an explicit spanning genuine algebraic source family at every weight. Restrict the one isogeny's simple spectrum to the invariant fibers, use the native finite polynomial seed avoidance, then the owner's Vandermonde cyclicity. This gives the original strict forward-graph GST law on this entire family of quotients, including non-cyclic abelian linear holonomy and arbitrary affine translations. All of this is a mathematical result of the existing geometry and the new affine/spectral combination; fully typed universal scheme/Betti integration in Lean is still separate. No reduction of an arbitrary smooth projective variety to such a quotient is asserted.

## Full cyclic quotient rank and integer seed

The *full* CM Hodge dimension is different from the restricted mixed-sector
dimension. For \(m\) blocks of \(b\) coordinates, let \(A_{p,r}\) count
\(p\)-element choices among the \(bm\) slots of residues \(0,\ldots,m-1\),
each repeated \(b\) times, whose sum is \(r\) modulo \(m\). The two CM
eigenchannels give the exact number of invariant paired monomials:
\[
h^{p,p}(Y)=\sum_{r\bmod m} A_{p,r}A_{p,-r}.
\]
Each is represented in the rational span of the descended source frame
by the preceding CM pairing argument. This uses the owner's residue
navigation and is independent of the earlier primitive-sector bound.
Dynamic programming adds a slot of residue \(s\) by adding the preceding
count \(A_{p-1,r-s}\). The exact count is implemented in
`quotient_check.py`; e.g. \(m=5,b=2,p=5\) gives 12,704 and
\(m=8,b=2,p=8\) gives 20,705,236.

The final seed no longer requires a generic rational choice as an informal
step. Lean theorem `native_seed_all_readouts` proves that for every
finite source matrix \(v_{ji}\) with a nonzero entry in every row,
there is one integer vector \(a\) such that
\[
\forall j,\quad \sum_i a_i v_{ji}\ne0.
\]
Use the nonzero polynomials \(p_j=\sum_i v_{ji}X_i\), multiply them,
and apply the affine integer grid theorem. With \(v_{ji}\) the readout
of descended cycle \(Z_i\) at the \(j\)-th simple graph eigenchannel,
\(\sum_i a_i Z_i\) is an actual rational algebraic cycle and is cyclic
under the graph operator by the existing Vandermonde orbit law.
