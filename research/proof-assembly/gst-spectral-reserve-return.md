# An α-dependent algebraic source and the exact range of its returns

This is a proposed proof on paper in the framework of HC-PROOF. It uses the owner's three spaces, the October spectral module, the November pure-degree construction and the repository's cycle operations. The two new Lean files check specific identities identified below. Universal GST remains open.

## What the construction does

Start with an arbitrary original smooth projective complex world $X$, a positive weight $p$, and the prescribed rational $(p,p)$ class $\alpha$. Work on one connected component at a time. No cycles representing $\alpha$ are supplied on any world.

1. Construct a smooth algebraic world $W$ over the affine replacement $J$ of $X$ and a bundle $B$ on $W$. A sheet exchange negates the entire positive Chern character of $B$. Its weight $p+1$ part recovers exactly $\alpha$ by a two-dimensional topological read.
2. Replace that read by explicit polynomial equations wherever the selected spectral factor separates. These equations tolerate repeated roots. They yield an actual cycle on $X$ for each globally separated block.
3. Compute the image of **every** rational algebraic correspondence of codimension two in $W\times Q$ proper over $J\times Q$, where $Q$ is the affine quadric surface below. In particular, a connected spectral scheme gives zero in every positive weight for this type of return. This conclusion includes nonlinear incidence constructions whose composite has the stated degree, base and properness.

The last result gives a precise limit on attempts to force the local read through a global proper correspondence. It does not exclude a different world, a contribution at infinity, or a correspondence that changes the base.

### Repository inputs

* [The owner's α-first instruction](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/records/2026-11-12-user-source-birth-correction-alpha-first-native-gluing-execution.md) requires creation before navigation.
* [November 3, pure-degree lemma](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_selected_block_excess_and_integrability_2026_11_03.tex#L139-L178) gives the bundle, complement and regular approximation. Its subsequent Grassmann calculation treats selected invariant subspaces.
* [October 23, equations 63 and 64](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_alpha_deligne_integral_fold_kgersten_source_birth_2026_10_23.tex#L2420-L2513) give the module and its free direct image. The same file uses affine-bundle invariance, supported operations and proper Riemann–Roch.
* [November 13, affine quadric](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_20261113_affine_middle_holomorphic_Bott_birth_and_projective_origin_algebraization_gate.md) supplies the sphere model. [DOT's distribution calculation](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/proof-assembly/gst-fermat-distribution-residue-and-three-prime-source.md) illustrates why an actual cut needs a coefficient calculation. No CM theorem is used here.

## 1. Actual source before any return

Use the repository's Jouanolou replacement $q:J=\operatorname{Spec} R\to X$. Denote its dimension by $n$. Choose a compact core $K$ detecting cohomology, for example the image of a continuous section of the affine bundle. Use the November construction to obtain a projector $P$ with image $F$ and complement $G$ such that

$$
 F\oplus G=\mathbf C^N,\qquad \operatorname{ch}(F)=r+\mu q^*\alpha,\qquad
 \operatorname{ch}(G)=N-r-\mu q^*\alpha,\quad \mu>0.
$$

Choose its regular matrix approximation $A$ close enough on $K$ that $\lambda I-A$ stays invertible along $|\lambda-1|=1/2$ throughout the straight-line homotopy to $P$. This follows by taking the approximation error below the reciprocal maximum inverse norm on that compact contour. Define

$$
 d(\lambda)=\det(\lambda I-A),\quad S=V(d)\subset J\times\mathbf A^1,\qquad
 W=\{(x,\lambda,z,b):z(1-z)=d(\lambda)b\}.
$$

$W$ is smooth over $J$. At a zero of $d$, $z$ is 0 or 1 and $1-2z$ is a unit there. Elsewhere the derivative in $b$ suffices. The exchange $\sigma(z)=1-z$ fixes the base, $\lambda$ and $b$. The two disjoint cuts $D_0,D_1$ over $S$ are each $S\times\mathbf A^1_b$.

Put $M=\lambda I-A$. Glue trivial rank $N$ bundles on $U_0=\{1-z\ne0\}$ and $U_1=\{z\ne0\}$ by $M$ from frame 1 to frame 0. On the overlap $d$ is invertible. The maps $M$ on $U_0$ and $I$ on $U_1$ define an injection $\mathcal O_W^N\to B$. Indeed $d$ is regular because the equation of $W$ is monic up to sign in $z$ over $R[\lambda,b]$. The cokernel is the spectral module $\mathcal M=\operatorname{coker}M$ on $S$, extended in $b$ and pushed from $D_0$. The adjugate kills the cokernel by $d$, and $z=db/(1-z)$ on $U_0$.

The cokernel of the global square matrix $M$ on the trivial bundle over $W$ splits into this sheaf and its exchange on $D_1$. Its two-term free resolution has class zero. Consequently

$$
 \sigma^*([B]-N)=-([B]-N),\qquad
 \sigma^*\operatorname{ch}_k(B)=-\operatorname{ch}_k(B)\quad(k>0).
$$

This is an actual algebraic class $\gamma=\operatorname{ch}_{p+1}^{CH}(B)/\mu$. It has a projective extension if needed. Close the graph of $W\to X$ in a projective compactification over $X$, resolve away from the smooth open, and close the components of a cycle representing $\gamma$. Restriction to $W$ recovers $\gamma$. The extension alone supplies no return to $X$.

## 2. Exact two-dimensional read

Use two unit disks with polar coordinate $\rho e^{i\theta}$, identified at the boundary. On both put $\lambda=1+\rho e^{i\theta}/2$. By compactness there is a common $\rho_0<1$ so that $d$ has no zero on the closed annulus $\rho_0\le\rho\le1$ over $K$. Let $l$ vanish for $\rho\le\rho_0$ and rise linearly to $1/2$ at the outer circle. Take $z=l$ on the first disk, $z=1-l$ on the second. Set $b=0$ on the inner disks and $b=l(1-l)/d$ on the annulus. These formulas agree on the equator, satisfy the equation of $W$, and give a continuous map $\Phi:K\times S^2\to W$. Exchange reflects the two hemispheres.

The pulled-back bundle has transition $M$ on the equator. The chosen homotopy replaces it by $(\lambda-1)P+\lambda(I-P)$. The first scalar winds once. The second contracts to $1$ without crossing zero. With $L$ the line glued by $e^{i\theta}$ and $h=c_1(L)$ normalized to integrate to $1$, the pullback is topologically isomorphic to $(F\boxtimes L)\oplus(G\boxtimes 1)$. Hence

$$
 \Phi^*\operatorname{ch}(B)=N+(r+\mu q^*\alpha)h,\qquad
 \int_{S^2}\Phi^*\operatorname{cl}(\gamma)=q^*\alpha|_K.
$$

This computation works even for a rational even class outside the Hodge subspace. It cannot by itself certify algebraic descent. It does produce the mixed class on a smooth algebraic world from the prescribed input, in arbitrary dimension.

## 3. Polynomial selection and the exact coefficient

Use the constant quadric $Q=\{Z(1-Z)=uv\}$ and the line $\ell=\{u=Z=0\}$. Its class generates $H^2(Q,\mathbf Q)$. In the real sphere model $Z=(1+t)/2,\ u=(x+iy)/2,\ v=\overline u$ the line meets the sphere transversely once. Orient the generator by this intersection.

For any monic factorization $d=gh$ with $ag+ch=1$ in $R[\lambda]$, set

$$
 T_g=\{Z(1-Z)=g(\lambda)v\},\quad
 f:T_g\longrightarrow J\times Q,\quad u=g(\lambda).
$$

Here $g$ has positive degree. The map $f$ is finite free by monic division and $T_g$ is smooth by the derivative check above. Define $\psi:T_g\to W$ by keeping $x,\lambda$ and putting

$$
 z=ag+chZ,\qquad b=ac(1-Z)+c^2h v.
$$

The exact error is $z(1-z)-ghb=(ch)^2(Z(1-Z)-gv)$. Moreover

$$
 g=gz+c(gh)(1-Z),\qquad Z=z-ag(1-Z).
$$

Thus the ideals $(d,z)$ and $(g,Z)$ agree on $T_g$. This calculation includes nilpotents. It is the content of the Lean equations in GSTSpectralReturn, with the coefficient $c$ named $b$ in Lean.

Let $F_g=\ker g(A)$ in $R^N$. The complementary operators $ch(A)$ and $ag(A)$ here mean evaluation of **products of polynomials** $c h$ and $a g$, respectively. They split $R^N$ by Bézout and $d(A)=0$. On $T_g$ the map of trivial sections into $\psi^*B$ stays injective since $d$ remains regular. The cokernel on the cut is $\mathcal M/g\mathcal M$ extended by the free variable $v$. Indeed the pulled-back presentation is supported where $(g,Z)=0$, and restriction there presents this very quotient. Under polynomial division $\lambda$ acts by $A$ on $R^N$. The quotient $R^N/g(A)R^N$ identifies with $F_g$ by the projector $(c h)(A)$. Hence in the coherent group

$$
 f_*([\psi^*B]-N)=[F_g\boxtimes\mathcal O_\ell].
$$

Both smooth hypersurfaces $T_g$ and $J\times Q$ have the same stable tangent class pulled from $J$ plus two trivial directions. The Todd factors in the repository's proper Riemann–Roch formula cancel. The normal line of $\ell$ is trivial since $\ell$ is an affine line. Thus for each $p>0$

$$
 f_*\psi^*\operatorname{ch}_{p+1}(B)=
 \operatorname{ch}_p(F_g)\boxtimes[\ell].
$$

This is an algebraic calculation. The corresponding original cycle is $(q^*)^{-1}\operatorname{ch}_p^{CH}(F_g)$ by affine-bundle invariance. Using $g=d,h=1$ gives the full free module and zero in positive degrees. Over a neighborhood of $K$ the separated analytic factor gives the desired block locally. Its coefficients need not be regular on all of $J$.

## 4. Exact range for proper returns over the same base

Write $S_i$ for the connected components of $S$. Each is finite flat over connected $J$ as a direct summand of the monic algebra. On its locally free algebra take the characteristic polynomial $g_i$ of multiplication by $\lambda$. Then $d=\prod_i g_i$. On each geometric fiber the supports of different summands are disjoint subsets of the affine line. Consequently the pairwise resultants are units, and the factors are coprime over $R$. The map $R[\lambda]/g_i\to\mathcal O(S_i)$ is a surjection by construction and an isomorphism by equal local ranks. Write $F_i=F_{g_i}$.

For a rational cycle $C$ of pure codimension two on $W\times Q$ whose support is proper over $J\times Q$, pull the class of $B$ from $W$, intersect with $C$, and push on its support to $J\times Q$. Call the coefficient of $[\ell]$ in degree $2p+2$ of this Betti result $R_C$. This is the component in $H^{2p}(J)\otimes H^2(Q)$. All cohomology here is rational.

**Claim.** The exact set of such $R_C$ is

$$
 \left\{\sum_i m_i\,\operatorname{ch}_p(F_i):m_i\in\mathbf Q\right\}.
$$

In particular if $S$ is connected the output vanishes for every $C$ in this class of correspondences. The proof uses the compact support of the intersection in the $b$ direction. Ignoring that support would give an invalid ordinary push along an affine line.

**Step A. Reduce the input to cycles on $S$.** The positive Chern character vanishes off $D_0$ by the injection of Section 1. Chow localization and affine-line invariance give a representative of $\operatorname{ch}_{p+1}(B)$ as a sum of pushes of $T\times\mathbf A^1_b$, for cycles $T$ of dimension $n-p$ on $S$. We do not assume this representative is unique. For each term resolve its reduced integral $T$ by a proper birational map $\widetilde T\to T$ and use the proper push of the fundamental cycle. Thus the argument also works for singular or nonreduced $S$. If $n-p<0$ the group in question is zero.

**Step B. A coefficient constant on each connected component.** Take the Betti class of $C$ with support in $|C|$ in degree four, and restrict it to $S\times\mathbf A^1_b\times Q$ using $D_0$. Its support there is proper over $S\times Q$. Indeed the restriction is a closed intersection over $J\times Q$ and the map to the separated space $S\times Q$ over that base has closed graph. In the compactification in $b$ the support is therefore closed and disjoint from infinity. Extend the supported class by excision to $S\times\mathbf P^1_b\times Q$, forget support, and integrate over $\mathbf P^1_b$. This gives a class $\theta_C\in H^2(S\times Q)$. All these operations commute with pullback in $S$. For excision this follows from the very same open containing the support after base change, and for integration it is the projection onto the projective-line coefficient.

Since $H^1(Q)=0$ and $H^2(Q)=\mathbf Q[\ell]$, the coefficient of $[\ell]$ is in $H^0(S)$, a single scalar $m_i(C)$ on each $S_i$. It can be computed by restriction at any one point of that connected component. In particular it cannot jump at a multiple spectral root.

**Step C. Evaluate on the original representative.** For a term over $T\subset S_i$, pull back the supported class to $\widetilde T\times\mathbf A^1_b\times Q$. The projection formula for the proper map to $W\times Q$ on that term identifies the result with the restriction of $\theta_C$ capped with $[\widetilde T\times Q]$, then pushed along $\widetilde T\to J$. This last map is proper since $S\to J$ is finite. The $[\ell]$ coefficient is therefore $m_i(C)$ times the class of the push of $T$ to $J$. Summing gives $R_C=\sum_i m_i(C)\beta_i$, with $\beta_i$ independent of $C$ for the chosen representative.

**Step D. Recover each coefficient independently.** Let $C_i$ be the image cycle of $(\psi,f)$ for $g=g_i$ from Section 3. It is proper over $J\times Q$ by finiteness. At a point $s$ of $S_j$ with $j\ne i$, $h(s)=0$ and $z=1$ on this image. It misses $D_0$. For $s\in S_i$ the restricted intersection in $\mathbf A^1_b\times Q$ is $u=Z=0,\ b=c(s)^2h(s)v$. It has coefficient one. In the charts at $z=Z=0$, the two equations are $u-g(\lambda)=0$ and $b-ac(1-Z)-c^2 h v=0$. On the fixed fiber the coordinates $u,b$ give unit triangular derivative, even when the root is multiple. Projection in $b$ maps that graph isomorphically to $\ell$. Thus $m_j(C_i)$ is the Kronecker delta. Section 3 identifies $\beta_i$ with $\operatorname{ch}_p(F_i)$. This proves the range claim in both directions. When there is one component, its bundle is $R^N$, proving the asserted cancellation.

### Consequence for the proposed universal proof

The α-dependent mixed class is present even if no global polynomial separates its two local sectors. When $S$ is connected and $\alpha\ne0$, the two-hemisphere read cannot be implemented by **any** proper cycle of the indicated dimension over $J\times Q$. This is stronger than failure of a chosen polynomial projector. It says nothing against operations with new boundary contributions, or against birth on other GST worlds. I have no proof that the approximation can always be chosen to separate the required class globally, or that the boundary can always supply the missing component for a rational Hodge input.

## 5. The graph and the reserve

The [graph column law](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTHZColumnsGraphExotic.lean#L333-L377) uses the corrected ship $(1-E)S$. For the specific [navigation defect](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTExoticDefectOperator.lean#L104-L122), the successors have coefficients $\kappa_i\kappa_{i+1}$. A permutation fixes the constant read. If the satellite law holds on columns whose rational combinations include that read, then $E1=0$. Every successive coefficient vanishes. Thus $E=0$ in every rank. This concerns the stated successor operator. The structure field allowing an arbitrary nilpotent operator is more general.

To see why the constant is available in the budgeted application without $hZ$, take the subspace spanned by the receipt columns, its inclusion as the read map, and each column with its membership proof. The matching equation for this auxiliary inclusion is reflexive. [The budget theorem](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTOwnerBottSupportLanding.lean) now proves surjectivity of the inclusion from the budget, triangularity, carry and projection hypotheses. This is a proof about reads only. The Lean theorem batch_rigidity starts at the explicit constant combination.

**A repair in the owner's channels.** Take $c=n+1$ visible channels and $n$ reserve holes. Interleave the visible and reserve streams $(x,y)$ with zeros beyond their allotted lengths. Let $T$ discard the first entry, let $S$ permute the visible entries fixing the last and all subsequent entries, and set

$$
 E(x,y)=(y,Tx),\quad w(x)=(Sx,Sx-x),\quad L(x)=w(x)-Ew(x).
$$

This is the fully live successor on $2c-1$ holes. The first coordinate of $L(x)$ is exactly $x$. Its last possible surviving wave is at $2c-2$, and the next wave vanishes. For $c=1$ the operator vanishes immediately. The defect charge is

$$
 \delta(x,y)=y-(Sx-x-TSx).
$$

It satisfies $\delta(0,y)=y$, $\delta(Ew(x))=\delta(w(x))$, and $\delta(x,y)=0$ precisely when $L(x)=(x,y)$. This is a genuine detector of errors in the reserve. Its kernel is a graph of reads. Identifying that graph with the image of actual algebraic cycles would require a further geometric proof. The connected-spectrum calculation above explains a case where the proposed new world cannot do this by a proper return of the stated type.

## Verification and exact remaining obligation

GSTReserveReturn.lean checks the two read calculations, exact termination, survival, physical channel bounds, exact charge and carry. GSTSpectralReturn.lean checks the polynomial identity, the two cuts on arbitrary commutative test rings and the complementary module decomposition. The construction of the bundle, the topological test, Riemann–Roch and the supported correspondence calculation are paper arguments. They have not been checked by Lean.

The required goal is still GSTHodgeProofSpine.GSTHypothesis on the canonical genuine family. The missing original-world construction must give actual cycles for arbitrary prescribed Hodge inputs, and the strict one-word orbit must be proved on that family. None of the charge identities supplies such an input. No matching column, geometric surjectivity, or universal theorem is claimed here.
