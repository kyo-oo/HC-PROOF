# Returning a full intersection through adjacent sheets

**Result.** The pairwise splitting obstruction in the October 22 derivation can be avoided on the original scheme. For a reduced proper intersection of $p$ divisors, a single cover gives independent **integral** control of all its components. The factors can be chosen with zero pushforward for every nonempty proper subproduct. This works for odd and even $p$.

**Scope.** This is a proposed geometric proof using operations already used in HC-PROOF. The accompanying Lean files check the equations, sheet elimination, coefficient calculation, and cancellation identities. They do not formalize the global scheme, Chow, or Betti arguments. Universal GST is open here.

## The precise change to the October construction

The [October proof, lines 708–814](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_nonlinear_antideck_chow_source_birth_2026-10-22.tex#L708-L814) puts a global square root of **every** branch on **every** divisor. On an integral pairwise intersection, two such roots differ by a constant sign. Reusing the first divisor as reference forces the same coefficient on all components of the final intersection.

Here each divisor relates just its two adjacent sheets. The middle relation $t_i=\zeta t_{i-1}$ can split over $W_i$ even when neither root separately descends to $W_i$. There is no common root on all the divisors to use as reference. This is a new deduction from the repository. The original obstruction remains valid under its own hypotheses.

## A direct test on the fivefold in the repository

Use exactly the [pairwise-integral test](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_nonlinear_antideck_chow_source_birth_2026-10-22.tex#L500-L648). Let

$$
 X=Q^4\times\mathbf P^1,\qquad
 x_0y_0+x_1y_1+x_2y_2=0,\qquad [u:v]\in\mathbf P^1 .
$$

Take $s_1=y_1$, $s_2=u y_2+v x_1$, $s_3=v$. The three pairwise intersections are integral. The full intersection consists of the planes $A$ and $B$ at $[1:0]$, distinguished by $x_0=0$ and $y_0=0$ respectively. Put

$$
 a=u(x_0+y_0),\quad b=u(x_0-y_0),\quad
 F=a^2+4u^2x_1y_1,\quad K=b^2+4uvx_1x_2 .
$$

These two branch sections have bidegree $(2,2)$. The exact three jumps are

$$
 F-a^2=4u^2x_1s_1,\qquad K-F=4ux_2s_2,\qquad b^2-K=-4ux_1x_2s_3 .
$$

Form the cover $t_1^2=F,\ t_2^2=K$ on $X$. Put $t_0=a,t_3=b$. On $W_i=(s_i=0)$ take the difference $D_i$ of the plus and minus sheets $t_i=\pm t_{i-1}$, using closures on the smooth resolved world as below. The two independent interior signs cancel in the product. Each generic point of $A$ has four lifts with total sign $-1$ per lift, and each generic point of $B$ has four with sign $+1$ per lift. Thus

$$
 f_*(D_1 D_2 D_3)=4([B]-[A]).
$$

Every singleton and pair has zero pushforward. This construction operates over the fivefold itself. The October flag calculation first passed to $v=0$ to construct its cover.

### A single graph and a prescribed target on this fivefold

Let $C=h^3\times[\mathbf P^1]$ for the quadric hyperplane class $h$. The repository's quadric basis and projective bundle calculation give the three weight-three directions $A,B,C$. The middle plane classes on the quadric add to $h^2$. Hence the full intersection supplies $A+B$, and the signed return above supplies $B-A$ after division by four. Together they give the actual rational cycle $B$.

Use the graph of the endomorphism swapping $x_0,y_0$ and squaring both projective-line coordinates. Its pushforward $N$ swaps $A,B$ since the point $[1:0]$ is fixed and the planes map isomorphically. It sends $C$ to $2C$ by the degree of the line map. These are genuine cycle actions, and the [graph realization rule](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L157-L178) is the required commuting square for the canonical data. The seed $Z=B+C$ has orbit

$$
 Z=B+C,\qquad NZ=A+2C,\qquad N^2 Z=B+4C .
$$

For $\alpha=a_0[A]+b_0[B]+c_0[C]$ let $r=(c_0-2a_0-b_0)/3$. An original-world cycle is

$$
 Z_\alpha=(b_0-r)Z+a_0 NZ+r N^2Z .
$$

This is a paper calculation for this specific chart. The Lean arithmetic uses these three columns. The threefold product and the graph have distinct roles. The product supplies a signed source and the graph supplies the orbit.

## General construction on an unchanged original scheme

Let $X$ be smooth projective over $\mathbf C$. Let $2\le p\le\dim X$. Write $W_i=(s_i=0)$ for effective Cartier divisors with proper reduced complete intersection $C=\bigcup_{j=1}^m C_j$ of pure codimension $p$. For clarity assume $m>0$, since the empty case has zero output. There is one proper generically finite map $f:Y\to X$ with $Y$ smooth projective, and integral divisors $D_{1,j},D_2,\ldots,D_p$ such that

$$
 f_*(D_{1,j}D_2\cdots D_p)=[C_j] .
$$

For each $j$, every nonempty proper subproduct has pushforward zero. The same $Y$ and the same last $p-1$ factors work for every $j$. Thus arbitrary integer coefficients are realized by varying just the first divisor. No connectedness of $Y$ is needed.

### 1. Make the adjacent branch equations

Use a power $q=2^r>p$ and a power $m'=3^s\ge m$ with $s\ge1$. The binary channel counts choices. The ternary channel marks components injectively by $h_j\in\mathbf Z/m'$. This is a geometric use of the separate binary and ternary observations in [GSTCardinalMixedRadixCapacity](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTCardinalMixedRadixCapacity.lean#L35-L79).

Perform the following construction for each order $e=q,m'$. The desired endpoint ratios $\epsilon_j$ are all $1$ for the counter and $\exp(2\pi i h_j/m')$ for the marker. Use the [conductor and high-twist construction](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_nonlinear_antideck_chow_source_birth_2026-10-22.tex#L89-L135) on $C$. For $L=\mathcal O_X(kH)$ sufficiently positive, take a section of the twisted conductor nonzero at every generic component. Multiplication by the componentwise constant $\epsilon_j$ on the normalization preserves the conductor. Lift the two sections to $a,b$ of $L$ on $X$. Then $b^e-a^e$ vanishes on the full scheme $C$ and both endpoints are generically nonzero there.

The map $\bigoplus_i\mathcal O_X(-W_i)\to\mathcal I_C$ given by the $s_i$ is onto. Choose $k$ in advance large enough that its fixed kernel twisted by $L^e$ has vanishing first cohomology, using the same high-twist step. We obtain sections $g_i$ of $L^e(-W_i)$ with

$$
 b^e-a^e=\sum_{i=1}^p s_i g_i,\qquad
 F_i=a^e+\sum_{l=1}^i s_l g_l .
$$

Thus $F_0=a^e$, $F_p=b^e$, and $F_i|_{W_i}=F_{i-1}|_{W_i}$. For the constant-ratio counter one may take $b=a$. Interior branches can still vary by adding $s_i s_{i+1} H_i$ to $F_i$ with $H_i$ in the corresponding twist. This preserves both adjacent restrictions. One may choose the perturbations generically to avoid vanishing identically on a divisor component outside $C$. Over the generic points of $C$ they are already units.

### 2. Glue the two channels and define the actual factors

For each channel introduce the $p-1$ interior variables $t_i$ in copies of $L$ with $t_i^e=F_i$. Set $t_0=a,t_p=b$. Take the fiber product of both covers over $X$. The equations are monic locally and the resulting finite cover is étale at the generic points of $C$. As in the October proof, normalize and resolve equivariantly, keeping the smooth étale locus unchanged. Use all dominating components. The interior deck group is $G^{p-1}$ where $G=\mathbf Z/q\times\mathbf Z/m'$.

On the $i$th divisor take the two simultaneous conditions $t_i=\zeta_e^{\,z_e}t_{i-1}$, one for each channel, with label $z\in G$. Write $E_i(z)$ for the closure of the corresponding divisor on the open locus over $W_i$ where the two adjacent roots are nonzero and the cover is étale. Take the components dominating components of $W_i$ with their induced multiplicities. All required generic points over $C$ lie in this open locus locally. Deck changes translate the label by the difference of the two vertex shifts, with the endpoints fixed.

Put $d=(1,0)$, $l_j=(0,h_j)$, and define

$$
 D_{1,j}=E_1(l_j)-E_1(l_j+d),\qquad D_i=E_i(0)-E_i(d)\quad (2\le i\le p).
$$

### 3. Compute the return, including the multiplicity

At the generic point of $C_k$ write the interior sheets as elements of $G$ relative to the initial roots. The endpoint is $l_k$. An edge label is the change of the sheet. Thus a prescribed list of edge labels lifts uniquely when the sum is $l_k$, and has no lift otherwise. The scheme equations reduce to the same statement by successive substitution. The equation over arbitrary commutative rings is checked in GSTIncidenceFold.unique_sheet. Counting lifts by their labels uses the étale locus, where the endpoints are units.

In the expansion of $D_{1,j}\cdots D_p$ a term with $r$ shifted choices has label sum $l_j+r d$. Equality with $l_k$ forces $j=k$ and $r=0$ because $0\le r\le p<q$. Exactly one positive term, on exactly one sheet, survives. The local intersection multiplicity is one by étaleness and the reduced complete intersection. This yields coefficient $1$ at $C_j$ and $0$ everywhere else.

Every factor is supported over its own $W_i$. The intersection product is supported over $C$ even if excess intersections occur away from the generic points. As in the October proof, contributions over proper closed subsets of $C$ have images of dimension too small and vanish on proper pushforward. This proves the stated equality in integral Chow. The bound on the counter matters. With four edges and a counter of order four, choosing all four shifts adds a second positive term.

### 4. Why every nonempty proper subproduct vanishes

Mark the included edges by ones and the omitted edges by zeros. There is an interior vertex between a one and a zero. Act at that vertex by $d$ or $-d$ so the unshifted term of the included edge moves to its shifted term. The other included edges stay fixed. The two terms therefore have equal pushforward, since the action is over the identity on $X$. Their **difference** has pushforward zero integrally. This argument uses no division and no claim that multiplication by an integer is injective on Chow.

### 5. What this gives for arbitrary X

For a finite list of codimension-$p$ integral subvarieties, take their reduced union as base locus. The high-twist argument at [lines 1382–1412 of the October derivation](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_nonlinear_antideck_chow_source_birth_2026-10-22.tex#L1382-L1412) applies with $p$ sections. At each generic point the sections can independently span the $p$-dimensional conormal space. This is a nonempty open condition at each of finitely many components, simultaneously achievable by global generation. Away from the base locus successive general members cut properly and smoothly by the same Bertini argument. Any other component meets that open set. The complete intersection has no embedded components and is generically reduced, hence reduced. Assign zero to unwanted components.

Consequently one cover and $p-1$ fixed factors suffice for **all integer combinations of any prescribed finite list of algebraic generators**. For cycles with rational coefficients replace the first factor by a rational divisor. The cycle-level statement here is equality of Chow classes. It does not pick canonical representatives modulo rational equivalence.

For a prescribed rational Hodge class $\alpha$, the October period rule in [GSTPolarizedHodgeResidualEnergy](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTPolarizedHodgeResidualEnergy.lean#L877-L910) now works with the **full** component list on this one cover. Write $a_j=Q(\alpha,\mathrm{cl}(C_j))$ for its fixed pairing. Using $\operatorname{sgn}(a_j)$ on the first divisors produces a cycle on $X$ with pairing exactly $\sum_j|a_j|$. In particular the remaining question is whether the actual incidence list ever sees a given nonzero missing direction.

## A test with no input component representing the target

Apply the construction to the diagonal of $X\times X$ for $\dim X=d\ge2$. The diagonal is known independently of $\alpha$. Choose $d$ cuts through it and mark that component alone. The full product on the new world returns $[\Delta_X]$, and every proper nonempty subproduct returns zero. This supplies a universal correspondence with a very strong cancellation property. Its Betti action is still the identity. Its repeated orbit from a single seed is contained in the line through that seed. On a fiber of dimension greater than one it cannot be the requested cyclic word. Feeding $\alpha$ to the diagonal recovers $\alpha$ in cohomology without constructing a native input representing it.

This checks why the nonlinear construction alone cannot settle the requested universal quantifier. All returned classes come from algebraic incidence components. A residual orthogonal to all such components pairs to zero with every output, even when the sheet labels are chosen using that residual. I did not prove that no such residual exists in genuine geometry. I also did not construct the required single cyclic word in every weight of every original scheme.

## Verification boundaries

* GSTIncidenceFold.lean proves the jump law, unique lifts over test rings, and cancellation of interior units.
* GSTIncidenceIntegral.lean proves the counter bound, signed multiplicity, marker selection, and cancellation of an exposed difference.
* GSTIncidenceTransfer.lean independently checks the rational version for a finite abelian label group. A centered sheet is the neutral sheet minus the uniform average. Convolution by it fixes every sum-zero weight. A spare label can balance all assigned weights.
* GSTIncidenceThreeEdges.lean checks the fivefold polynomial identities and the three-column orbit calculation.
* The proof above uses the repository's scheme constructions on paper. The Lean files contain no assertion that the canonical Hodge data, an arbitrary geometric cycle preimage, or the Universal GST Hypothesis has been constructed.
