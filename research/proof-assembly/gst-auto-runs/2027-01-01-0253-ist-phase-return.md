# Global phase-return obstruction and a sign-matched non-Hodge control

Pinned integration base 9753bd7eb72a008e88cb31edb312941b82f2f718. New theorem concerns only genuine cycle maps; no algebraic-source theorem is assumed.

## Actual return of the coupled phase bank

For the actual cyclic cover of the phase-graph construction, the distinct generic points \(x_{a,j}\) of the components \(D_{a,j}\) all map to the same genuine generic point of the graph product \(\Gamma_a\) for fixed \(a\), with residue degree one. Thus for every signed row weight \(w\),
\[
  \pi_*\sum_{a,j}w(a,j)[D_{a,j}]
    = \sum_a\left(\sum_j w(a,j)\right)[\Gamma_a].
\]
In particular the entire per-row phase-zero sector (including the all-grade twisted primitive bank) is killed at the **raw algebraic cycle** level. No comparison of Betti classes is needed for this assertion.

More generally, take any actual scheme map \(f:X\to Y\) for which the native weighted cycle pushforward is defined. A finite signed bank of distinct actual source points \(x_t\), with rational coefficient \(w_t\), returns at actual target point \(y\) by
\[
  (f_*\!w)(y)=\sum_t \mathbf1_{f(x_t)=y}w_t\,d_t,
\]
where \(d_t\) is the actual grade-matched residue-degree coefficient. Grouping into rows, equal destinations and equal residue coefficients within each row force every row-zero-sum bank to vanish, even if some row destinations coincide. Every nonzero additive read of the return therefore requires a genuine destination or residue-degree difference. This condition is necessary, not sufficient for a nonzero read of a prescribed Hodge direction.

This also applies beyond graph maps. A genuine proper-intersection correspondence \(R\subset Y\times X\) invariant under deck shifts on the first factor has the same true output cycle from every phase in a fixed row: translation \((g,\mathrm{id})\) identifies the phase intersections and preserves their map to original \(X\). Every finite genuine linear D-fold word commuting with those shifts keeps the annihilation property before any such invariant return. A phase-change mechanism on a cover needs an independently authenticated **non-invariant geometric return**, not just weight manipulation, pushback through the cover, or an invariant source correspondence. Finally if the original detector is globally blind on ALL genuine algebraic cycles, any returned cycle still receives zero by definition. To contradict global blindness, the desired new mathematical bridge has to involve the prescribed direction itself, not assume that a return already detects it.

## Explicit global blindness control with matching primitive sign

Use the smooth projective cubic \(E:y^2=x^3-x\), with actual automorphism \(\iota(x,y)=(-x,iy)\) and regular nonzero holomorphic 1-form \(\omega=dx/y\). Let \(\gamma\) be the doubled branch interval \([-1,0]\) (forward with real positive \(y\), backward on the other sheet); its period \(P=\int_\gamma\omega\) is positive real and finite. Then \(\delta=\iota\gamma\) has period \(iP\), since \(\iota^*\omega=i\omega\). In local parameter \(y\) at the branch \(x=0\), \(\gamma\) has tangent \(-1\), \(\delta\) tangent \(-i\); their only common point is this branch and their local intersection is +1. The double-cover sphere triangulation with the four branch vertices gives \(V_E=2V-4,E_E=2E,F_E=2F\), hence Euler characteristic zero. Local branch sheet exchange gives connectedness, and actual oriented top chains give \(H_2(E;\mathbb Q)=\mathbb Q\); therefore \(\gamma,\delta\) form a basis of rational \(H_1\).

The closed normalized real and imaginary forms \(a,b\) with \(\omega/P=a+ib\) have rational period coordinates dual to \(\gamma,\delta\), with \(\int_Ea\wedge b=1\) (complex orientation). This identifies their rational cohomology classes by actual integration on the finite basis; cup/wedge and cap/normal comparison use the genuine native tissue receipts. Product chain finite splitting yields the analogous rational loop-product basis on powers of \(E\).

On \(E\times E\), set \(z=\gamma\times\gamma-\delta\times\delta\) and \(\beta=\operatorname{Re}(\omega_1\wedge\omega_2/P^2)=a_1a_2-b_1b_2\). Under convention \(\int_z u=\int_Xu\wedge\operatorname{PD}(z)\), the PDs on each curve are \(\operatorname{PD}\gamma=b\), \(\operatorname{PD}\delta=-a\), and the product 1-by-1 sign is negative; thus \(\operatorname{PD}(z)=\beta\). Directly \(\int_z\beta=1-(-1)=2\). Every algebraic curve has zero read because the holomorphic 2-form restricts identically zero to its regular complex 1-locus. This is a genuinely globally blind nonzero detector, not only blindness to a chosen bank. It does not see the true rational (1,1) sector and does not refute Hodge/GST.

Sharper: take \(X=E^{2p}\) for even \(p\ge2\), and \(\beta=\operatorname{Re}\Omega\) with \(\Omega=\bigwedge_{i=1}^{2p}(a_i+ib_i)\). It is rational by the actual loop-product period basis, primitive for the product polarization (every factor \(a_ib_i\) wedges to zero), and blind to **every genuine algebraic codimension-p carrier**, since holomorphic form degree \(2p\) exceeds the complex dimension \(p\) of its regular carrier. However \(\int_X\beta^2=2^{2p-1}>0\): the sign reordering \(\Omega\bar\Omega\) is \((-1)^p\), and \((-2i)^{2p}\) has exactly the same sign. Thus **even signed primitive self-energy** \((-1)^p\int\beta^2\) is strictly positive when p is even, matching the sign of a genuine primitive (p,p) class. At p=2 this gives 8. Yet the class has type (2p,0)+(0,2p), not (p,p).

Consequently global blindness, actual contact/topology, primitivity and positive signed energy alone cannot imply the desired contradiction. The missing law must use the genuine prescribed Hodge bidegree, or an actual geometry carrying it, not renaming a positive energy as Hodge purity. The example is paper-level geometry with explicit normal/cup-period calibration via the native integration receipts; no universal closure and no claim of completed formalization of its analytic period comparison.
