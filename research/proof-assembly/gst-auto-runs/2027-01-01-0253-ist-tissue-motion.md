# Rank-one tissue motion: exact counterexamples to conservation-based compactness

Pinned integration head: 9753bd7eb72a008e88cb31edb312941b82f2f718.

## Coordinate setting and conserved class

Use actual X=P¹×P¹, with real affine coordinate x+iy on first factor,
u+iv on second. A globally C¹ map f=u+iv:P¹→C in the second affine chart
gives an oriented graph Γ_f. Its finite oriented simplex realization
comes from a fixed triangulation of the first sphere mapped by
s↦(s,f(s)); no synthetic graph or Hodge coordinate substitute.
All graphs are homologous to the same algebraic horizontal fiber
by the actual real normal homotopy between maps into affine C.
Actual singular prism homotopy gives exact equality of absolute
classes, and each genuine closed-form period agrees by the owner's
native tissue Stokes whenever that integration receipt is identified.
The class is pure (1,1) because it is the genuine horizontal fiber class.
The underlying real graph need not itself be a complex curve.

## 1. Near-fiber area with arbitrarily bad C¹ and C⁰ compactness

Let a>0 and define C¹ bump χ(s)=(1-s²)² for |s|≤1 and 0 otherwise.
Then 0≤χ≤1, χ(0)=1, |χ'|≤4. For m≥2 define
h_m(x,y)=a χ(mx) χ(my), extended by zero outside a fixed local chart.
Set f_m=h_m (real normal coordinate). All support lies in
[-1/m,1/m]², area 4/m² in these coordinates. Derivative
|∂x h_m|, |∂y h_m|≤4am. At x=1/(2m), y=0 one has
|∂x h_m|=3am/2, forcing unbounded C¹ norm. At (0,0), f_m=a,
and at each fixed nonzero (x,y), f_m=0 eventually. Hence the
only possible pointwise limit is discontinuous and no C⁰-convergent
subsequence of these fixed-parametrization actual maps exists.

For the product Hermitian metric on a compact chart, the normal
real rank-one graph area density is its base area density multiplied
by sqrt(1+c(x,h_m)² |d h_m|_base²), where c is the local metric factor
of the real normal line. Since c and base metric comparisons are
bounded independently of m, sqrt(1+t²)≤1+|t| gives graph mass excess
bounded by C∫(|∂x h_m|+|∂y h_m|) dxdy ≤ C·32a/m.
The whole graph has mass between the fiber mass and that mass + C' /m.
Thus even bounded, asymptotically fiber-minimal mass and exact
conservation of all periods on a fixed nonzero Hodge class do not
give uniform C⁰ or C¹ compactness of arbitrary genuine waves.
This does not exclude a special canonical representative selector;
it excludes the direct inference from conservation/area alone.

## 2. Flat-motion compactness loses stable actual contact

Set d=1/4. For 0<r<R define the C¹ cutoff β_{r,R}(s)=1 for |s|≤r,
0 for |s|≥R, and 1−3 t²+2 t³ for t=(|s|−r)/(R−r) in between.
It is [0,1]-valued, and |β'|≤(3/2)/(R−r). Take
ρ(x,y)=β_{1/2,3/4}(x) β_{1/2,3/4}(y) and
ψ(x)=β_{d,1/2}(x).
Define globally
f(x,y)=1+ρ(x,y)(x²−d²−1+i y)
on a coordinate chart containing [-1,1]², extended by constant 1.
Because ρ=1 near [-d,d]×{0}, f=x²−d²+i y there.

Fix genuine algebraic carrier R=P¹×{0}. Γ_f meets R exactly at
(±d,0). For y≠0 and ρ>0, Im f=ρ y≠0; if ρ=0, f=1.
For y=0, |x|>d, Re f=(1−ρ)+ρ(x²−d²)>0.
At (±d,0) the local normal Jacobian is diag(±2d,1), giving
transverse isolated contacts with signs +1 and −1.

For 0<ε<1/4 define the real perturbation
g_ε(x,y)=2d² ψ(x) χ(y/ε), f_ε=f+g_ε,
extended by zero displacement outside chart.
At y=0, |x|≤d, Re f_ε=x²+d²>0; outside |x|≤d
the real part is positive and perturbation nonnegative.
For y≠0, imaginary part is unchanged; if ρ>0 it is nonzero,
and otherwise original real part is 1. Thus the entire actual
Γ_{fε} is disjoint from R, not only its coordinate support labels.

The displacement is supported in |x|≤1/2, |y|≤ε (area ≤2ε).
Uniformly |g_ε|≤2d²=1/8; |g_x|≤(1/8)*6=3/4
and |g_y|≤(1/8)*4/ε=1/(2ε).
Therefore ∫ (|g_x|+|g_y|) ≤ 1+(3/2)ε.
The actual graph 2-minor vector in coordinates (x,y,u,v)
is (1,u_y,v_y,−u_x,−v_x,u_xv_y−u_yv_x).
A real shift t g changes it by
(0,tg_y,0,−tg_x,0,t(g_xv_y−g_yv_x)).
The exact Lagrange identity in GSTNativeRankOneTissueMotion gives
the squared norm of this variation bounded by
t²(g_x²+g_y²)(1+v_x²+v_y²).
Since v is fixed with bounded derivatives, the variation of area
is controlled by C∫(|g_x|+|g_y|), ignoring an overall fixed
metric-comparison constant, so graph masses are uniformly bounded.

For the actual homotopy prism
H(x,y,t)=(x,y,u+t g,v), oriented normal displacement in the same X,
the actual three tangent vectors are
A=(1,0,u_x+t g_x,v_x), B=(0,1,u_y+t g_y,v_y), C=(0,0,g,0).
Their 3-minors in row order 012,013,023,123 are
g,0,−g v_y,g v_x. Thus squared Euclidean 3-Jacobian is exactly
g²(1+v_x²+v_y²), no dependence at all on ∇g. On compact chart
the true metric volume density is bounded by C|g|, giving
prism 3-volume ≤ C(1/8)*2ε=O(ε), despite the large derivatives near
the strip boundary. The homotopy outside the strip is stationary
so its 3-Jacobian is zero. Its genuine boundary is Γ_{fε}−Γ_f.
Consequently Γ_{fε} converge to Γ_f in the filling-volume / flat
sense (indeed the exhibited filling's mass tends to zero), even
though Γ_f has two genuine transverse interior hits and all
Γ_{fε} avoid the algebraic carrier. Hodge purity and bounded
mass therefore do not by themselves make carrier-hit sets open
in that weaker topology. The cancellation of oppositely signed
local normal charges is the operative geometry.

## 3. What does and does not repair the breaker

For fixed mapped simplex with isolated full-rank contact, actual
local degree on a sufficiently small parameter ball persists under
C⁰-small perturbation with boundary separated from the cut. Thus
a genuine C⁰-compact bank equipped with local degree certificates
and noncancellation can suffice; C¹ itself is not logically necessary.
The examples above disprove inferring that compactness from purity,
bounded total mass, or filling closeness. They do not disprove
a carefully selected compact avoidance bank.

A genuine positive selector exists in the special product
X=F×B, dim_C F=p, F and B smooth connected projective irreducibles:
the cycle family F×{b} has one constant cohomological class by actual
prisms, and its fixed smooth simplex parameterization over compact B
is C¹-compact. If a pure effective codim-p algebraic component R
dominates B, equidimensionality dim R=dim B and an independently
genuine finite generic projection/normal-contact receipt give positive
generic intersection read of a fiber with R (all complex oriented local
multiplicities positive). If R is fiber-detector-blind, it therefore
cannot dominate and its proper projected closed image misses a
nonempty open subset. Finite q-blind carrier banks have finite unions
of proper images, not all B, so their complement contains a parameter b.
The compact fiber bank includes an avoiding representative for every
such finite blind bank. This is an honest special-family model of the
needed selector. It does not supply arbitrary Hodge classes with
algebraic fiber structures or imply universal closure.

## 4. Native law boundaries

- GSTNativeTissueAreaLimit (blob 4bfd8b58...). remainder_vanishes /
  same_face_limit / stokes_limit require independent shrinking
  projected-volume budgets and deliver scalar integration error limits,
  not representative equicontinuity.
- GSTNativeTissueIntegration (blob f2aa199a...). actual_integration_extension /
  integrated_class_unique concern genuine singular cochain comparison
  and equality of periods, not C¹ or C⁰ bounds.
- GSTQuantaFlux (blob ddf7369d...). all_prefixes, recurrent,
  total_program schedule actual finite word signs independently of
  geometric amplitudes; no spatial derivative or cancellation bound.
- GSTNativeActualClosedCarrierDetectorLocal (blob 8434ff89...). actual_detector_localize
  and localized_discard_iff give a finite actual boundary/complement
  representative when the closed-carrier read is blind; no uniform
  parametric complexity.
- GSTNativeCompactCarrierHit (blob dd2a436e...). finite_bank_escape
  only applies to a compact stable-contact bank.

Lean draft GSTNativeRankOneTissueMotion supplies the exact coordinate
minors and bounds, not the analytic integration or actual graph realization
receipts (the latter are explicit paper-level computations above).
