# Weighted N-hole subgroup waves and exact modular navigation

This continuation connects the proper-subgroup source construction
to the owner's original radix-three Worldtrace and N-cohomology
signed cancellation. It replaces disjoint subgroup partitions
by weighted overlap and gives a separate three-readout construction
for noncommuting involutions.

## 1. Weighted overlap equation

For finite subgroup blocks H_i of G let integer weights a_i be
chosen so that each nonidentity g has the same weighted membership
count c, and the identity has count c+k:
    Σ_{i:g∈H_i} a_i = c for g≠1,
    Σ_i a_i = c+k.
For any vector-valued orbit v_g, simply exchanging the finite sums
gives the exact rule
    Σ_i a_i N_i(v) - c N_G(v) = k v_1,
    N_i(v)=Σ_{g∈H_i} v_g.
This is the owner's signed cardinal charge applied to overlapping
rather than disjoint carriers. Its proof is independent of the
dimension and geometric cohomological degree of v.

In particular for G=(F_p)^r, r≥2, take all hyperplanes as the H_i
and weights 1. A hyperplane is determined by a nonzero normal
vector modulo nonzero scalar, so their total number is
s=(p^r-1)/(p-1). A fixed nonzero vector is orthogonal to precisely
c=(p^(r-1)-1)/(p-1) projective normals. Thus k=p^(r-1) and
    Σ_i N_{H_i} - c N_G = p^(r-1) I.
Normalized, this is Σ_i P_{H_i} = I+(s-1)P_G.
All hyperplanes are proper genuine quotient directions on any
free geometric realization. The raw total norm can be synthesized
from one selected subgroup by actual deck-coset translation as
in the previous proper-subgroup return.

## 2. Native modular synthesis (not an exact source premise)

Fix a rational Hodge chart D with a stable full integral lattice
L in its Hodge space: start from any rational basis, take all
deck translates, and span over Z. It is finitely generated,
torsion-free of full rank and stable under G. Let x∈L, and use
the raw norm orbit v_g=g_*x. Suppose independently constructed
native cycles Z_i and Z_total have class mod q given by
    cl Z_i = N_i(x)+q e_i,
    cl Z_total = N_G(x)+q E,  e_i,E∈L.
On a free quotient, a genuine subgroup cycle with class matching
q_{H*}x modulo q in the lattice q_{H*}L gives such Z_i by actual
pullback, since q_H^*q_{H*}=N_H. The total witness can again be
constructed from one subgroup witness by deck translations;
this preserves the error lattice.

The exact weighted signed output is
    W=Σ_i a_i Z_i-c Z_total,
    cl W=k x+q(Σ_i a_i e_i-cE).
If uk+bq=1, then an integral native cycle, no division of a
lattice error, gives
    cl(uW)=x+q[u(Σ_i a_i e_i-cE)-b x].
All errors can be arbitrarily large. For q=3^n and k a
ternary unit, every native modular window synthesizes with no
lost digit, not even a bounded-denominator assumption.
For the hyperplane family take p≠3 to ensure this at every rank.
If k is divisible by 3, choose a target-specific window of
precision at least n+v_3(k), divide the rational native cycle
by k, and account for the prime-to-3 factor by Bezout. In detail
if k=3^s k' with gcd(k',3)=1, an output with
cl W=k x+3^(n+s)e has cl(3^(-s)W)=k'x+3^n e; then apply
Bezout for k',3^n. Rational native cycles are permitted.

Therefore if the proper-subgroup one-digit native law holds
for every x in these quotient lattices, it combines into the
original one-digit law on D. The existing
GSTNativeWorldtraceSourceReturn theorem turns this into all
windows by actual cycle subtraction, and then exact source
return. Alternatively, for one fixed x, arbitrary-depth
subgroup windows suffice by the existing detector argument.
These are genuine modular criteria, and do not supply the
independent subgroup witnesses themselves.

The weighted overlap, error fusion, Bezout removal and explicit
native modular cycle formula are all proved in
GSTOwnerWorldtraceSubgroupFusion.lean.

## 3. Only three subgroup readouts for two distinct involutions

This is separate from the weighted incidence construction.
Let a,b be distinct order-two elements of ANY finite deck group,
put g=ab and m=ord(g)>1. No commutativity is needed. On an
actual cover chart let A,B,T be the corresponding forward
cohomological graphs so T=AB.
The original owner's signed two-wave cancellation reads
    T x-x = A(Bx+x)-(Ax+x).
The two bracketed terms are exactly the order-two quotient
raw norms. Repeated navigation gives
    T^n x-x = Σ_{j=0}^{n-1} T^j(Tx-x).
Summing n=0,...,m-1 yields
    m x = N_<g>(x)
          + Σ_{j=0}^{m-2}(m-1-j) T^j
            [N_<a>(x) - A N_<b>(x)].

Thus if a class has actual sources Z_a,Z_b,Z_g for those three
raw norms, its original native representative is explicitly
    Z = ( Z_g + Σ_{j=0}^{m-2}(m-1-j) g_*^j
                     (Z_a-a_*Z_b) )/m.
Every operation is an actual forward deck graph or signed
rational sum of existing cycles. Sources of those norms can be
constructed independently on the three proper cyclic quotients,
then pulled back. Since the two distinct order-two elements
generate a noncyclic subgroup, the three cyclic subgroups are
proper in that subgroup (and hence G). The argument applies to
any group with two distinct involutions, even without a
subgroup partition: for example all symmetric groups S_n with
n≥3, and all dihedral groups of order at least six.

The Lean theorem source_of_three_noncommuting_norms proves the
source-submodule consequence with no restriction on dimension,
and iterated_wave_difference checks the exact recursion.
Its abstract premises are the three source norms and stability
under the actual deck operators; it does not assume x is a source.

The same formula works modulo a radix window, since the lattice
is invariant under every deck graph and all coefficients before
division by m are integral. If m is coprime to three there is
zero precision loss; otherwise lose exactly v_3(m) digits in
the general construction.

## 4. Verification and limits

check.py verifies the overlapping hyperplane counts, the
three-norm group-algebra identity for all ordered pairs of
distinct involutions in dihedral groups of order 6 through 60
and symmetric groups S3,S4,S5, and exact modular packets with
large signed errors. These are independent exact arithmetic
checks; the universal identities are mathematical and Lean
derivations. The actual universal GSTHypothesis remains the
unchanged owner target, not a substituted finite-group theorem.
