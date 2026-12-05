# A single original GST graph fold on blowups of the projective plane
Base: d74837a25274e1a1cd8fd81a03653c7915ae2054.
Scope: mathematical proof for arbitrary distinct points; the Lean companion
checks the linear fold identities, not the classical blowup geometry.

Let X be the blowup of P²_C at r distinct closed points P₁,…,Pᵣ, with no
position restrictions. Let Eᵢ denote the actual exceptional P¹ curves and
choose a line avoiding all the centers, with strict transform L ≅ P¹.
Write H=cl(L), eᵢ=cl(Eᵢ), and write Fᵢ=H−eᵢ. We prove the original
NativeGSTSingleFoldOrbitLaw on X for the canonical cycle-class and Betti
data, with one word per weight and only genuine endomorphism graphs.

## The classical inputs, applied to this exact X

The pencil of lines through Pᵢ defines a morphism Bl_{Pᵢ} P² → P¹: it is
the closure of the graph of the ratio of the two independent linear forms
cutting out Pᵢ (equivalently the blowup of that ideal). Compose with the
blowups at the other distinct points, giving fᵢ:X→P¹. A general fiber
avoids all the other centers and has class Fᵢ. The exact blowup
intersection table is H²=1, H·eⱼ=0, eᵢ·eⱼ=0 for i≠j, eᵢ²=−1. Here
H is represented by a line missing the exceptional locus, the Eᵢ are
disjoint, and O_X(Eᵢ)|_{Eᵢ}=O_{P¹}(−1). The classes H,e₁,…,eᵣ
form a rational basis of H²(X,Q). For example the exceptional divisors
replace disjoint small 4-balls by disk bundles retracting to P¹; the
boundaries S³ have H¹=H²=0, so Mayer–Vietoris adds one dimension per
center, and the intersection table proves independence. Thus H² is all
of type (1,1). Background: Stacks [Blowing up, tag 01OF]
(https://stacks.math.columbia.edu/tag/01OF) and [Blowing down exceptional
curves, tag 0CEF](https://stacks.math.columbia.edu/tag/0CEF).

## Each term is allowed as its own letter

For any rational curve B among L,E₁,…,Eᵣ choose an isomorphism P¹→B
followed by the closed embedding j_B:P¹→X. The graph of
g_{i,B}=j_B ∘ fᵢ is a closed immersion and is the identity over X on the
left (no ramified sampling). For every irreducible input curve W,
proper pushforward sends [W] to zero when fᵢ(W) is a point, and otherwise
to deg(W/P¹)[B]. The coefficient is exactly Fᵢ·cl(W) by the
projection formula. Thus this single strict graph letter realizes the
rank-one Betti map R_{i,B}(a)=(Fᵢ·a)cl(B), not just its aggregate after
adding corrections. The same map on all Betti classes is the canonical
Gysin pushforward, by adjunction or the cup/cap projection formula.
The repository's graphRealized is the Lean adapter once the canonical
geometry is instantiated.

## The missing readout is deliberately terminal

Let vᵢ=eᵢ for 1≤i≤r and v_{r+1}=H−Σeⱼ. The vᵢ are a basis,
with an actual signed divisor representing each vector. The r probes
ℓᵢ(a)=Fᵢ·a obey

    ℓᵢ(vⱼ)=δᵢⱼ (j≤r),       ℓᵢ(v_{r+1})=1−1=0.

So the probes have rank r, strictly short of the full dual rank r+1.
There is no need to find the extra pencil. The original strict word is

    T = Σ_{i<r} R_{i,E_(i+1)} + R_{r,L} − Σ_{j=1}^r R_{r,E_j}.

Every summand is an actual graph with its own exact realization. It
gives T vᵢ=v_(i+1) for i≤r and T v_(r+1)=0. Start with the single native
seed E₁. By induction its first r+1 classes are the displayed basis.
The GST acceptance test holds in weight 1, even for collinear centers,
and without applying a non-finite graph of a rational map.

For r=0 use L and the empty word in weight 1. Use the fundamental cycle
and a point with empty words in weights 0 and 2, and zero in p>2.
This proves the exact all-weight GST statement on the stated X, not
just algebraicity of the divisors. It does not claim universal GST.

## General payoff and next obligation

The abstract criterion is a corank-at-most-one pencil readout: if the
canonical Hodge fiber has dimension d, native sources span it, and the
space of probes for which every source rank-one term is separately
strictly realizable has dimension at least d−1, then take d−1 independent
probes, a dual transversal basis and a nonzero vector in the common
kernel. Ordering that kernel vector last supplies a cyclic successor
without any last-channel probe. Native linear combinations and strict
words are allowed since the coefficients are rational. The Lean
companion GSTCodimensionOneReadoutShift checks the two identities for
this successor. This is a strict graph construction, not the earlier
multiplicity-corrected determinantal aggregate.

This round leaves the universal original-X source question intact.
In fact the corank threshold is sharp for this operator lane. If K is the
common kernel of all readouts, every rank-one sum T kills K. A one-seed orbit
is contained in Q v + im(T), of dimension at most 1 + d − dim K. Even adding
a multiple of the identity does not help: T and T + c id have exactly the
same orbit span by the two binomial changes of basis. Therefore dim K ≥ 2
rules out this whole pencil-plus-scalar lane, even with a known algebraic
basis. Try genuinely new readouts or correspondences, not more iterates.
