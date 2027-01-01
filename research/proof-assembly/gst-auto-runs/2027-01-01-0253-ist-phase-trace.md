# All-coordinate twisted-phase projector rank (native contact algebra)

Let R=Z/m with m odd ≥5, I the p coordinate labels (p≥1), A=R^I, W=Q^{A×R}. For slopes S={0,1,c}, c=(m+1)/2, the differences are units: 2c=1 mod m and 2(c−1)=−1 mod m, while 1−0=1. Thus distinct slope differences are invertible even when m is composite.

Define the actual coordinate bin read
T_{i,s}w(a,j)=Σ_{b∈R} w(a[i↦b], j+s(a_i−b))
and normalized average P_{i,s}=m^{-1}T_{i,s}. On every summand these read and weight exactly the phase-contact bin used by the coupled-cover geometry; they neither create nor substitute geometric source labels.

Exact operator identities:
1. T_{i,s}²=m T_{i,s}. The intermediate b cancels from the final phase and there are m choices.
2. T_{i,s}T_{i,t}w(a,j)=Σ_cΣ_k w(a[i↦c],k) for s≠t with unit t−s, because after composition the phase is j+s a_i−t c+(t−s)b and b→this phase is an affine bijection. On W0={w:∀a,Σ_j w(a,j)=0}, the cross product is zero.
3. T_{i,s} and T_{k,t} commute for i≠k: replacements commute, and the two phase increments are independent and additive.
4. W0 is invariant under every T because translation of j preserves its complete finite phase sum.

Consequently each P is idempotent on W, pairwise orthogonal for distinct slopes on W0, and cross-coordinate commuting. Q_i=I−Σ_s P_{i,s} is idempotent on W0, image exactly the simultaneous kernel of the three local P's. Q=∏_i Q_i, in any order, is idempotent on W0; image K the kernel of every bin average. The relative phase class construction gives homologically primitive source directions for W0. In K the total geometric Gram (conditional independently authenticated contact formula) is ∏_i (Σ_s T_{i,s}−mI)=(-m)^p I, giving nondegenerate independent classes for all K.

Exact dimension, no Fourier:
For a selected subset J⊂I and slope choice s_i for each i∈J, the product of selected P's acts by normalized summation over b_i replacements. In the standard coordinate basis of W, a summand returns to the same coordinate label (a,j) only if b_i=a_i for every selected i, since no coordinate is changed twice; this assignment also returns the phase j. Exactly one such assignment, each summation normalized by m. Every diagonal coefficient is m^{-|J|}, so the trace on W is m^{p+1−|J|}. On the invariant phase-constant summand Wc={w independent of j}, the identical unique-coordinate argument yields m^{p−|J|}. Averaging j gives W=W0⊕Wc; both invariant under each selected P, hence the trace restricted to W0 is the difference (m−1)m^{p−|J|}. The identity term J=∅ gives dim W0=(m−1)m^p, as a check.

Expand ∏(I−Σ_s P_{i,s}) using cross-coordinate commutativity:
tr(Q|W0)=(m−1)Σ_{k=0}^p binom(p,k)(−3)^k m^{p−k}=(m−1)(m−3)^p.
Since Q is idempotent, W0=ker Q⊕im Q, Q acts as identity on its image and zero on its kernel, so dim K=trace(Q|W0). No eigenanalysis external to the finite contact law is assumed.

Scope: exact dimension of the constructed sufficient primitive contact bank, not necessarily full primitive sector. This arithmetic is separate from the actual geometric phase-contact and slice-primitivity receipts and never proves any unrestricted prescribed class is algebraic.
