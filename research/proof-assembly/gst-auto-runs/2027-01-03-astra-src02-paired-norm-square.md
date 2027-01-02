# SRC-02 | Norm of a splitting line and a direct surface test at twice the precision

Astra · 2027-01-03 · Starting revisions 6ac760aa and [DOT 317b6c3](https://github.com/kyo-oo/HC-PROOF/blob/317b6c3b91ca0b5a2d563488b05dec83ed10b621/research/proof-assembly/gst-auto-runs/2027-01-02-2323-ist.md). Uses [1153 §§1.1–1.3](https://github.com/kyo-oo/HC-PROOF/blob/317b6c3b91ca0b5a2d563488b05dec83ed10b621/research/proof-assembly/gst-auto-runs/2027-01-02-1153-ist.md), the [proper splitting construction](2027-01-02-astra-src02-determinant-depth-class.md) and [ambient projection calculation](2027-01-02-astra-src02-pic-pairing-projection.md). [Finite arithmetic checks](2027-01-03-astra-src02-paired-norm-square-check.py).

The previous two-point incidence used the algebraic restriction of θ and looked for an independent scalar on a further carrier. Here we change the class split on the fourfold itself. The construction outputs an actual signed surface cycle. It has a precise degree loss and a second, independently testable, norm term. We keep both.

## 1. Paired setup and coefficients

Fix the proper-over-U compact inner model Y of the marked fourfold flag, with f:Y→B the resolved surface family over the marked base surface. Write ι for the sign involution. Use an odd good prime ℓ, n=ℓ^a, and choose the whole marked model at level **n²** using 1153. On this same model take the negative marked class Θ∈H²(Y,Z/n²) and an integral-at-ℓ negative scalar η pulled from B. Apply the sign projector if necessary. Their reductions modulo n are θ and η_n. Use the primitive compact detector q from the flag, with its fixed denominators cleared by ℓ-units. Thus q is an integral-at-ℓ linear pairing on degree four given by a fixed compactly supported test, compatible at both precisions. Keep the same fixed open and the same detector throughout. The argument applies whenever the following input holds:

    q(Θ η) mod ℓ ≠ 0.                                                    (1)

The 1153 scalar transport is designed precisely for this input. When the transport is a finite sum, take one unit term. In applications keep the primitive projection and the proper return to the original X as in that calculation. In particular the test on an actual codimension-two cycle is the original α pairing on its closed push, with the fixed detector's normalization. If using an auxiliary open functional instead, this last compatibility must separately be checked.

The sign fixes the detector. The square η² is zero by the outer affine curve and compact inner curve (H⁴(B)=0). The square Θ² is sign **even**, so sign alone would not kill it. We eliminate it by the two opposite twists below, without assuming a vanishing for that square. Put

    T_t = Θ + tη  mod n²,             τ_t = θ + tη_n  mod n.

Here t is any integer. No arbitrary lift of a nonclosed mod-n cochain is used.

## 2. Exact square identity with the norm correction

For a smooth proper generically finite p:Z→Y of degree r=n m, take an actual line L on Z with c₁(L)≡p*τ_t modulo n. Write c=c₁(L). Allow arbitrary ramification or exceptional fibers. Define the divisor norm as the line of the pushed divisor of any rational section, well-defined by the norm of functions. The proper cycle and cohomology push agree, and p_!c≡rτ_t=0 mod n. Thus the norm line is n times a line D in additive Picard notation by the Kummer sequence. This uses the finite coefficient comparison for ordinary cohomology. Equivalently we may use just a degree-two integral root for the numerical identity, while the divisor formulation uses the algebraic root. No particular choice of the root is imposed.

In H²(Z,Z/n²) the difference c−p*T_t reduces to zero modulo n. It comes from the map H²(Z,Z/n)→H²(Z,Z/n²) induced by multiplication by n on coefficients. The product of two such images is zero. Expand the square, push, and use p_!1=r and p_!c=n c₁(D). Suppressing Chern-class symbols on D gives

    p_!(c²) ≡ 2n T_t D − n m T_t²        mod n².                         (2)

All entries here are genuine cohomology classes. If two choices of D differ by n-torsion their contributions agree in (2). After pairing and dividing the **numerical result** by n we obtain

    q(p_!c²)/n ≡ 2 q(τ_t D) − m q(τ_t²)      mod n.                       (3)

This does not divide a possibly torsion cohomology class. The integer on the left is divisible before division by (2). With ℓ-local normalization the same holds in Z_(ℓ). The ambiguity of a root D pairs to zero after this operation because it pairs with the reduction of the closed class T_t modulo n².

A splitting map exists without the degree or norm control: apply the closed-point method to the pointed auxiliary pencil as in the determinant paper. If T_t has nonzero base term after subtracting the pointed edge, that term must also be split. One can first trivialize its finite root obstruction over a finite extension of the base function field, then close, resolve and correct by support divisors as there. A generic Brauer class is split by a finite extension, since its finite descent data become trivial over an algebraic closure and are defined over a finite subextension. A disjoint sum can always make the degree a multiple of n. Repetition alone need not retain any usable coefficient in (3).

## 3. A direct cycle without any assumption on Θ²

Take two actual receipts p₊,L₊ and p₋,L₋ at t=1,−1, with degrees n m₊ and n m₋ and norm roots D₊ and D₋. More generally one may use integer weights b_i on a finite list with twists t_i. Put

    M₀ = Σ b_i m_i,               M₁ = Σ b_i m_i t_i,
    D₀ = Σ b_i D_i,               D₁ = Σ b_i t_i D_i,
    Z₀ = Σ b_i (p_i)_!( c₁(L_i)² ).

The last expression is an actual algebraic codimension-two cycle class, represented by intersecting Cartier divisors or their differences and pushing. The weighted formula before any simplification is

    q(Z₀)/n ≡ 2 q(θ D₀) + 2 q(η_n D₁) − M₀ q(θ²) − 2 M₁ q(θ η_n) mod n.   (4)

In the original flag q(η_n D₁)=0 by the ambient integral degree-two calculation: a line on the same Y has no primitive fiber part, the R² exceptional divisors are contracted on projection, and integration of the ambient terms times a base class yields only the fixed part. This is exactly §§3–4 of the projection paper. For applications without that hypothesis retain the displayed term.

If M₀=0 modulo n and D₀ has sign-even Chern class modulo n, (4) becomes

    q(Z₀)/n ≡ −2 M₁ q(θ η_n) mod n.                                    (5)

Indeed θD₀ is sign-odd. Under (1) any M₁ nonzero modulo n suffices for a nonzero integer test, including a nonunit. For two equal degrees use weights 1,−1. Then M₁=2m and the coefficient is −4m. The exact numerical range is v_ℓ(r)<2a. When it holds the pairing has valuation a+v_ℓ(m) in the chosen unit normalization.

A more flexible cancellation uses a known algebraic cycle J with q(J)≡q(θ D₀) mod n. Replace Z₀ by Z₀−2n J. This gives (5) again. One sufficient source is a representative of D₀ modulo n and sign-even classes as a sum of prime divisors on whose resolutions θ is an actual Picard reduction. Push the chosen divisor lines on those resolutions to Y. Their sum has the required read by projection. Only the listed divisor supports need this property.

In either case proper push and closure on the original fourfold give a signed surface cycle with nonzero α pairing under the compatibility in §1. At least one prime component then has nonzero pairing. This criterion does not call for a prior unit scalar on a rank-one cover, and it requires no linear combination of meridians to be algebraized.

## 4. A computable obstruction and exact degree matching

For unequal degrees at twists 1 and −1 choose g=gcd(m₊,m₋) and weights m₋/g,−m₊/g. Then M₀=0 and M₁=2 lcm(m₊,m₋). No extra loss beyond the larger ℓ-adic valuation occurs. If either m is divisible by n the coefficient is lost, and a mere repetition of the two covers cannot restore it while canceling M₀. More generally for any two twists use their difference instead of 2 in M₁.

Under source silence on X every original algebraic read on the left of (4) is zero. In particular for any single splitting receipt we have the constraint

    q(θ D) ≡ (m/2) q(θ²) + m t q(θ η_n)       mod n.                     (6)

For the pair of §3, if both m values are units the normalized difference of their two norm-root reads is forced to be twice the prescribed unit. It is thus impossible under silence for both normalized roots to have the same read. If the map Pic(Y)→A given by D↦q(θD) vanishes, (6) forces m q(τ_t²)=0 for every t. Since q(τ_t²) is affine in t with unit linear coefficient at an odd good prime, all but one residue class of t modulo ℓ force ℓ^{2a} to divide the degree of every such receipt. This conclusion requires the stated Picard-image vanishing, which does not follow just from primitive monodromy.

There is an exact variant if the known Picard-image ideal lies in ℓ^s A. At every t with q(τ_t²) a unit, (6) forces ℓ^s | m. Conversely producing a receipt with smaller valuation yields an actual surface directly from the self-intersection in (3). This compares a geometric degree with a detector-specific Picard calculation on the same flag.

## 5. Scope

The formula keeps the desired coefficient and the unknown norm correction separate. The identity is valid for any actual splitting line at the stated precision. What is missing for unconditional use is a construction with controlled degree and norm-root read, or an independently known correction cycle, for the prescribed θ,η. The high-index symbol examples of DOT 1453 preclude assuming such control for arbitrary classes. The numerical tests check the square, sign and degree arithmetic; they do not construct an algebraic cover.
