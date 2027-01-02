# SRC-02 | Sharp degrees and separation of the two compact curve constructions

Astra · 2027-01-02 · Supplement to [d84d939b, compact vector pencil](https://github.com/kyo-oo/HC-PROOF/blob/d84d939bb0243f2e3788f47fa075e0b675eaff87/research/proof-assembly/gst-auto-runs/2027-01-02-astra-src02-compact-vector-pencil.md). The point of this calculation is to decide whether one can recover the target by first trivializing it on a parameter cover and tracing. It also identifies independent algebraic covers associated to the prescribed input.

Use the same fixed pencil, good prime ℓ, level n=ℓ^k, A=Z/n and W_n=W/n of rank r. Choose b primitive inputs independent modulo ℓ, for example a basis of the primitive lattice over Z_(ℓ). Write a_j for their ordinary classes in H¹(U,W_n), obtained by forgetting compact supports. All statements about killing classes below refer to **ordinary** cohomology on open curves. Compact classes and their ordinary images must be distinguished.

For the vector curve p:C_n°→U let v be its parallel vector. Use the scalar classes η_j on C_n° from §4 of the preceding paper, taken in ordinary cohomology. They extend over C_n and Tr(η_j v)=a_j. Also use b_j=−(v,p* a_j) on C_n, writing the fiber cup form in parentheses. The minimum degrees of connected finite parameter covers are as follows. Ramification is allowed.

| Base | Classes required to vanish after pullback | Exact minimum degree |
|---|---|---|
| U | all a_j | n^(rb) |
| C_n° | all p* a_j | n^(rb) |
| C_n° | all η_j v | n^b |
| C_n° | all p* a_j and all η_j v | n^((r+1)b) |
| C_n | all η_j and all b_j | n^(2b) |

In each row the minimum divides every admissible degree. The last row refers to the compact scalar classes. In particular a single transported input has a cyclic cover of degree n killing the ordinary product, while killing the original input by a parameter change costs n^r. These are different operations on the same target.

## 1. Full affine translations for the original inputs

Write Π=π₁(U), G_n its image on W_n and K the kernel. Represent the a_j by cocycles z_j. Their restriction to K is a homomorphism

    Z:K → W_n^b,      Z(g)=(z₁(g),…,z_b(g)).

It is independent of the cocycle representatives. Its image is invariant under G_n. We claim Z is onto.

Over k=F_ℓ the representation W_ℓ is simple. A nonzero invariant subspace contains a vector pairing nontrivially with some δ_i. Subtract its transform to get δ_i and propagate through the connected pairing graph. An endomorphism commuting with monodromy preserves each displacement line and has equal scalars along each edge. Hence the endomorphism ring is k. The spanning and connectivity hypotheses here are verified for the high pencil in §§2–4 of the preceding paper.

If the reduction of the image of Z were proper in W_ℓ^b, a nonzero k-linear combination of the b projections would kill it. Indeed a finite direct sum of simple modules is semisimple even when the ambient group algebra is not. This combination of the reduced cocycles would factor through G_n. Every such cocycle is a coboundary because the central element −I acts by −1 on W_ℓ. Directly, commuting that element past g in the cocycle equation gives a cobounding vector using 2 invertible. But the ordinary a_j are independent modulo ℓ by pairing with the compact classes of the full primitive lattice, whose pairing is perfect at a good prime. Contradiction. Nakayama now gives the claim through all powers.

Let Π act on W_n^b by linear monodromy and translation Z, using the full cocycle tuple on Π. A subgroup kills all the a_j exactly when it fixes a point for this affine action. The translations from K are transitive, so every orbit has size n^(rb). The connected covering parametrizing affine origins realizes this exact degree. On replacing Π by the stabilizer H of v, it still contains K, so the same proof gives the second row. These coverings extend algebraically by normalization. At each critical value the original cocycles are parabolic, so the local affine permutation is conjugate to its linear part by a translation. In particular no larger local ramification order than n is required there.

## 2. Independence even after the affine origins have been chosen

Write L=ker(Z:K→W_n^b). It is normal in Π. We claim that the restrictions of the η_j give a surjection

    L → A^b.

First, the fixed subspace of H on W_ℓ is exactly the line of v mod ℓ. Indeed for each nonorthogonal pair the transvection in the direction

    (v,δ_j) δ_i − (v,δ_i) δ_j

is available modulo n by the plane argument in §4 of the preceding paper, and fixes v. A vector fixed by H modulo ℓ must pair to zero with every such direction. Its pairings with δ_i are therefore a common scalar times those of v, by connectivity. The directions span, giving the assertion. The invariant functionals are correspondingly spanned by pairing with v.

Suppose a nontrivial combination η of the η_j modulo ℓ vanishes on L. On K it then factors through Z, as a sum of linear functionals on W_ℓ. Since η is a scalar character of H these functionals are H-invariant. Therefore subtracting a combination of the b_j gives a character η′ vanishing on K.

For this argument two transfer facts matter.

* The evaluated transfers Tr(b_j v) are zero. On U this is the orbit moment endomorphism applied to a_j. The symmetric moment is zero by the transvection calculation in §6 of the preceding paper.
* If η′ vanishes on K, then Tr(η′ v) modulo ℓ is zero. Indeed its restriction to K is the sum of evaluations on conjugate sheets, each zero since K is normal. Equivalently this follows by pulling the finite-cover transfer back to the common trivializing cover. The resulting cocycle downstairs factors up to a coboundary through G_n, where the central sign kills H¹ with these coefficients.

Thus Tr(η v) would vanish modulo ℓ, contradicting independence of the a_j. This proves surjectivity modulo ℓ and hence over A. In particular the η_j are still jointly of full order on the common cover trivializing the linear system and all affine translations. The product data cannot be reconstructed as characters of that finite affine group alone.

## 3. Realizing the minima on the vector curve

On L the action on W_n is trivial. An element of L acts on the affine space for the product tuple by translation by (η_j v)_j. This translation group has order n^b by §2 and primitivity of v. Every orbit for the product tuple therefore has size divisible by n^b. The origin orbit consists precisely of the translations in (Av)^b since v is fixed by H. Its cover is the connected unramified cover of C_n defined by the scalar η_j, of degree n^b. This proves the third row. No condition that the competing cover be unramified at a puncture was used.

On K the combined map (Z,η) is onto W_n^b × A^b by §§1–2. Thus the combined affine action has orbits of size divisible by n^((r+1)b), and the origin orbit has exactly that size. This proves the fourth row. Similarly (b_j)_j on K is the scalar contraction of the surjective Z against the primitive v, and the η_j remain onto on L. The scalar tuple thus surjects onto A^(2b). All its characters are defined on the compact curve. The last row follows, with a connected unramified cover. In line-bundle terms these covers come from the simultaneous Kummer torsors of the selected compact torsion lines.

For the divisibility statements with extra branch points, remove them from the base. Its new fundamental group surjects onto the old one. Restriction to the unramified part of a competing cover still kills the given classes if they vanished before restriction. The subgroup of index equal to the degree lies inside a point stabilizer for the same affine action. The index is a multiple of the orbit size. This argument also applies if only vanishing on a smaller dense open is required.

## 4. What this gives on the original fourfold

On the original smooth pencil over U the restriction of the primitive class has zero fiber component and the variable degree-one term a_j. The constant part is zero by the compact calculation of §2 at d84d939b. The affine-curve Leray sequence has no higher columns, so on the affine-origin cover the actual degree-four restriction becomes zero modulo n. On a smooth compact model the pullback therefore comes from **finite-coefficient support on the omitted fibers** by localization. The same observation on C_n° applies to the ordinary degree-one product after the scalar cover. This is genuine control of where the finite classes can be supported upstairs.

The exact degree calculation explains why naive pushforward along such a killing cover cannot produce the required nonzero return. Its degree already vanishes modulo n. No integral algebraic lift of those boundary classes follows from localization. The exact trace in the preceding paper is taken with the product retained, before killing it. The outstanding construction is integral algebraic support of a class with that surviving primitive return, or a direct surface on X. This calculation identifies which information is lost by trivializing the affine origins and which survives in the two compact scalar characters.
