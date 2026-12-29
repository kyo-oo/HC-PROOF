# S construction from unmarked cuts

The input is a batch of pairs of reduced proper cuts on the same original chart. Each pair has equal class. We never input a distinguished component, a pattern assigned to a target, or a decomposition of $\alpha$. We still need the raw multiplicities before the class map. The construction returns all detectable groups together.

## One register and one physical row

Write $f_i=P_i-N_i$ for the signed raw occurrences, so $f_i(x)\in\{-1,0,1\}$ even when different pairs overlap. Accumulate from the last pair to the first by $W\gets f_i+3W$, starting at zero. The result has class zero. For each address start at

$$K=W(x)+\sum_{i=0}^{n-1}3^i.$$

Emit $-s_1(K)$ using Equation III at energy $4^K$, then replace $K$ by $\lfloor K/3\rfloor$. Repeat $n$ times. The minus sign orients the physical row. Indeed the stable shift of the first row gives $-s_1(3t+r)=r-1$ for $0\le r<3$. Thus the entire read is $(f_0(x),\ldots,f_{n-1}(x))$. Even an address absent from the combined register has a defined read, the zero word. Discard that word so the output always has finite support.

For each other word $u$ output the sum $M_u$ of all addresses with that read. Prefixing one more pair $g$ changes $W$ to $g+3W$. Each old output is exactly the sum of the three children with initial trit $-1,0,1$. This holds on cycles before taking classes. It permits the same read to be refined without losing old outputs. Equal histories are indistinguishable until a new cut separates them.

[GSTSBlind.lean](../../GSTSBlind.lean) proves the register, recovery, and refinement identities for arbitrary finite lengths and any additive reading on the raw array. Use the finite union of input supports for its address type. The file uses the actual row of [GSTSConstructionField.lean](../../GSTSConstructionField.lean). The geometric argument below is on paper.

## Simultaneous capacity on the original chart

Let $d$ be the dimension of the independently specified rational Hodge space. Take any $n$ with $3^n-2n-1\ge d$. Keep only words with at least two nonzero entries. These exclude the zero word and the two single occurrences at each position.

**Claim.** Among batches of just $n$ pairs there is one for which the kept outputs span the entire native class image. This statement does not require a value for the dimension of that image. More precisely, any list of at most $3^n-2n-1$ distinct integral addresses can occur as separate unit outputs in one such batch.

**Proof.** Use the [October cut supply](https://github.com/kyo-oo/HC-PROOF/blob/32ce8d832805e845c86e7dd188360054d2d29e3f/research/derivations/GST_nonlinear_antideck_chow_source_birth_2026-10-22.tex#L1382-L1412) and the common carrier argument in [section 5](gst-s-null-birth.md). Work in positive codimension on a smooth connected original chart. For the existence argument only, give each of the listed addresses a distinct kept word. Form the first $p-1$ cuts through the reduced union. On this carrier, for each position take a positive final cut through the union marked plus and a negative final cut through the union marked minus, both of the same sufficiently high degree. Empty unions give free cuts.

The union prescription works because at the generic point of a marked address the ideal of its marked union is just its own ideal. Choose the last normal nonzero there. At the generic points of every unmarked address and each earlier residual component the ideal is free to avoid containment. These finitely many requirements hold together by the same high-twist argument. Use generic reducedness off the marked union as in section 5. Thus each marked occurrence is simple and each private component appears just once in the whole batch. Every kept word now reads exactly its assigned address or zero. All pair differences remain calibrated. The register is the push of the divisor of the single ratio $\prod_i(P_i/N_i)^{3^i}$, where the letters in this ratio stand for the defining final sections.

The integral address classes generate the native image. Choose an independent sublist spanning that image, of length at most $d$, and apply the preceding argument. Conversely every kept output is a native cycle. This proves the claim. The bound controls the number of pairs only. It gives no uniform degree bound.

## What can be tested without a marked support

Range over unmarked cut batches of this fixed length and read every kept word. The maximum dimension obtained in a single batch equals the dimension of the native image by the two inclusions above. The maximum is attained since the dimensions are integers between zero and $d$. This is an existence argument over the full parameter range. It gives no stopping certificate for a finite search below $d$.

For a particular target, any batch whose kept readings combine to $\alpha$ gives the same rational combination of the raw masks as a lift. The proof of capacity uses addresses only to establish what some batch can express. It does not derive such a batch from the Hodge condition on $\alpha$. In particular the equality of the maximum with $d$ and the universal genuine strict orbit remain unproved.

## Independent Wolfram check

The included Wolfram program evaluates the two physical jumps, decodes every signed word through length six, and checks an overlapping array. In that array the fourth and fifth occurrences both start at 103. After prefixing one calibrated row they start at 311 and 309. Removing the new read restores every previous word. This example uses the sum of coefficients as its calibration. It is a register test only.
