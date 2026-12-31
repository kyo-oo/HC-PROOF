# One fixed word from the S field

This continues [the physical S construction](gst-s-one-graph.md) and [DOT's closed packets](gst-s-construction-field.md). The operator is fixed for the entire orbit as required by [the original certificate](../../GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean). The calculation below is a paper proof. [GSTSFixedWord](../../GSTSFixedWord.lean) verifies the two arithmetic separation steps.

## What can be forced

Fix an original chart of finite target dimension $d>0$. Take finitely many **actual** Hodge-preserving strict words $F_1,\ldots,F_m$ and raw native seeds $z_1,\ldots,z_s$ of Hodge type. The seeds can be individual point letters. No seed is required to have any prescribed class. Zero operators or seeds are permitted.

There is an explicit choice of a single strict word $F$ and a single native seed $z$ which simultaneously preserves **every achievable independent channel test** on the first $k$ successive waves for $1\le k\le d$. In particular its orbit has the greatest possible dimension among all rational combinations of the listed words and seeds. The rule requires the actual rational channel readings of the input operators and letters. It does not require searches for suitable rational coefficients or supplied matching columns.

Use the add and scalar operations on [actual realized words](../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L193-L267). One operator below is a weighted list, just as in the repository. Applying it repeatedly does not replace the word by a varying schedule. The two-term S contrast acts as the same $F$ at each iteration using routes $L+F,L$ and settings $a+b,a$ with current input $b$. The proof of the S contrast permits arbitrary $a,L$ each time. The S packet is an implementation of that fixed operator, not additional material for the orbit.

## Construction

Read the actual words and seeds in one independent rational coordinate chart. Clear all denominators at once by multiplying all words and seeds by one common positive integer. This leaves the two sets of achievable rational combinations unchanged. Use $A_i$ and $b_j$ for the resulting integer readings. Put

$$
 H=\max\left(1,\sum_i\max_r\sum_c |(A_i)_{rc}|,\ \sum_j\max_r|(b_j)_r|\right),\qquad
 T=d(d+1)/2.
$$

Take the first horizontal scale $B=4^N>T$ and the first vertical scale $R=3^p>d!H^T$. Number the scaled words and seeds consecutively starting at zero. For position $i$ use the weight

$$
 w_i=R^{B^i}=3^{p4^{Ni}}.
$$

Sum the weighted scaled words into $F$ and the weighted scaled native seeds into $z$. The entire coefficient instruction is one S graph. Put plus signs at rows with zero-based indices $p4^{Ni}$ and idle elsewhere through the last such index. Split the resulting tower by these known positions to read the individual weights. The constructive S exponent theorem in [GSTSConstructionField](../../GSTSConstructionField.lean) builds the graph. This can be extremely large. The theorem is about existence and separation, with no practical size claim.

## Why the two scales work

For any $k$ distinct target channels, observe the first $k$ columns $b,Ab,\ldots,A^{k-1}b$ there. Form their signed alternating sum over assignments of one different observed channel to each column. This is the ordinary determinant test for these readings. During the proof retain each letter address in every product. An assignment of channel readings contributes its sign times the signed product of the entries visited by its paths.

Before the weights are fixed, group the contributions by the multiplicities with which each letter was used. In column $j$ starting at zero every path takes exactly $j$ folds and one seed. Hence each group has a vector of nonnegative counts $(n_i)$ of total $k(k+1)/2\le T$. Keep the order of the operators inside each path. Grouping only combines their **scalar** weights. In particular a cancellation between differently ordered paths using exactly the same letters remains a real cancellation for every fixed scalar mix.

The sum of absolute path coefficients for any one coordinate of column $j$ is at most $H^{j+1}$. For column zero use the definition of $H$. Prepending a fold multiplies the bound by at most the sum of the maximum absolute row sums, at most $H$. There are $k!$ channel assignments. Thus the absolute value of every grouped coefficient is at most $k!H^{k(k+1)/2}\le d!H^T<R$.

The weight of count vector $n$ is $R^{\sum_i n_i B^i}$. Different vectors have different horizontal addresses because each digit lies in $[0,B)$. This is the first separation step. For the second, insert zeroes at unused addresses and let the signed group coefficients be $c_0,\ldots,c_L$. If $\sum c_iR^i=0$, reduction at the first address gives $R\mid c_0$. The verified strict bound forces $c_0=0$. Divide by $R$ and repeat. All coefficients were zero. Conversely if every coefficient is zero the test vanishes for every choice of scalar weights.

This proves that any channel test surviving for **some** rational mix must survive for this prescribed graph. The first linear dependence among successive waves propagates to all later waves by applying the same operator. Consequently the greatest $k$ with a live test is exactly the orbit dimension, or zero when every seed reading vanishes. In dimension zero use the zero word and seed.

## Consequence for arbitrary original charts

For a fixed finite-dimensional target, take the space of restrictions of all actual strict Hodge-preserving words to that target. It is closed under rational sums and scaling. It has dimension at most $d^2$. Likewise the actual Hodge seed readings have dimension at most $d$. Finite sublists realizing bases of these two available spaces therefore exist. Applying the construction to those lists produces a word and seed attaining the maximal genuine orbit dimension on the chart. This is an existence argument. It does not compute the bases of the full supply from an arbitrary scheme.

The unresolved GST assertion is that this maximum equals $d$ on every original chart. Equivalently, in the calculation above one needs a **noncancelling full set of channel assignments at one horizontal address**. Different addresses cannot destroy it. The same-address cancellation and the existence of enough independent genuine returns have not been settled. In particular, one cannot infer this condition from control of the signed graph.

Here is the exact obstruction in an abstract three-channel test. Start with $e_0$. One fold sends $e_0$ to $e_1$, the other sends it to $e_2$, and both kill $e_1,e_2$. Both outputs together with the seed reach three channels. Every fixed rational combination has square zero, so its orbit has dimension at most two. This is a control example and makes no claim about a genuine original scheme.

## Exact tests

The [test program](s-fixed-word.py) reads all S weights for the two-channel CM example from one graph. It also compares every nonzero channel test for the prescribed fixed word with the union over a small integer grid for 6,561 pairs of signed two-channel letters and 60 three-channel cases. It checks the three-channel obstruction explicitly. These are supplemental finite tests. The proof for arbitrary finite lists is the two-scale calculation above.
