# A nilpotent S fold from actual copy and reset graphs

The [December 29 record](https://github.com/kyo-oo/HC-PROOF/blob/2085a56d380a8dbe08906a27fd747cd8de1b52f5/research/proof-assembly/gst-auto-runs/2026-12-29-research-backfill.md) at 21:53 identifies the identity in the permanent reserve. Here is a replacement on powers of an arbitrary variety with an actual first transition.

## Input and fixed word

Take a connected smooth complex projective $Y$ of dimension $n>0$, a point $o$, and $X=Y^r$, $r\ge2$. Work throughout on this same $X$ at codimension $(r-1)n$. Our only seed is $Y$ moving in slot 1 with all other slots fixed at $o$. There are no target representatives in the input.

For nonempty $C$ let $D_C$ be the cycle with the same $y\in Y$ moving in the slots of $C$ and all other slots fixed at $o$. Put $D_\varnothing=0$ in dimension $n$. Define
$$
d_C=\sum_{S\subseteq C}(-1)^{|C|-|S|}D_S .
$$
These describe the outputs to be proved. The seed is $a=d_{\{1\}}$.

Order the nonempty slot sets by size and then lexicographically as $A_0,\dots,A_{m-1}$ with $m=2^r-1$. For each consecutive $A,B$, read the sorted list of $A$ cyclically through $B$, giving a surjection $f:B\to A$. For each $L\subseteq B$ take the endomorphism
$$
g_{f,L}(x)_i=\begin{cases}x_{f(i)}&i\in L,\\ o&i\notin L.\end{cases}
$$
Its graph is closed with left projection an isomorphism. At any integral input the graph sends its generic point to the right image with ordinary residue degree when dimension survives and with zero output otherwise. This is the [repository forward graph rule](product-radix-shifted-block/ROUND.md) and the [graphRealized interface](../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean). We use the same proper push and cycle-class comparison on canonical data. This is a geometric step on paper.

Form the fixed signed word
$$
R_{BA}=\sum_{L\subseteq B}(-1)^{|B|-|L|}(g_{f,L})_*,
\qquad N=\sum_{j=0}^{m-2}R_{A_{j+1}A_j}.
$$
Flatten the sums into one finite list of strict graph letters. The signs are a finite [Equation III prefix](../../GSTSConstructionField.lean). No gate changes between waves.

## Cancellation and termination

On $D_S$ precisely the slots in $L\cap f^{-1}(S)$ move. If some $a'\in A$ is missing from $S$, toggle one output reading $a'$. This pairs identical maps on the source with opposite signs. If all of $A$ is present the alternating outputs give $d_B$. Therefore
$$
R_{BA} D_S=\mathbf1_{A\subseteq S}d_B,\qquad R_{BA}d_C=\mathbf1_{C=A}d_B.
$$
In the second formula each slot of $C\setminus A$ cancels by the same contrast. Thus $N^j a=d_{A_j}$ for $0\le j<m$. Distinct $D_C$ are distinct integral addresses, and the change to $d_C$ is triangular with diagonal one.

**Termination on arbitrary inputs.** Compose an earlier edge with output set $C$ and a later edge requiring $A$. If a slot of $A$ is absent from $C$, a later read always gets $o$ and its toggle cancels. If a slot of $C$ is absent from $A$, its earlier output is unused and its toggle cancels. When $C=A$, every earlier proper submask cancels by the first rule and the full earlier mask has sign plus. This leaves the composed read with the later signs. These are equalities between compositions of maps. Every surviving product must therefore follow consecutive edges. There are only $m-1$ edges, so $N^m=0$ on all cycles and all classes.

[GSTSCopy.lean](../../GSTSCopy.lean) proves both cancellation rules. Its composition theorem takes arbitrary input tuples and arbitrary observations valued in an additive group. For the map identity use the coordinate maps out of $X$ as tuple entries and the constant map as reset value. The observation can return the action of the resulting graph. The file checks the combinatorics, leaving the scheme and Betti interpretation on paper.

## Actual first transition

For two slots, with $a,b$ the two axes and $\Delta$ the moving pair, the word gives
$$
a\longmapsto b\longmapsto\Delta-a-b\longmapsto0 .
$$
The first transition leaves the seed line for every such $Y$. Pushing down to the two factors gives $([Y],0)$ and $(0,[Y])$. The third class can vanish. Starting both wave memories at zero with constant birth $a$, the first last-slot readings are $a,a+Na,2a+Na+N^2a$. The recurrence gives leading coefficient one on $N^ja$ at step $j+1$, so subtraction recovers the same orbit from the two memories.

## Start with the target

For $2\le r\le n$ let $h$ be the [hyperplane anchor](../../GSTPersistentDFoldGraph.lean) on $Y$ with positive volume $v=\int_Y h^n$. For each nonempty $C$ put exponent $n-|C|+1$ on its first slot and exponent one on each other slot in $C$. For arbitrary Hodge $\alpha$ at this weight read
$$
q_C(\alpha)=v^{-1}\int_X\alpha\prod_{i\in C}h_i^{e_i}.
$$
The product restricts to zero if any required slot is constant, and to $h^n$ otherwise. Therefore $q_C([D_S])=\mathbf1_{C\subseteq S}$ and $q_C([d_A])=\mathbf1_{C=A}$. This proves all $m$ orbit classes independent for $r\le n$. In particular the nilpotence index there is exactly $m$.

Compute the actual cycle and its independent class residual
$$
Z(\alpha)=\sum_{j=0}^{m-1}q_{A_j}(\alpha)N^ja,\qquad
\epsilon(\alpha)=\alpha-\mathrm{cl}\,Z(\alpha).
$$
Every $q_C$ kills the residual. The full class difference still matters. For $Y=\mathbf P^3$, $r=2$, the [repository product basis](product-radix-shifted-block/ROUND.md) has four middle classes. The singleton probes see the axes, and the pair probe has exponents $(2,1)$. The class of $\mathbf P^1\times\mathbf P^2$ is nonzero but all three reads on it vanish. This particular fold misses a genuinely algebraic direction.

## Repair the missed direction on the same chart

Use the repository product basis in the order $a,b,c,d$ of dimension pairs $(3,0),(0,3),(1,2),(2,1)$. The moving diagonal has class $a+b+c+d$ by restricting the four complementary slot products. Thus $Na=b$, $Nb=c+d$, and $Nc=Nd=0$ since every individual graph in the word factors through just one coordinate on these two mixed cycles.

Let $E_i$ keep only coordinate $i$, let $S$ exchange the coordinates, and put
$$
Q=(I-E_1)(I-E_2),\qquad U=(I-S)Q,\qquad W=N+U.
$$
Expanding compositions gives a finite signed list of forward graphs. The two resets discard exactly the two axes in $Q$, and $U$ kills $c+d$ and doubles $c-d$. Use the single native seed $z=a+(I-S)c$ with $c$ the coordinate product itself. This adds one specific raw product address to the reserve, independently of the target. Copying the axis alone could never supply it because every map built solely from copies and resets sends the axis to an axis, the diagonal or zero.

The four orbit columns in the independent product basis are
$$
\begin{pmatrix}
1&0&0&0\\
0&1&0&0\\
1&2&5&8\\
-1&-2&-3&-8
\end{pmatrix}.
$$
Their determinant is $-16$. For target coordinates $(x,y,u,v)$ the actual return is
$$
xz+yWz+\tfrac{u+v}{2}W^2z
-\tfrac{2x+4y+3u+5v}{16}W^3z.
$$
This gives the whole middle Hodge fiber on this chart with a single word, including the missed class. It uses no target-specific cycle input. The nilpotent component is $N$, while the repaired word $W$ also has the signed swap channel. This geometric specialization and the basis identification are paper arguments.

## Descent to one factor

Pushing any $D_C$ to a single factor returns $[Y]$ or zero. If instead one starts with any positive-dimensional anchor $Z$ moving in the first slot, copying it and projecting back can give only multiples of $Z$. Thus these projections cannot return an arbitrary new direction on the starting $Y$. There is no change to the independent target and no universal proof here.

## Wolfram checks

The [program](../computations/GSTSCopy.wl) sums the actual copy/reset actions. The first test reports slot count, nonempty mask count, transition check, orbit equality, raw orbit rank, termination check and determinant. The second test keeps the reset symbol and all input tuples. It gives slot count, tuple count, chain length, ranks of successive positive powers and cancellation of every mismatched pair. Neither reports Betti ranks.
