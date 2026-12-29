# A nonlinear S read before the class map

**Main result.** Four raw packets with exactly the same class suffice to recover the two independent middle directions on every smooth even quadric in the repository's coordinates. The rule uses the address multiplicities of the signed packet. Its class is zero. The rule also reads arbitrary finite signed patterns from one zero-class packet when the raw addresses have the incidence layout proved in Section 4.

This extends [DOT's closed S field](gst-s-construction-field.md) and [the physical S calculation](gst-s-one-graph.md). All numerical searches and the graph here are from the Wolfram Language evaluator. The arithmetic identities have separate Lean proofs.

![Four packets of equal class produce an output in each ruling](gst-s-null-graph.png)

## 1. What changes in the unified equation

Keep the permanent reserve and the owner's D-fold equation

$$
 (\Sigma,u,v)\longmapsto(\Sigma,v,N_dv+u+B_d\Sigma).
$$

The new operation works **before** the linear birth $B_d$. For a finite signed packet $W$ at one fixed degree of one original world, retain the actual integer occurrence count $w_P$ of each codimension point $P$. Apply an S observation at that address. Feed the resulting finite packet to the ordinary permanent reserve. After preprocessing, the D-fold equation, the class map, and the strict realization rules are unchanged.

This distinction is essential. Applying a linear fold to a zero class would always give zero. Even a nonlinear function of the class alone cannot produce this operation. Section 3 compares two packets with the same zero class and different outputs. The new gate is on the raw packet. It does not descend to a function on rational equivalence classes and it is never used as the strict correspondence.

For row $p$ (numbering starts at one) take $E=4^K$, $D=3^p$, carry $c=\lfloor4(E\bmod D)/D\rfloor$ and digit $d=\lfloor E/D\rfloor\bmod 3$. Use the original charges $U=(5,15,15,21)$ and

$$
 J_p(E)=3U_{\lfloor(c+4d)/3\rfloor}-U_c-24d.
$$

Let $s_p(K)$ be the signed S pulse on the two [Equation III](../../GSTGraphV2UnifiedVerticalTelescope.lean#L100-L114) jumps $x=J_p(4E)-4J_p(E)$ and $y=J_p(16E)-16J_p(E)$. The rule is fixed in [GSTSConstructionField](../../GSTSConstructionField.lean) and the correspondence to physical rows is [GSTSPhysical](../../GSTSPhysical.lean). The decoder is unchanged from the previous commit.

## 2. The Wolfram calculation

Feed the signed count to the exponent locally. This is the same affine rule at every address. Different counts can give different exponents. All addresses use the same row indices. For $-2\le w\le 2$ set

$$
 S_+(w)=s_6(36+2w),\qquad S_-(w)=s_3(36+2w),\qquad
 S_\Delta(w)=s_3(10+3w).
$$

The exact physical values are as follows. Each pair is $(x,y)$ before decoding.

| $w$ | $36+2w$ | Row 6 | Row 3 | $(S_+,S_-)$ | $10+3w$ | Signed row 3 | $S_\Delta$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| −2 | 32 | (−96,−378) | (6,24) | (0,1) | 4 | (0,6) | −1 |
| −1 | 34 | (−24,−90) | (−96,−368) | (0,0) | 7 | (−96,−368) | 0 |
| 0 | 36 | (−24,−72) | (−48,−250) | (0,0) | 10 | (−58,−256) | 0 |
| 1 | 38 | (−72,−374) | (−24,−90) | (0,0) | 13 | (−30,−96) | 0 |
| 2 | 40 | (−40,−160) | (−30,−96) | (1,0) | 16 | (6,−8) | 1 |

Thus $S_+$ selects a double positive occurrence, $S_-$ selects a double negative occurrence, and a single signed row reads their difference. Zero input has zero output, preserving finite support.

For four reduced packets $C_1,C_2,D_1,D_2$ use $W=C_1+C_2-D_1-D_2$. At any address write $a,b,c,d$ for their four membership bits. If no address occurs in three packets then the exact nonlinear law is

$$
 S_\Delta(a+b-c-d)=ab-cd.
$$

These products mean coincidence at the **same codimension point**, not an intersection product changing degree. The plus and minus gates separately select $ab$ and $cd$. If an address occurs three times the signed count can hide a double occurrence. The hypothesis cannot be dropped from this formula.

[Wolfram search and graph](gst-s-null.wl) · [Signed row calculation](gst-s-signed.wl) · [Lean signed and symmetric selectors](../../GSTSNullRulings.lean)

## 3. Actual four-event construction on the original quadric

Use the owner's [all-dimensional quadric chart](../../docs/GST_QUADRIC_ALL_DIMENSION_PRIMITIVE_CYCLE_CONSTRUCTION.md) with $m\ge1$,

$$
 Q^{2m}\colon x_0y_0+x_1y_1+\cdots+x_my_m=0.
$$

Impose $y_2=\cdots=y_m=0$ throughout, with no common cut if $m=1$. For $t=1,2$ take

$$
 C_t\colon y_1=t y_0,\qquad D_t\colon y_1=t x_0.
$$

Each input is one whole unmarked section of class $h^m$. The substitutions, also verified in Wolfram, give

$$
 C_t:\ y_0(x_0+t x_1)=0,\qquad D_t:\ x_0(y_0+t x_1)=0.
$$

The common positive component $A$ has $y_0=y_1=0$. The common negative component $B$ has $x_0=y_1=0$. The other factor of $C_t$ gives $B_t$, and that of $D_t$ gives $A_t$. Every factor has multiplicity one. For distinct nonzero $t=1,2$ the four remaining planes are mutually distinct and distinct from $A,B$. This is checked directly from the two linear equations defining each plane. The swap of $x_0,y_0$ interchanges $A,B$ and $A_t,B_t$.

Use the four entries $(C_1,D_1,D_2,C_2)$ in DOT's incidence square, in the order $(11,10,01,00)$. The earlier $K=15$ graph signs give the contrast $+,-,-,+$. For explicit authenticated events take the native section as the current deposit on each edge after isolation. One can use identical transport on every edge with a fixed incoming native memory $x$, so the last slot is $x+P_{ij}$ and its reference is $x$. The target-side last slot is $\mathrm{cl}(x)+h^m$ by the section classes. Thus the boundary is the same $\mathrm{cl}(x)$ on all four edges. Its signed sum vanishes, and each row and column incidence vanishes. These are edges of the chosen graph of isolated events. No physical forward path is asserted to return to its start.

In address order $(A,B,A_1,A_2,B_1,B_2)$ the resulting raw packet is

$$
 W=(2,-2,-1,-1,1,1),\qquad
 \operatorname{cl}W=0,\qquad \sigma W=-W.
$$

All four input readings are $(1,1)$ and the swap fixes this reading. Linear combinations and repetitions of the swap on those readings alone remain on the diagonal. Before reading the class, the S rule instead gives

$$
 S_+(W)=A,\quad S_-(W)=B,\quad S_\Delta(W)=A-B.
$$

The zero packet has the same class as $W$ and has zero output. This proves the claimed failure of any rule depending only on the old class, including nonlinear rules. See the Lean theorem `no_read_function`.

**Strict orbit.** Use the one fixed coordinate swap $\sigma$ as the operator and $S_+(W)$ as the seed. The [graph realization](../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L157-L178) is a genuine one-letter action for the canonical data. The swap is an isomorphism. On the middle chart the two orbit columns have readings $(1,0),(0,1)$, with determinant one. The supplied quadric geometry identifies these coordinates with the full middle fiber. The native cycle for a prescribed middle class $(r,s)$ is exactly

$$
 rS_+(W)+s\,\sigma S_+(W).
$$

This proves the construction on this family using the repository's quadric facts. The chart dimension and the actual point-realization law are geometric inputs to the paper argument. The Lean module checks the six-address calculation and the two-column read, not the underlying schemes.

## 4. Many signed outputs from a single zero-class packet

The same rule also gives several outputs. Fix distinct addresses $Z_i$, $i$ in a finite set $I$. At a nonnegative multiplicity $w$ use exponent $w+1$. At $w=-1$ use exponent zero. Use the same fourth row as a reference for every output,

$$
 R_j(w)=s_{j+5}(w+1)-s_4(w+1),\qquad 0\le j<m .
$$

**Private addresses disappear.** If $w=-1,0,1$, the energies are $1,4,16$. At every row $p\ge4$ their digit is zero and the compressed state $\lfloor64E/3^p\rfloor$ is below 16. The fixed S table therefore returns plus on every such row. The difference vanishes.

**Shared addresses can be prescribed independently.** For any $m$ signed trits $e_0,\ldots,e_{m-1}$, the earlier physical construction produces $K<3^{m+4}$ emitting four idle pulses followed by the requested trits. Since row four is idle, $K$ cannot be 0, 1 or 2. Put $w=K-1$. Then $w\ge2$ and $R_j(w)=e_j$. This is an exact finite statement. It requires a separate address count for each desired row pattern.

**Assemble the packet.** For each $i$ supply pairs of equal-class positive packets $P_{ik},N_{ik}$. Each difference contains a single positive occurrence of $Z_i$ and none of the other listed addresses. Every unlisted address occurs with coefficient of absolute value at most one in at most one difference. It suffices to have $3^{m+4}$ pairs per $i$, with zero pairs after that bound. For an arbitrary signed array $e_{ij}$, construct the counts $w_i$ above and put

$$
 W=\sum_{i\in I}\sum_{k=0}^{w_i-1}(P_{ik}-N_{ik}).
$$

Linearity of the existing class map gives $\mathrm{cl}(W)=0$. At $Z_i$ the count is $w_i$. Every other count is private. The same packet therefore gives all $m$ outputs with no contamination,

$$
 R_j(W)=\sum_i e_{ij}[Z_i].
$$

[GSTSNullCollision](../../GSTSNullCollision.lean) checks the two count laws. [GSTSNullPacket](../../GSTSNullPacket.lean) proves the full finite assembly as `many_from_one` from the stated raw incidence conditions. Wolfram independently recovered all $3,9,27,81$ signed words of lengths one through four. For example, counts $930$ and $2064$ at $A,B$ encode $(1,0,1)$ and $(0,1,-1)$ respectively. The resulting three outputs are $A,B,A-B$. The small symmetric gate in Section 3 is far cheaper in that particular case.

The assembly is over finite actual support. To apply the Lean theorem to the permanent reserve, take $J$ to be the finite union of private addresses appearing in these finitely many pairs, and extend all arrays by zero beyond the indicated bound. The class map on that finite coordinate set is the sum of the actual point readings.

## 5. How far the original supply goes

Here is a stronger version of the component test using only the repository's existing [October high-twist supply](https://github.com/kyo-oo/HC-PROOF/blob/32ce8d832805e845c86e7dd188360054d2d29e3f/research/derivations/GST_nonlinear_antideck_chow_source_birth_2026-10-22.tex#L1382-L1412). All the nonlinear operations in Sections 1–4 work independently of this application.

Take any finite list of genuine integral codimension-$p$ addresses $Z_i$ on a smooth connected original $X$, with $1\le p\le\dim X$. The input here is a list of actual addresses. No claim is made that their classes span the target. The entire supply for Section 4 can use a **single common carrier** $Y$.

1. Take the first $p-1$ sufficiently high cuts through the reduced union of the list using the repository's generic-parameter argument. Call the result $Y$, with $Y=X$ for $p=1$. At the generic point of each $Z_i$ the first $p-1$ chosen conormals are independent, so $Y$ is smooth there and $Z_i$ is a codimension-one address on $Y$. Away from the union use the same free-cut argument. It gives smoothness there for general choices. The cuts are proper and $Y$ is generically reduced with no embedded components. No global smoothness along all the $Z_i$ is needed.
2. Choose a common final degree sufficiently high for the ideals of each $Z_i$ separately. For $P_{ik}$ take a final cut through $Z_i$ with nonzero last normal at its generic point. Avoid the generic points of the other $Z_l$ and of the finitely many earlier private components. The linear system is generated away from $Z_i$, so each avoidance is a nonempty open condition. The last normal condition uses generation at $Z_i$. The same generic-cut argument gives multiplicity one at all residual generic points. For $N_{ik}$ use an unmarked cut of the same degree avoiding all previously used generic points and the whole designated list. Repeat finitely often. Avoidance here means avoiding containment of a component. The cuts may meet in smaller dimension.
3. Thus the signed count hypotheses of Section 4 hold. In fact if $f_{ik},g_{ik}$ are the final sections restricted to $Y$, the complete packet is the push from $Y$ of the divisor of the **one ratio**
$$
 \prod_{i\in I}\prod_{k=0}^{w_i-1} f_{ik}/g_{ik}.
$$
   Here the product ranges over $i$ and $0\le k<w_i$. On reducible $Y$ the ratio is taken on each component. No chosen section vanishes identically on such a component. Each difference is already rationally trivial.

Consequently a single rationally trivial raw packet can encode any finite list of **native** rational cycles on the same original chart. Take the union of their supports, clear a common denominator, expand the integer coefficients into balanced ternary digits, and assign one output column to each digit level of each cycle. Reassemble with the owner's powers of three and common division. The amplitude can be very large. This is an existence construction, not an efficient search for a support.

## 6. Exact remaining issue

The new rule answers how S can produce independent classes even when all the original packet readings coincide. It uses information at a stage deliberately forgotten by $\mathrm{cl}$. It cannot be substituted for a linear fold acting on Betti classes. The nonlinear stage supplies a seed and the ordinary realized fold then acts.

For positive codimension the span of all the outputs of Section 5 equals the native image. One inclusion holds because every output is a finite sum of actual addresses. For the other inclusion the construction returns each raw address with coefficient one. The independently specified Hodge space has never been defined as that image.

For arbitrary original $X,p,\alpha$ I have no proof that one can always find a packet whose exposed directions include $\alpha$. In particular, using $Z_i$ already known to represent $\alpha$ would assume the missing conclusion. The universal single-fold orbit on the canonical genuine family is still open here. All geometric uses of the original chart facts above remain paper arguments.
