# S construction field on one GST graph

This continues [DOT's S construction](gst-s-construction-field.md) at [32ce8d8](https://github.com/kyo-oo/HC-PROOF/commit/32ce8d832805e845c86e7dd188360054d2d29e3f). The meaning of S stays exactly $\ker(\partial,qB)$ for the chosen authenticated events on one original world and degree. The rational arithmetic below supplies coefficients. It does not change the definition of S.

## The result

Start with the owner's permanent reserve, two memory slots and a collection of actual crossing routes. Use a bipartite graph whose column vertices are reserve channels and whose row vertices are routes. The edge records an isolated crossing, after its incoming memory has been subtracted. The graph is on those labels. Closure in it makes no assertion that a forward trajectory returns to the same seven-axis vertex.

For every raw letter $b$ and actual additive fold $D$ we construct four authenticated events. Their signed packet has

$$
 \partial c=0,\qquad Bc=0,\qquad Pc=Db,\qquad Tc=\operatorname{cl}_X(Db).
$$

There is no correction cost. Neither the input memory nor the individual boundary terms have to vanish. The construction works equally with an ordered expression for $b$ made of raw sources, sums, negatives and successive folds. A **single** exponent on the physical graph supplies the four signs and the signals executing that expression. The slot list specifies the available source and operator at each step.

Consequently the closure and boundary constraints cost **no native directions** if the two route choices and the two reserve settings described below are available. There is an exact statement for every original chart using just the diagonal word and the owner's full permanent reserve in Section 5. Coverage of the independently defined Hodge fiber remains a separate mathematical question.

## 1. Get the signs from the unified equation

Use [the owner's physical Equation III](../../GSTGraphV2UnifiedVerticalTelescope.lean#L100-L114) at the two simultaneous widths 1 and 2. At row $p$ put $d=3^p$ and take energy $E=4^K$. The graph gives

$$
 C(E)=\left\lfloor4(E\bmod d)/d\right\rfloor,\quad
 a(E)=\lfloor E/d\rfloor\bmod 3,\quad
 J(E)=3U(\lfloor(C(E)+4a(E))/3\rfloor)-U(C(E))-24a(E),
$$

where $U(0),U(1),U(2),U(3)=5,15,15,21$. Read the two differences

$$
 x=J(4E)-4J(E),\qquad y=J(16E)-16J(E).
$$

These are the two vertical potential differences $3P_{p+1}-P_p$ of the same graph. The following decision uses only $(x,y)$, in order.

1. Return idle if $y\le -200$ or $-120\le y<-40$.
2. Otherwise return plus if $y<-120$, or if $-8\le y\le24$ and $x\in\{16,6,24,-6\}$, or if $y\ge88$ and $x=18$.
3. Otherwise return minus.

To verify the rule put $t=\lfloor64(E\bmod d)/d\rfloor$ and $z=\lfloor t/4\rfloor$. For each fixed incoming state, the three possible trits give the following outputs.

| $z$ | 0 | 1 | 2 |
|---|---|---|---|
| 0 through 6, or 11 | + | 0 | − |
| 7 through 10 | − | 0 | + |
| 12 through 14 | 0 | + | − |
| 15 | 0 | − | + |

The width-one jump alone identifies trits 1 and 2 at $z=11,12$. The second width distinguishes them. The kernel checks all 192 cases in [GSTSConstructionField](../../GSTSConstructionField.lean). [GSTSPhysical](../../GSTSPhysical.lean) derives the finite computation from the uncompressed graph carries and trits.

**Build the exponent.** Start with $K_0=0$. At stage $i$ choose one of $K_i,K_i+3^i,K_i+2\cdot3^i$ to emit the requested sign at row $i+1$. The direct increment proof gives

$$
 4^{K+3^i}=4^K+3^{i+1}(1+3l)
$$

for a natural $l$. Thus each increment preserves the lower rows and advances exactly the current trit. The local table is a permutation, so exactly one choice works. Induction gives $K_n<3^n$. This is the owner's [self-read mechanism](../../GSTTheActConstruction.lean#L75-L102) in constructive increment form. It proves a bijection between the first $n$ signed rows and the $3^n$ possible exponents in this range. Infinite instructions have compatible finite exponent prefixes. No single finite exponent is asserted to encode every infinite string.

**Rational weights.** Read even and odd instruction positions as separate balanced towers, with weights $1,3,9,\ldots$. These give an integer numerator and a positive denominator. To encode an integer $a$, choose its balanced residue $e\in\{-1,0,1\}$ modulo three and continue with $(a-e)/3$. Every pair fits at a common finite depth. [GSTSScalar](../../GSTSScalar.lean) proves that every rational number is available. For example $K=1535$ on eight rows gives $17/23$. This arithmetic is used only when a rational combination is needed.

## 2. D-fold construction before the four events

Each raw pulse is the user's [persistent equation](../../GSTPersistentDFoldCore.lean#L61-L73) with the same reserve throughout,

$$
 (u,v)\longmapsto (v,Nv+u+B\Sigma).
$$

The zero fold and zero birth swap the slots. Pair a step with this swap on its left or right. The result is a signed addition in one slot with the other left unchanged. A pulse uses a raw birth or a single fold on the other slot. A pair of idle steps is the identity.

Suppose a program can add $b$ to the first slot. To add $Db$ to the second do the following, in order.

$$
 (u,v)\to(u+b,v)\to(u+b,v+D(u+b))
 \to(u,v+D(u+b))\to(u,v+Db).
$$

The third move adds $-b$ using the same raw letters. The fourth subtracts $Du$. No inverse of $D$ occurs. Exchanging the slot roles gives the other orientation. Sums concatenate and negatives reverse the requested sign. This proves the construction for every finite ordered expression, even when different folds do not commute. The initial contents are arbitrary. See [GSTSWave](../../GSTSWave.lean).

Use four leading signs for the event contrast, followed by the signs of the word. The exponent construction applies once to this full list. The first four instructions are $+,-,-,+$, given by $K=15$ modulo $81$. The following rows manufacture $b$ from zero memory using the specified raw slots. This separates the slots, which carry the real operations, from the graph, which determines how they fire.

## 3. DOT's authenticated events from the two slots

Let $F_i$ be an actual native crossing with return to the common original $X$. It may include a following fold. Write $R_i$ for the target action. Only the ordinary [crossing square](../../GSTPersistentDFoldGraph.lean#L37-L72) is used,

$$
 \mathrm{cl}_X(F_i r)=R_i(\mathrm{cl}_{\rm in}r).
$$

On a fixed world take $F_i$ as a realized word. For different worlds, use the previous slot, zero current slot and transported previous memory $x+z_j$ in the crossing formula. The current-slot fold contributes zero, and the genuine deposit is $y_j$. Keep the same old memory $x$ and deposit $y_j$ in a reference run. Use the actual last-slot difference

$$
 P_{ij}=(F_i(x+z_j)+y_j)-(F_ix+y_j).
$$

Independently run the target rules with the same inputs,

$$
 T_{ij}=R_i(\mathrm{cl}_{\rm in}x+\mathrm{cl}_{\rm in}z_j)+\mathrm{cl}_X y_j,\qquad
 B_{ij}=R_i(\mathrm{cl}_{\rm in}x)+\mathrm{cl}_X y_j.
$$

The square proves $\mathrm{cl}_X P_{ij}=T_{ij}-B_{ij}$. No desired Hodge class occurs in the construction. Only the isolated result of each edge is stacked. This subtraction is essential when the live incoming states for different channels differ.

## 4. Cancel the boundary without flattening the signal

For any read $f$ let $[f]=f_{11}-f_{10}-f_{01}+f_{00}$. If $f_{ij}=a_i+b_j$ then $[f]=0$. This kills graph incidence by taking the row head minus the column tail. It also kills the **actual** $B$ above, before applying DOT's quotient $q$. The mixed term survives,

$$
 [P]=(F_1-F_0)(z_1-z_0),\qquad [T]=\mathrm{cl}_X[P].
$$

Choose $F_1=L+D,\ F_0=L,\ z_1=a+b,\ z_0=a$. The offsets $L,a,x,y_0,y_1$ are unrestricted. The return is exactly $Db$. One may use the sum of realized operator pairs by the [owner's addition and composition rules](../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L210-L263). A sum of pairs is used here only as a program operation. It need not itself be an individual closed correspondence.

[GSTSClosedBirth](../../GSTSClosedBirth.lean) checks the equations. Its theorem `one_graph` joins the word and the packet. The naturality hypothesis is on the actual operators. There is no assumption of a matching cycle for a desired class. The graph carrying the instructions and the bipartite incidence graph of isolated events have different roles. The proof closes the latter.

## 5. Exact coverage on every original chart

Fix a finite list of reserve settings $z_0,\ldots,z_m$ and routes $F_0,\ldots,F_n$. Admit all their crossings with the references above. The following is a direct calculation inside DOT's construction.

A closed coefficient array has every row and column sum zero. Its entries $c_{ij}$ for $i,j>0$ determine the entire array,

$$
 c=\sum_{i,j>0} c_{ij}
   (e_{ij}-e_{i0}-e_{0j}+e_{00}).
$$

Indeed subtraction leaves only row zero and column zero, and closure then kills all remaining entries. Every such array already has zero boundary. Its full returned cycle is therefore

$$
 Pc=\sum_{i,j>0} c_{ij}(F_i-F_0)(z_j-z_0).
$$

This gives all outputs individually, including over the integers. No choice of basis for the Hodge fiber is involved. For a target probe $\lambda$, put $r_{ij}=\lambda(\operatorname{cl}_X((F_i-F_0)(z_j-z_0)))$. Simultaneously orient each rectangle by the sign of $r_{ij}$, using four idle signs for a zero. Section 1 puts the entire finite instruction stream on a single graph. The resulting authenticated packet evaluates to exactly $\sum_{i,j>0}|r_{ij}|$. If the probe fails on every packet it vanishes on every mixed difference.

Now use the [permanent geometry reserve](../../GSTPermanentGeometryReserve.lean#L39-L88) on any original $X,p$. The two route choices can be the diagonal and twice the diagonal. Their difference acts as the identity on actual cycles. Choose one fixed reserve setting $a$ and one further setting $a+b$ per raw codimension point letter $b$. The construction returns $b$ with unit coefficient. No source matching a requested Hodge class has been selected. For any finite list of letters the same two routes serve every column. Passing over finite lists gives the full actual native module, by the repository's finite presentation of native cycles. Conversely each output is an actual native cycle by construction. Even before taking Betti classes, closure has therefore lost nothing from the raw supply.

**Precise consequence for DOT's rank.** Write $A_X$ for the image of the actual native cycle map in the independently specified fiber $H$, and $U\subseteq A_X$ for the certified corrections. For the full family just constructed, the S image modulo corrections is exactly $A_X/U$. On finite charts use the displayed formula with only the chosen raw letters. When $H$ is finite dimensional the maximal rank difference over finite batches is

$$
 \max_E\{\operatorname{rank} M_E-\operatorname{rank} C_E\}
   =\dim A_X-\dim U.
$$

The upper bound follows because an authenticated closed packet lifts after correction. For attainment take a finite spanning subset of the raw class images modulo $U$ and include their rectangles. This is an existence statement for the maximum. It does not presume knowledge of a basis of $H$ consisting of native classes. A direction annihilating every native read still annihilates these packets.

## 6. Checks that expose hidden inputs

The [executable verification](s-construction-field.py) constructs exponents by successive increments, then reads them back independently using the unreduced physical jump formula. No floating-point approximation is used.

* With $J(u,v)=(v,-u)$, $M(u,v)=(0,2v)$ and raw letter $(1,0)$, the word $JM-MJ$ produces $(0,2)$. The set of slots contains only the raw source and the two operators. The test compares all 625 initial memories with coordinates from $-2$ through $2$.
* On the combined graph $K=42296195103$ with 24 rows, four signs control the rectangle and twenty execute that word. Take $L=I$, $D=J$, $a=(7,-5)$, $y_0=(12,5)$ and $y_1=(-14,4)$. At all 25 incoming memories tested, each separate boundary is nonzero. Their signed sum vanishes. The same packet has zero incidence and returns $(2,0)$. This is a CM arithmetic test.
* Before a source is chosen, the same program may act on formal expressions using only the unit, addition, signs and multiplication by individual coordinates. The script offers a fixed list of all ten quadratic monomials in four variables. One graph generates $xy-zt$ from that list with the first memory unchanged. No quadratic is a seed. A polynomial is only a candidate defining equation. Its existence does not determine the native Betti class of its support.

## 7. Where the universal assertion still requires mathematics

The new construction settles closure, nonzero boundary cancellation, exact coefficient arithmetic and the execution of composed words within this S family. For the target in [GSTHodgeProofSpine](../../GSTHodgeProofSpine.lean#L14-L32), one still needs to force a genuine native response to every nonzero missing probe on arbitrary original worlds. The available reads above exhaust $A_X$. No equation here proves that $A_X=H$. A programmable ordered list also does not, by itself, supply the required **single fixed realized fold and cyclic seed**. The canonical family and the universal strict orbit remain unverified. The Lean checks concern the stated algebraic and graph identities. The application to the repository's genuine geometry in Section 5 is a paper argument.
