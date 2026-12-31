# S return independent of the global encoding

This addresses the original-cycle counterexample in [DOT's 04:23 review](https://github.com/kyo-oo/HC-PROOF/blob/93d858865ce7fac7ab0da31dc5b5d05d52b51dbf/research/proof-assembly/gst-auto-runs/2026-12-30-0423-ist.md). Fix the owner's original chart $k=(X,p)$. Write $G$ for its actual [permanent birth](../../GSTPermanentGeometryReserve.lean), $B$ for the independent boundary and incidence read and $F=\mathrm{cl}_X G$. Equality of class readings does not imply equality of the returned native cycles.

## First use the packets that are zero on this chart

A global packet can have $Ga=0$ and $Ba\ne0$. Before the two [physical repair](gst-s-physical-repair.md) runs, make each such zero-cycle packet available as a temporary reserve letter. Each temporary letter expands into finitely many original addresses. The actual first run uses only the boundary observations. Exhaust the owner's permanent request rule and expand its output. This gives a controller $L$ satisfying

$$GL=0,\qquad BLBa=Ba\quad\text{whenever }Ga=0.$$

The second equality follows by firing the single temporary address indexed by $a$ in the replay identity. It requires no chosen lift of a Hodge class.

Let $U,V$ be the two previous controllers. Before charging the whole reserve, remove the part that the temporary letters can pay. Use

$$U'=L+U(I-BL),\qquad P'=I-(U'-VFU')B.$$

For every packet $a$, the old replay identity applied to $a-LBa$ gives $BU'Ba=Ba$. Hence all the physical repair receipts still hold. If $Ga=0$, then $U'Ba=LBa$, so $GU'Ba=0$ and $FU'Ba=0$. Thus $GP'a=0$. Two encodings of one actual cycle now give the same repaired cycle.

## Return to the original chart

Define $RZ=GP'(\mathrm{encode}_k Z)$. The owner's birth of this encoding equals $Z$. Independence of encoding gives additivity and rational scaling without an assumed linear encoder. The return fixes closed packets and has closed outputs. Consequently $R^2=R$ and $RZ=Z$ exactly for cycles admitting a closed encoding.

[GSTSRootReturn](../../GSTSRootReturn.lean) proves the three controller steps and the descent law. [GSTSOriginalReturn](../../GSTSOriginalReturn.lean) applies them to the original scheme, codimension and cycle map. The requested class $x$ is compared to $\mathrm{cl}_X(G(Vx))$ in the original cohomology. The test succeeds exactly when some fixed cycle of $R$ has class $x$.

This result uses finite separating windows and the full global reserve. A restricted slot cannot spend temporary letters unavailable at that slot. The construction removes the encoding ambiguity for actual cycles. It does not infer from the Hodge type of $x$ that the final comparison succeeds, or realize $R$ as one strict correspondence.
