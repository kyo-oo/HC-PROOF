# Actual boundary repair in the permanent D-fold

[DOT's audit](https://github.com/kyo-oo/HC-PROOF/blob/ccb98260da5f7933e44e92b9349d4df43d16d315/research/proof-assembly/gst-astra-native-corrections.md) caught a mistake in my earlier interpretation. The four reference terms in [the original calculation](gst-s-one-graph.md) cancel because each is a row term plus a column term. A physical boundary need not have that form. Even a returned unit with class 1 can have actual boundary 1 while its reference contrast is zero.

## What lives on the original chart

Use the owner's [permanent packet](../../GSTPermanentGeometryReserve.lean) on a fixed $X,p$. Let $B$ read the **joint physical boundary and incidence** of the actual addresses. Include every available correction address in the same read, including its incidence. Let $F$ read the class in the independently specified target. Use the original class itself whenever exact equality is required. All addresses need native provenance. The construction takes the two reads and finite separating observation windows. It takes no list of desired representatives.

In [the 03:23 controller](https://github.com/kyo-oo/HC-PROOF/blob/0c0b51b3517d40245716498e0360ac446045686e/research/proof-assembly/gst-auto-runs/2026-12-30-0323-ist.md) run the [permanent requests](../../GSTPermanentDivision.lean) first on $B$ with target zero. The fallback rule keeps firing until no live address remains. Call the returned controller $U$. Each request is an actual normalized residual pulse. The pinned-channel invariant yields $BUB=B$. Now run the same requests on $F R$ with target $\alpha$, where $R a=a-U(Ba)$. Call the second controller $L$ and put $V=R L$. Every second-pass pulse after $R$ is closed. For every closed $a$ we have $F V F a=F a$. The [Lean construction](../../GSTSPhysicalRepair.lean) returns both request histories. Finite separating windows are premises about the independent reads.

## Recover the class that the first repair would discard

Subtracting $U(Ba)$ alone can throw away the very class sought. Feed its removed class through the closed controller. Keep this correction indexed by the boundary so different packets with that boundary can share it.

$$
C(k)=Uk-V(F(Uk)),\qquad P(a)=a-C(Ba).
$$

We get $BP(a)=0$, $P(a)=a$ on every already closed packet, and
$$
F(Pa)=F(V(Fa)),\qquad F(C(Ba))=Fa-F(V(Fa)).
$$

In particular the class lost is determined by the joint boundary. The same $C(k)$ works for every packet with that boundary. Its class vanishes exactly when some class-zero packet with that same boundary exists. If such a packet exists, the controller constructs one without requiring it as input. The proof applies the displayed identity to that packet. Conversely take $C(k)$ itself.

## Apply the rule inside the owner's two memories

The [original D-fold](../../GSTPersistentDFoldCore.lean) forms $w=Nv+u+b$, where $b$ is the permanent birth at this step. For closed incoming slots, carry forward

$$
(u,v)\longmapsto(v,\ Nv+u+b-C(B(Nv)+B b)).
$$

The fold and birth may cancel each other's class loss. Testing them separately can reject a valid step. The theorem **tick** tests the combined step and keeps the old memories. This is a construction on the packet carrier. A class-natural operator on packets still needs separate evidence of realization as a strict correspondence.

The [Wolfram test](../computations/GSTSPhysicalRepair.wl) uses four addresses and independent joint and class reads. The first and fourth addresses lose $(0,1)$ and $(0,-1)$ separately. Their joint boundary is $(1,-1)$. The chosen correction replaces the pair by the second and fourth addresses with zero joint boundary and unchanged class $(2,0)$. All 81 signed inputs checked. This example tests the controller algebra only.

## Execute the prefix on the same memories

[GSTSContinuousReturn](../../GSTSContinuousReturn.lean) uses the four signs of row program 15. Put the four repaired packets in the four birth slots. Each one is computed from its original reserve packet, with no desired class inserted. Beginning at any two memories $(u,v)$ with $Bv=0$, every prefix leaves the first memory at $u$ and the second physically closed. The final state is $(u,v+P(a))$ where $a=p_{11}-p_{10}-p_{01}+p_{00}$. This follows by executing all four instructions and using additivity of repair. The result has the intended second class exactly when a class-zero packet has joint boundary $Ba$. No silent reset or independent per-entry class preservation is required. The packet instructions carry finite rational reserve combinations. The proof covers these four births, without asserting they are individual strict correspondences.

## The universal test

The class loss of a requested $\alpha$ is $\alpha-F(V\alpha)$. Its vanishing is equivalent to a closed packet for that target. The construction supplies a checkable output on every input. It does not force that loss to vanish on the independent Hodge fiber. The geometric read $B$ must also be supplied by actual events on the chart. Nothing here designates the separable reference as that read or bypasses the original single-word requirement.
