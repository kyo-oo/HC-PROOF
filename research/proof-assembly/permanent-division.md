# Permanent division from the live support of α

This is a partial result for the universal GST project, based on GitHub commit
`ded34934bebe77465211c96f8dd44721aa745bd8`. The target remains
`GSTHodgeProofSpine.GSTHypothesis (canonicalGenuineFamilyOf inp)`
with the geometric inputs genuinely constructed. It requires one realized
correspondence word and a cyclic algebraic seed at each weight.

## What the construction uses

* The live support of α and division at a live coordinate come from
  GSTClassicalHodgeHandwrittenPiEquationDerivation.
* The letters are single addresses in the permanent packet space of
  GSTPermanentGeometryReserve. A pulse is a difference of finite packets.
* Reusing these pulses in a single wave follows the finite jet idea of
  GSTOwnerExoticGluing. Its termination is proved on the readings it
  actually reaches.
* The tests at the original scheme follow the Nov 12 source-birth correction.
  There is no supplied list of matching cycles or intersection-dual probes.

The recurrence below is new work using those ingredients. Its finite length
is a mathematical existence result. The address type can be infinite.
Deciding that no address qualifies may require noncomputable choice.

## Construction and proof

Fix an independent basis with coordinate readings $q_i$. Write $C$ for
the read after native birth. Choose a finite window $S$ covering the support
of α. Start with packet maps $L=B=0$ and no pinned channels. For a raw
address $d$ write $e_d$ for its unit packet. Form

$$
p_d=e_d-L(Ce_d),\qquad r(y)=y-C L(y).
$$

Request a pair $(i,d)$ with $i\in S$ and $q_i(Cp_d)\ne0$. Give first
priority to pairs for which $q_i(r(\alpha))\ne0$. If none have priority,
continue with any available pair. Stop when none are available. For a
successful request set $u=p_d/q_i(Cp_d)$ and update simultaneously

$$
L'(y)=L(y)+q_i(r(y))u,\qquad B'(y)=B(y)+q_i(y)u.
$$

The read of $p_d$ is $r(Ce_d)$, so all earlier pins stay zero on it.
The new pin is exact for every input. Every step consumes one fresh
channel and uses at most one fresh address. If $T$ is the set of pins,
the output uses at most $|T|\le |S|$ addresses. One positive integer
clears all packet coefficients for any particular output. This says
nothing about saturation of the integral Betti lattice.

Set $E=1-CB$. When adjoining a pulse, $E'$ kills $Cu$, since $B$ kills
every old remainder. Consequently $E'E'=E'E$. Iterating this identity
gives $(E')^{n+1}=E'E^n$. Induction along the actual requests yields

$$
E^{|T|+k}y=y-C L(y),\qquad
C\sum_{j<|T|}B E^j y=C L(y) \quad(k\ge0).
$$

At termination every residualized single address is silent throughout
$S$. Finite packet induction proves the same for every native packet.

## Where exactness can fail

On a full finite chart the **same** $E$ kills every native reading in
$|T|$ steps. Its stabilized remainder vanishes on exactly the representable
targets. If $T$ covers the chart, $L$ supplies all matching columns.
If $i$ was left out, the pure basis vector $b_i$ is missed by every
packet and is fixed by $E$ at every depth. On one channel a nonzero
letter gives exact division in one step. With no such letter the wave
is the identity. On the empty chart no step is needed.

On an infinite chart, matching α on its finite support can produce
unwanted readings elsewhere. The source_wave theorem reports this
possibility separately. For example a single letter with read $(1,1)$
matches $(1,0)$ on its live coordinate and leaks into the second.
In the full two-channel chart both channels see the raw letter, yet
after the first pin the corrected letter is zero. This is an abstract
test of the recurrence. It provides no counterexample on an actual
smooth projective variety.

## Remaining geometric obligation

The genuine arbitrary-world step would have to exclude an unpinned
direction using a property of scheme points and their true Betti classes.
The current argument cannot do that. A bound on the number of wave steps
only proves stabilization. The fixed wave acts on the read space.
Realization of a single cyclic correspondence word requires its own proof.

## Verification

The first three Lean files were checked with the repository toolchain.
The fourth file, GSTPermanentDivisionOriginal.lean, specializes the maps
to the original scheme and calls the existing seven-axis wave theorem.
Its imports require GSTPermanentGeometryReserve.olean, which was unavailable
locally. The adapter is unverified. The import registry check is independent
of Lean compilation. No public push or GitHub Actions pass is claimed.
