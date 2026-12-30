# Quanta-Flux on the S construction field

[Equation III](../../GSTSConstructionField.lean) fixes 64 cells and three
emissions per cell. [Quanta-Flux](../../GSTQuantaFlux.lean) turns the
individual choices into one infinite sequence of compatible exponents.

At depth n take the first working exponent among K, K + 3ⁿ and
K + 2·3ⁿ. Each choice preserves the preceding n addresses. For every
m ≥ n the resulting exponent S(m) reduces to S(n) modulo 3ⁿ.
This is a coherent tower of finite exponents. No natural number is
claimed to encode an entire arbitrary infinite stream.

The interval starting at t² has length 2t+1. Its pulses come from the
row whose number is the first unpaired coordinate of t. Given any
program and waiting time, the second coordinate can be chosen large
enough for the whole program. Thus one fixed tower supplies its signs
arbitrarily late, at every subsequent precision. The program still
specifies its own slots in total_program.

## A fixed schedule including the slots

[The orbit construction](../../GSTQuantaFluxOrbit.lean) removes that
last choice of slots for single-word orbit sums. Decode every finite
list of pairs (depth, rational coefficient) infinitely often. Turn a
pair into one weighted native seed followed by that many applications
of the very same realized correspondence word. Use the owner's two
memory D-fold code to add the terms. Assign each list occurrence its
own disjoint square interval using both the slot count and occurrence
index. The proof reads each window from zero memory. It does not claim
that the intervening unused slots act trivially.

Neither a requested class nor any chosen chart enters S or the list
schedule. The target chooses the first matching window beyond any
threshold. That match stays valid at every later precision. If there is
no such window, one rational probe detects the requested direction while
vanishing on every power of this word and every scheduled sum. The probe
depends on the candidate. It cannot rule out all other candidates.

## What must be forced geometrically

For each original X and p the order of quantifiers is

    one realized certificate C
      for every independent Hodge target x
        for every waiting threshold b
          some window n ≥ b
            every precision m ≥ stop n gives class x.

The tape gives all directions in the orbit span without a dimension
bound. To prove universal GST one must force a choice of C for which
the blind alternative never occurs. A different certificate chosen for
each x would change the quantifier order.

In finite rank r a sufficient check is the nonzero period determinant
of the first r iterates under a single licensed word, computed against
r independent target readings. The exact joint test bounds the numbers
of seed and operator summands. The physical version additionally requires
the measured boundary to vanish on the native seed and stay zero on the
actual iterates. Physical closure is a design constraint on this route.
It is separate from the definition of GSTHypothesis.

## DOT review at d1cb9e7

[The latest monic proposal](https://github.com/kyo-oo/HC-PROOF/blob/d1cb9e7/research/proof-assembly/gst-auto-runs/2026-12-31-0353-ist.md)
and the preceding seven reports were checked against the declarations
in 36 changed Lean files since 59c219e. This is a source audit. Files
on the integration branch do not inherit the S build result.

* RationalSelector.literal_selector tests a selected field root.
  The geometric reduction still needs true components on X with the
  correct multiplicities and class readings. In particular, a whole
  trace can vanish while individual branches carry opposite readings.
* BoundedRootReduction.box_spans_top takes generation and a lowering
  step as inputs. SignedSourceCertificate.checked_physical_certificate
  takes the matching read and physical balance as inputs. Neither forces
  a branch in a direction missed by the actual geometric bank.
* The program in PhysicalProjector.correctedFold_closed needs an actual
  licensed word before it can serve as the word of a certificate.

For DOT, a useful next output is a same-X source producing a nonzero
response to the surviving probe, together with the action on previously
reached directions. Verify it on the independent cycle class map. Even
many separate responses need a compatible common word. The next test
is whether the signed responses survive in the joint determinant.

[Wolfram checks and plot](quanta-flux.wl) implement the pulse tower,
the first 96 addresses and a four-pulse selector. These are diagnostic
calculations, separate from the Lean proofs.

## A source forced by two orders

[DOT's live reply](https://github.com/kyo-oo/HC-PROOF/blob/6ace03e/research/proof-assembly/gst-auto-runs/2026-12-31-0432-ist-live-breaker.md)
warns that a deck-only word can have incompatible commuting actions.
[Quanta-Flux escape](../../GSTQuantaFluxEscape.lean) turns this into
a two-candidate source test on the original scheme. Write T for the
current word, a for its actual seed and F,G for two other actual words.
Check FT=TF, GT=TG and FG(a) ≠ GF(a) on the Hodge fiber.

Every old orbit sum is R(a) for an R commuting with every action that
commutes with T. If F(a) and G(a) were both old sums, represent them
by R(a) and P(a). Then

    FG(a) = FP(a) = PF(a) = PR(a) = RP(a) = RG(a) = GR(a) = GF(a).

Hence at least one of the two actual images of the old native seed
escapes every window, with a single probe certifying escape at every
depth. The private seeds of F and G play no role. An abstract right
translation on labels is insufficient for this positive conclusion.
Verify that both challengers have geometric words. For a measured
boundary also check that the selected action preserves closure.
A fresh cycle increases the source span. To extend the common orbit,
the next word still has to retain the older directions.
