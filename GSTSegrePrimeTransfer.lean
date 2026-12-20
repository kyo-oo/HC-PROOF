/-
R8-K05 — THE m=1 SEGRE PRIME TRANSFER (C10 keystone, P2 + the m=1 Segre row).

The FINISHED P2 slice of the staged route minted as a probe by W27-K5
(`strike-drops/wave27/K/GSTSegreProbe.lean`): the module that gets from

  Irreducible (GSTQuadricRing.quadricForm 1)          -- P1, K01/K02/K03's battle
    to  Prime (GSTQuadricRing.quadricForm 1)          -- §1, the UFD transfer
    to  (quadSideIdeal 1 (quadTruncKept 1 0)).IsPrime  -- §2, the m=1 Segre row
    to  GSTQuadricTruncationZ.QuadricTruncationPrimality 1  -- §3, row 1

at the pinned definitions (quadRing GSTQuadricRing.lean:93-94, quadricForm :101-104,
quadFormSet :122-123, quadIdeal :136-137, quadQuotient :155-156; quadSideIdeal
GSTQuadricSeeds.lean:94-96; quadTruncKept + QuadricTruncationPrimality
GSTQuadricTruncationZ.lean:131-132 / :195-196).  The frozen statements of the probe
§3-§4 are minted VERBATIM, hypothesis-carried (`…_of_prime` / `…_of_irreducible`);
when P1 lands, delete the hypothesis, drop the suffix (K07's discharge weld).

ROUTE UPGRADE vs the probe (the "complete/verify" of the staged route), driven by
pin receipts absent at probe time: the probe's §0-§2 hand-rolled quotient-domain
wing (`ideal_bot_isPrime`, `quotient_nontrivial_of_not_isUnit`,
`quotient_noZeroDivisors_of_prime` — carrying P4 micro-API risks
`Ideal.Quotient.inductionOn₂`, `Prime.not_isUnit`, `Prime.dvd_or_dvd`, a
3-component `IsUnit` anonymous constructor that does NOT elaborate against
`IsUnit a = ∃ u : aˣ, ↑u = a`, and the m=1/0-vs-mk defeq bridges) is REPLACED by
the algebra-side chain, every link pinned at research/pin/mathlib-51e6992/:

  (⊥ : Ideal (quadQuotient 1)).IsPrime
    = ((quadIdeal 1).map (Ideal.Quotient.mk (quadIdeal 1))).IsPrime   [§0+receipt B]
    ← Ideal.isPrime_map_quotientMk_of_isPrime le_rfl                 [pin, KHT:331-335]
  under [quadIdeal 1.IsPrime], from
    (quadIdeal 1).IsPrime = (Ideal.span {quadricForm 1}).IsPrime     [show-bridge]
    ← Ideal.span_singleton_prime hp.ne_zero hp                       [pin-use, Height:566]
  from hp : Prime (quadricForm 1), from
    UniqueFactorizationMonoid.irreducible_iff_prime.mp h             [§1, the UFD transfer]
  from h : Irreducible (quadricForm 1)                               [P1's residue, explicit]

Same spine, same frozen statements, same residues; only the row-2 proof internals
upgraded from unpinned hand-rolls to pinned Mathlib.  The retired probe receipts
stay documented in the NOTES (RISKS) with their green respellings, so the CI
repair agent can re-enter them if a pin link bleeds.

POSTURE: DRAFT-NOT-COMPILED (corpus convention; no Lean toolchain exists in this
sandbox — CI is the only arbiter).  Zero banned tokens; not registered in any
lakefile (rc2-safe); zero repo writes.  Import cone: {Mathlib, GSTQuadricRing,
GSTQuadricSeeds, GSTQuadricTruncationZ} — the probe's own set, acyclic leaf.
-/

import Mathlib
import GSTQuadricRing
import GSTQuadricSeeds
import GSTQuadricTruncationZ

namespace GSTSegrePrimeTransfer

/-! ## §0 Receipt A — the m=1, p=0 truncation ideal IS `⊥`

`quadTruncKept 1 0` keeps ALL of `Fin 4` (def `quadTruncKept m p i ≡ (i:ℕ) < 2m+2-p`,
GSTQuadricTruncationZ.lean:131-132; at m=1, p=0: `< 4`), so the killed-variable span
is empty.  The proof is the corpus's own `quadTruncIdeal_mono` pattern
(GSTQuadricTruncationZ.lean:168-178): `rw`-unfold `quadSideIdeal`, then the
`Ideal.span_le` + `rintro _ ⟨j, rfl⟩` + killed-subtype-absurd chase.  PINS:
`Ideal.span_le` (pin RingTheory_Ideal_Span.lean:71), `le_antisymm` (pin tmp.lean:1328;
corpus twin GSTQuadricSeeds.lean:187), `bot_le` (pin tmp.lean:595), `absurd`
(corpus twin GSTQuadricSeeds.lean:377), `Fin.isLt` (corpus twin GSTQuadricTruncationZ
.lean:137 `i.isLt` — the probe's `Fin.is_lt` respelled to the family idiom). -/

theorem quadSideIdeal_allKept_eq_bot :
    GSTQuadricSeeds.quadSideIdeal 1 (GSTQuadricTruncationZ.quadTruncKept 1 0) = ⊥ := by
  rw [GSTQuadricSeeds.quadSideIdeal]
  refine le_antisymm (Ideal.span_le.2 ?_) bot_le
  rintro _ ⟨j, rfl⟩
  exact absurd j.1.isLt j.2
  -- P1: if the `absurd` defeq (`quadTruncKept 1 0 j.1` vs `(j.1:ℕ) < 2*1+2-0`) is
  -- not accepted at rc2's unifier, bridge it the Z-twin way:
  --   have hj := j.2
  --   change ¬ ((j.1 : ℕ) < 2 * 1 + 2 - 0) at hj
  --   exact absurd j.1.isLt hj
  -- (`change`/`show`-bridges are the green corpus idiom: GSTQuadricTruncationZ.lean:158,
  -- :174-175.)

/-! ## §1 Receipt B — the UFD transfer (P2): `Irreducible → Prime` at quadRing 1

`quadRing 1` is an abbrev for `MvPolynomial (Fin 4) ℂ` (GSTQuadricRing.lean:93-94),
so this is instance resolution (ℂ a field; `IsDomain (MvPolynomial σ R)` is pinned
at MvPolynomial_Basic_Algebra.lean:204) plus the one authorized glue lemma
`UniqueFactorizationMonoid.irreducible_iff_prime` — the P2 residue named by the
K05 task order and by the K04 doubter receipt (R8-K04/DOUBT-RECEIPT.md:158-159:
"that is P2, K05's war").  The two `haveI`s isolate the instance demands to one
line each; if either fails at CI, the repair is local. -/

theorem quadricForm_one_prime_of_irreducible
    (h : Irreducible (GSTQuadricRing.quadricForm 1)) :
    Prime (GSTQuadricRing.quadricForm 1) := by
  -- P2a: the domain instance — pinned at MvPolynomial_Basic_Algebra.lean:204
  -- (`instance [IsCancelAdd R] [IsDomain R] : IsDomain (MvPolynomial σ R)`).
  haveI hdom : IsDomain (GSTQuadricRing.quadRing 1) := inferInstance
  -- P2b: the UFD instance — PIN GAP (research/pin/mathlib-51e6992/ carries no
  -- UniqueFactorizationDomain files).  Authorized glue per the task order; the
  -- chain resolves `MvPolynomial (Fin 4) ℂ` through the MvPolynomial-over-UFD
  -- instance with `UniqueFactorizationMonoid ℂ` from the field.  CI owns the
  -- verdict; the fallback spellings for the repair agent:
  --   (i)  `MvPolynomial.instUniqueFactorizationMonoid` (+ `Field ℂ`-side UFD
  --        instance path) resynthesized by `exact` instead of `inferInstance`;
  --   (ii) the transfer respelled through `irreducible_iff_prime` at
  --        `EuclideanDomain`/`WfDvdMonoid` if the rc2 namespace moved it.
  haveI hufd : UniqueFactorizationMonoid (GSTQuadricRing.quadRing 1) :=
    inferInstance
  exact (UniqueFactorizationMonoid.irreducible_iff_prime).mp h

/-! ## §2 Receipt C — the m=1 Segre row, from `Prime (quadricForm 1)`

The row's ideal is `⊥` (§0), i.e. the row IS `⊥`-primality in the quadric
quotient — the Segre quadric's coordinate ring is a domain.  Route (every link
pinned):

* C1 `quadIdeal 1` is prime: it IS `Ideal.span {quadricForm 1}` (defs
  GSTQuadricRing.lean:136-137 + :122-123, bridged by `show`), and
  `Ideal.span_singleton_prime hp.ne_zero hp` (pin usage
  RingTheory_Ideal_Height.lean:566, `open Ideal` at :28; `hxp : Prime x` binder
  at :564; arg order ne-zero-then-Prime) lands it.  `hp.ne_zero` is the
  pin-attested accessor (RingTheory_Ideal_Height.lean:566, :569).
* C2 the fourth-iso span receipt: the image of `quadIdeal 1` in the quotient is
  `⊥` — `Ideal.map_le_iff_le_comap` (pin tmp.lean:76) +
  `RingHom.ker_eq_comap_bot` (pin tmp.lean:757) + `Ideal.mk_ker` (pin
  RingTheory_Ideal_KrullsHeightTheorem.lean:89; usages :122/:157/:160/:176/:177).
* C3 `Ideal.isPrime_map_quotientMk_of_isPrime le_rfl` (pin
  RingTheory_Ideal_KrullsHeightTheorem.lean:331-335: `{I p : Ideal R} [p.IsPrime]
  (h : I ≤ p) : (p.map (Ideal.Quotient.mk I)).IsPrime`; qualified use :364-365)
  transports C1's primality across C2's equality to the `⊥`-row.

The retired probe alternative (⊥-primality via `Ideal.isPrime_bot`, pin
RingTheory_Ideal_Prime.lean:91-93, fed by hand-rolled `Nontrivial` +
`NoZeroDivisors` of the quotient) is documented in the NOTES RISKS. -/

theorem segre_quadric_ring_isPrime_of_prime
    (hp : Prime (GSTQuadricRing.quadricForm 1)) :
    (GSTQuadricSeeds.quadSideIdeal 1 (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime := by
  -- C1: the quadric ideal is prime (span-singleton primality at the form).
  haveI hJI : (GSTQuadricRing.quadIdeal 1).IsPrime := by
    show (Ideal.span
      ({GSTQuadricRing.quadricForm 1} : Set (GSTQuadricRing.quadRing 1))).IsPrime
    exact Ideal.span_singleton_prime hp.ne_zero hp
  -- C2: the fourth-iso span receipt — the quadric ideal dies in its own quotient.
  have hmapbot : (GSTQuadricRing.quadIdeal 1).map
      (Ideal.Quotient.mk (GSTQuadricRing.quadIdeal 1)) =
      (⊥ : Ideal (GSTQuadricRing.quadQuotient 1)) := by
    refine le_antisymm ?_ bot_le
    rw [Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact le_rfl
  -- C3: the row — ⊥-primality in the quadric quotient, by image-primality.
  have hrow : (⊥ : Ideal (GSTQuadricRing.quadQuotient 1)).IsPrime := by
    rw [← hmapbot]
    exact Ideal.isPrime_map_quotientMk_of_isPrime le_rfl
  rw [quadSideIdeal_allKept_eq_bot]
  exact hrow

/-! ## §3 Receipt D — the two frozen rows, reduced to the P1 residue

`quadricTruncationPrimality_one_of_prime` collapses `p < 1` to `p = 0` by `omega`
(the corpus's own kept-set arithmetic engine, GSTQuadricTruncationZ.lean:146-147;
the probe's `Nat.lt_one_iff` kept as a named fallback in the NOTES).  The
`…_of_irreducible` wrappers ride §1's UFD transfer. -/

theorem segre_quadric_ring_isPrime_of_irreducible
    (h : Irreducible (GSTQuadricRing.quadricForm 1)) :
    (GSTQuadricSeeds.quadSideIdeal 1 (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime :=
  segre_quadric_ring_isPrime_of_prime
    (quadricForm_one_prime_of_irreducible h)

theorem quadricTruncationPrimality_one_of_prime
    (hrow : (GSTQuadricSeeds.quadSideIdeal 1
        (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime) :
    GSTQuadricTruncationZ.QuadricTruncationPrimality 1 := by
  intro p hp
  have hp0 : p = 0 := by omega
  subst hp0
  exact hrow

theorem quadricTruncationPrimality_one_of_irreducible
    (h : Irreducible (GSTQuadricRing.quadricForm 1)) :
    GSTQuadricTruncationZ.QuadricTruncationPrimality 1 :=
  quadricTruncationPrimality_one_of_prime
    (segre_quadric_ring_isPrime_of_irreducible h)

/-! ## §4 The P1 residue (carried openly; K01/K02/K03's battle, not this module's)

The ONLY missing input to delete-hypothesis-and-rename (K07's discharge) is
`Irreducible (GSTQuadricRing.quadricForm 1)` — the two-pair battle (probe §5's
blueprint; K04's lattice audit: every leaf unit-dies or contradiction-dies).
Its first receipt, `quadricForm 1 = X 0 * X 3 + X 1 * X 2`, is K06's P3 drop
(`strike-drops/R8-K06/GSTSegreBattleReceipt.lean`) — NOT imported here (drop,
not repo-registered; and this route never reads the form's body: the transfer
and the row treat `quadricForm 1` as an opaque element of `quadRing 1`).

Receipts: the frozen statements + the four minted reductions. -/

#check (GSTQuadricTruncationZ.QuadricTruncationPrimality 1)
#check (GSTQuadricSeeds.quadSideIdeal 1
  (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime
#check @quadricForm_one_prime_of_irreducible
#check @segre_quadric_ring_isPrime_of_prime
#check @segre_quadric_ring_isPrime_of_irreducible
#check @quadricTruncationPrimality_one_of_prime
#check @quadricTruncationPrimality_one_of_irreducible

#print axioms quadricForm_one_prime_of_irreducible
#print axioms segre_quadric_ring_isPrime_of_prime
#print axioms segre_quadric_ring_isPrime_of_irreducible
#print axioms quadricTruncationPrimality_one_of_irreducible

end GSTSegrePrimeTransfer
