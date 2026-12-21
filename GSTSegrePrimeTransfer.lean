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

W30-K07 REPAIR RECORD — the four adapter sites (research/proof-assembly/r9/ROUND.md:20, ":164/:168/
:169-172/:173-176"), statements BYTE-FROZEN, P1 kept explicit per the residue
ledger (the irreducibility is a separate agent's strike; nothing here assumes
it — the hypothesis stays at §1, the §3 adapters, and this file never reads the
form's body):
* SITE :164-169 (the P1→row adapter `segre_quadric_ring_isPrime_of_irreducible`
  + its statement): the glue rides §1's UFD transfer, whose UFD instance line
  bundled TWO instance searches (the ℂ-side field path + the
  MvPolynomial-over-UFD path) against the file's own one-instance-demand-per-
  line isolation design — the P2b fallback (i) ladder is now INSTALLED (§1:
  `hufdC` then `hufd`), so an rc2 resolver failure pinpoints the broken link.
* SITE :168-169 (the P2 glue — the routing through §1 into §2): the chain's
  last inline anonymous link (§2's C1 span-primality, hand-rolled inline) is
  extracted and minted as the NAMED fully-pinned adapter
  `quadIdeal_isPrime_of_prime` (§1.5, general m) — the patch source the
  discharge module's own flagged P4 sites (GSTQuadricTruncationPrimalityDischarge
  .lean:164 `Prime.not_isUnit` — an rc2 DEAD name per the R8-BRIEF law-3 list /
  :168 `Prime.dvd_or_dvd` / :169-172 + :173-176 the two hand-rolled
  `Ideal.mem_span_singleton` constructions) name as their repair ("patch this
  adapter from K05's minted transfer"); §2's C1 now consumes it by name.
* SITE :169-172 (the row→gate adapter `quadricTruncationPrimality_one_of_prime`'s
  statement + its §3 receipt): the probe's `Nat.lt_one_iff` fallback, promised
  "in the NOTES" but never minted anywhere, is now installed INLINE at the
  collapse — a name-level respell if the omega engine ever bleeds.
* SITE :173-176 (the same adapter's proof engine `intro/omega/subst`): the §4
  receipts battery is completed — `#print axioms
  quadricTruncationPrimality_one_of_prime` (the only one of the five minted
  reductions missing from the `#print axioms` battery) and the §1.5 `#check`
  added.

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
"that is P2, K05's war").  The `haveI`s isolate the instance demands to one line
each; if either fails at CI, the repair is local. -/

theorem quadricForm_one_prime_of_irreducible
    (h : Irreducible (GSTQuadricRing.quadricForm 1)) :
    Prime (GSTQuadricRing.quadricForm 1) := by
  -- P2a: the domain instance — pinned at MvPolynomial_Basic_Algebra.lean:204
  -- (`instance [IsCancelAdd R] [IsDomain R] : IsDomain (MvPolynomial σ R)`).
  haveI hdom : IsDomain (GSTQuadricRing.quadRing 1) := inferInstance
  -- P2b: the UFD ladder (SITE :164 repair — the file's own fallback (i),
  -- installed): ONE instance demand per line, so an rc2 resolver failure
  -- pinpoints the broken link.
  --   link 1, the field side: `UniqueFactorizationMonoid ℂ` from the
  --   `Field ℂ`-side path (instance RESOLUTION, no name cited — no
  --   dead-name risk).
  haveI hufdC : UniqueFactorizationMonoid ℂ := inferInstance
  --   link 2, the polynomial side: `MvPolynomial (Fin 4) ℂ` over the UFD ℂ
  --   (the Mathlib MvPolynomial-over-UFD instance, resolved with link 1's
  --   local instance already in the cache).
  haveI hufd : UniqueFactorizationMonoid (GSTQuadricRing.quadRing 1) :=
    inferInstance
  -- the authorized glue (the pin carries no UFD files, so this is the file's
  -- one unpinned NAME).  CI fallbacks, both still live:
  --   (i)  the ladder above resynthesized by `exact` at the named instance
  --        (`MvPolynomial.instUniqueFactorizationMonoid` + the ℂ-side UFD
  --        instance path) instead of `inferInstance`;
  --   (ii) the transfer respelled through `irreducible_iff_prime` at
  --        `EuclideanDomain`/`WfDvdMonoid` if the rc2 namespace moved it.
  exact (UniqueFactorizationMonoid.irreducible_iff_prime).mp h

/-! ## §1.5 Receipt B′ — the pinned element-prime → span-prime adapter

SITE :168 repair (the P2 glue's named link): the general-`m` form of §2's C1
link, minted as a NAMED theorem so the campaign owns a fully-pinned
element-prime → span-prime adapter.  ROUTE: the corpus's own `show`-bridge
(the def-pair `quadIdeal m = Ideal.span (quadFormSet m)`,
`quadFormSet m = {quadricForm m}`, GSTQuadricRing.lean:122-123 + :136-137)
into `Ideal.span_singleton_prime hp.ne_zero hp` — the PIN-ATTESTED spelling
(arg order ne-zero-then-Prime; usage RingTheory_Ideal_Height.lean:566, the
`hxp : Prime x` binder at :564; `hp.ne_zero` is the pin-attested accessor
`Prime.ne_zero` at the same site).  ZERO Prime-projections — unlike the
probe-era hand-rolls.

THE K07 PATCH SOURCE: the discharge module's flagged P4 adapter
(`GSTQuadricTruncationPrimalityDischarge.lean:146-176`, "THE ADAPTER:
ELEMENT-PRIME TO SPAN-PRIME", its four unpinned micro-API sites :164
`Prime.not_isUnit` — an rc2 DEAD name per the R8-BRIEF law-3 list — / :168
`Prime.dvd_or_dvd` / :169-172 + :173-176 the two hand-rolled
`Ideal.mem_span_singleton` constructions) names THIS module as its repair
source ("patch this adapter from K05's minted transfer"): the one-line patch
is `GSTSegrePrimeTransfer.quadIdeal_isPrime_of_prime m hp` at its :157
signature. -/

/-- **THE ELEMENT-PRIME → SPAN-PRIME ADAPTER** — `Prime (quadricForm m)` gives
`(quadIdeal m).IsPrime` at every `m`, through the pinned span-singleton
primality route. -/
theorem quadIdeal_isPrime_of_prime (m : ℕ)
    (hp : Prime (GSTQuadricRing.quadricForm m)) :
    (GSTQuadricRing.quadIdeal m).IsPrime := by
  show (Ideal.span
    ({GSTQuadricRing.quadricForm m} : Set (GSTQuadricRing.quadRing m))).IsPrime
  exact Ideal.span_singleton_prime hp.ne_zero hp

/-! ## §2 Receipt C — the m=1 Segre row, from `Prime (quadricForm 1)`

The row's ideal is `⊥` (§0), i.e. the row IS `⊥`-primality in the quadric
quotient — the Segre quadric's coordinate ring is a domain.  Route (every link
pinned):

* C1 `quadIdeal 1` is prime: §1.5's pinned adapter at `m = 1`
  (`quadIdeal_isPrime_of_prime 1 hp` — the span-singleton primality of the
  form, `Ideal.span_singleton_prime hp.ne_zero hp`, pin usage
  RingTheory_Ideal_Height.lean:566, `open Ideal` at :28; `hxp : Prime x` binder
  at :564; arg order ne-zero-then-Prime).  `hp.ne_zero` is the pin-attested
  accessor (RingTheory_Ideal_Height.lean:566, :569).
* C2 the fourth-iso span receipt: the image of `quadIdeal 1` in the quotient is
  `⊥` — `Ideal.map_le_iff_le_comap` (pin tmp.lean:76) +
  `RingHom.ker_eq_comap_bot` (pin tmp.lean:757) + `Ideal.mk_ker` (pin
  RingTheory_Ideal_KrullsHeightTheorem.lean:89; usages :122/:157/:160/:162/:176/:177).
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
  -- C1: the quadric ideal is prime (§1.5's pinned adapter at m = 1).
  haveI hJI : (GSTQuadricRing.quadIdeal 1).IsPrime :=
    quadIdeal_isPrime_of_prime 1 hp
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
the probe's `Nat.lt_one_iff` respell is installed INLINE at the collapse — a
name-level fallback if the tactic engine ever bleeds).  The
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
  -- SITE :169-172 repair (the named fallback, now in-file): if the omega
  -- engine ever fails on the `p < 1` collapse, respell it as
  --   have hp0 : p = 0 := (Nat.lt_one_iff.mp hp)
  -- (the probe's own `n < 1 ↔ n = 0` route).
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

Receipts: the frozen statements + the four minted reductions (the probe's
verbatim mint) + the §1.5 patch-source adapter; the `#print axioms` battery
covers EVERY minted reduction (SITE :173-176 repair: the row→gate reduction's
receipt was missing from the battery). -/

#check (GSTQuadricTruncationZ.QuadricTruncationPrimality 1)
#check (GSTQuadricSeeds.quadSideIdeal 1
  (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime
#check @quadricForm_one_prime_of_irreducible
#check @quadIdeal_isPrime_of_prime
#check @segre_quadric_ring_isPrime_of_prime
#check @segre_quadric_ring_isPrime_of_irreducible
#check @quadricTruncationPrimality_one_of_prime
#check @quadricTruncationPrimality_one_of_irreducible

#print axioms quadricForm_one_prime_of_irreducible
#print axioms quadIdeal_isPrime_of_prime
#print axioms segre_quadric_ring_isPrime_of_prime
#print axioms segre_quadric_ring_isPrime_of_irreducible
#print axioms quadricTruncationPrimality_one_of_prime
#print axioms quadricTruncationPrimality_one_of_irreducible

end GSTSegrePrimeTransfer
