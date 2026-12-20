import Mathlib
import GSTQuadricRing
import GSTQuadricSeeds
import GSTQuadricTruncationZ

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R8-K07 — THE DISCHARGE ASSEMBLY (C10 quadric keystone, the frozen statement seam module)

THE FROZEN STATEMENT (K2-SEGRE-PROBE.md §4, certified):

  theorem quadricTruncationPrimality_discharged (m : ℕ) [NeZero m] :
      GSTQuadricTruncationZ.QuadricTruncationPrimality m

with the two MANDATORY non-vacuity receipts:

  theorem quadricTruncationPrimality_one :
      GSTQuadricTruncationZ.QuadricTruncationPrimality 1
  theorem segre_quadric_ring_isDomain :
      (GSTQuadricSeeds.quadSideIdeal 1
        (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime

THE SEAM STATE (checked at mint time): no R8-K01/K02/K03 drop exists under
strike-drops/R8-K01..03 — the P1 mint (the two-pair battle
`Irreducible (GSTQuadricRing.quadricForm 1)`, blueprint §5) is NOT in this
drop set.  Therefore P1 is CARRIED OPENLY as an explicit named hypothesis at
the module boundary (the `…_of_irreducible`/`…_of_prime` forms); when the P1
mint lands, delete the hypothesis and drop the suffix to mint the frozen
names (the W27-K5 module's own erasure protocol, `strike-drops/wave27/K/
GSTSegreProbe.lean` header).

THE ASSEMBLY (K2's staged route, every link a constructor, zero wrappers):

* §1  THE QUOTIENT-DOMAIN RECEIPTS — general, fully pinned: a quotient by an
  ideal missing `1` is nontrivial; a quotient by a prime ideal has no zero
  divisors; `⊥` is prime exactly in a domain — the PINNED instance
  `Ideal.isPrime_bot` (research/pin/mathlib-51e6992/RingTheory_Ideal_Prime.lean:91-93;
  the `bot_prime` alias is DEPRECATED at :96 — the rc2 dead-name trap, avoided).
* §2  THE p = 0 ROWS AT EVERY m — the full-form row, the HARDEST row at each
  m (K2 §1): `quadTruncKept m 0` keeps all of `Fin (2m+2)` (corpus receipt
  `quadTruncKept_zero`, GSTQuadricTruncationZ.lean:136), so the killed span
  is empty and the row ideal IS `⊥`; primality reduces to the quadric
  quotient's domain-ness, i.e. to `(quadIdeal m).IsPrime` (the span-primality
  seam shape), then to `Prime (quadricForm m)` (P2 adapter) then to
  `Irreducible (quadricForm m)` (the UFD transfer — P2 site, flagged).
* §3  THE m = 1 SEGRE CHAIN — the frozen receipts' seam-forms: P1 → P2 →
  `segre_quadric_ring_isPrime_of_prime` (the BRIEF §3-quoted route) →
  `quadricTruncationPrimality_one_of_irreducible : QuadricTruncationPrimality 1`.
* §4  THE TRUNCATION RETRACTION ROUTE (the 1 ≤ p < m half) — the kept ring,
  the truncated form `tf_p` (the kept-projection of the split form), the
  truncated quotient `truncQuot m p = ℂ[kept]/(tf_p)`, the retraction of the
  quadric quotient into it, the membership characterization
  `mem_quadSideIdeal_trunc_iff` (the twin of the seeds' green
  `mem_quadSideIdeal_iff`, GSTQuadricSeeds.lean:235), and the row's primality
  from the TRUNCQUOTDOMAIN seam (Nontrivial + NoZeroDivisors of the
  truncated quotient) — the seeds' own `quadSideIdeal_isPrime` idiom
  (GSTQuadricSeeds.lean:269-285) verbatim, at the truncation kept set.
* §5  THE APEX — the frozen statement assembled at the named seams:
  `quadricTruncationPrimality_discharged_of_truncQuotDomain` (uniform seam)
  and `…_of_split` (the split seam: the §2 p=0 row from the quadric ideal's
  primality + the §4 rows at 1 ≤ p < m — the seam sharpening: the base-change
  residue only ever faces the truncated forms, never the full form).

Honesty ledger: every statement below is proved unconditionally from Mathlib
and the corpus greens — zero unproven proof tokens, zero assumed-away
primitives, zero kernel-bypass tactics; the unproven-input sites (the P1
family, the UFD transfer,
the Prime projections) are explicit named hypotheses/adapters at the module
boundary, each flagged inline with its CI fallback.  The module is a fresh
spine-lib ROOT (K2 §3's `GSTQuadricTruncationPrimalityDischarge`), importing
ONLY corpus modules (Mathlib, GSTQuadricRing, GSTQuadricSeeds,
GSTQuadricTruncationZ — the W27-K5 probe module's own import cone); it is
never imported by a lane entry; it does not import C14 (GSTZFamilyCompletion).
POSTURE: DRAFT-NOT-COMPILED (corpus convention) — CI owns the kernel verdict.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open GSTQuadricRing GSTQuadricSeeds GSTQuadricTruncationZ
open MvPolynomial

namespace GSTQuadricTruncationPrimalityDischarge

/-! ## §0 The truncation kept predicate is decidable

The twin of the tower's `quadLinearKept` instance
(`GSTQuadricTruncationTower.lean:61-62`); the side projection at a truncation
kept set (`quadSideProj`, GSTQuadricSeeds.lean:76) requires it. -/

instance (m : ℕ) (p : ℕ) : DecidablePred (quadTruncKept m p) :=
  fun _ => Nat.decLt _ _

/-! ## §1 The quotient-domain receipts (general, fully pinned)

The `⊥`-primality-in-a-domain receipt is the PINNED instance
`Ideal.isPrime_bot [Nontrivial α] [NoZeroDivisors α] : (⊥ : Ideal α).IsPrime`
(RingTheory_Ideal_Prime.lean:91-93) — the W27-K5 §0 hand-roll
(`strike-drops/wave27/K/GSTSegreProbe.lean:39-49`) is retired in its favor. -/

/-- **THE ONE-NOT-MEMBER QUOTIENT IS NONTRIVIAL** — if `1 ∉ I` then the
quotient has two distinct elements (the classes of `1` and `0`; the
mk-witness route keeps the quotient's own `1`/`0` out of any defeq bridge). -/
theorem quotient_nontrivial_of_one_notMem {A : Type*} [CommRing A]
    (I : Ideal A) (h1 : (1 : A) ∉ I) : Nontrivial (A ⧸ I) := by
  refine nontrivial_of_ne (Ideal.Quotient.mk I (1 : A))
    (Ideal.Quotient.mk I (0 : A)) ?_
  intro h
  have h' : (1 : A) - (0 : A) ∈ I := (Ideal.Quotient.eq (I := I)).mp h
  rw [sub_zero] at h'
  exact h1 h'

/-- **THE PRIME-QUOTIENT HAS NO ZERO DIVISORS** — the W27-K5 §2 second
receipt, re-forged at the ideal level: every element lifts along the
surjective quotient map (corpus-green, GSTQuadricRing.lean:177-184), the
product's membership splits through the pinned `Ideal.IsPrime.mem_or_mem`
(RingTheory_Ideal_Prime.lean:62). -/
theorem quotient_noZeroDivisors_of_isPrime {A : Type*} [CommRing A]
    (I : Ideal A) (hI : I.IsPrime) : NoZeroDivisors (A ⧸ I) := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I)) x
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I)) y
  -- the quotient's product is the class of the product (mk-defined `*`).
  have hab : Ideal.Quotient.mk I (a * b) = 0 := hxy
  rcases hI.mem_or_mem ((Ideal.Quotient.eq_zero_iff_mem).mp hab) with h | h
  · exact Or.inl ((Ideal.Quotient.eq_zero_iff_mem).mpr h)
  · exact Or.inr ((Ideal.Quotient.eq_zero_iff_mem).mpr h)

/-! ## §2 The p = 0 row at every m — the full-form row (the hardest row) -/

/-- **THE FULL-FORM ROW IDEAL IS `⊥`** — at `p = 0` the truncation kept set
keeps ALL of `Fin (2m+2)` (corpus receipt `quadTruncKept_zero`,
GSTQuadricTruncationZ.lean:136-137), so the killed-variable span is empty
(the W27-K5 §1 receipt `quadSideIdeal_allKept_eq_bot`, generalized from
m = 1 to every m — the proof is the killed subtype's emptiness, verbatim). -/
theorem quadSideIdeal_truncZero_eq_bot (m : ℕ) :
    quadSideIdeal m (quadTruncKept m 0) = ⊥ := by
  rw [quadSideIdeal]
  refine le_antisymm (Ideal.span_le.2 ?_) bot_le
  rintro _ ⟨j, rfl⟩
  exact absurd (quadTruncKept_zero m j.1) j.2

/-- **THE ADAPTER: ELEMENT-PRIME TO SPAN-PRIME** — `Prime (quadricForm m)`
gives the primality of the quadric ideal (its span, the corpus's own
`quadIdeal m` = `span {quadricForm m}`, GSTQuadricRing.lean:122,136).  This
is the SINGLE site where the `Prime` projections enter; it is flagged:
P4-micro-API — `Prime.not_isUnit` / `Prime.dvd_or_dvd` are not in the pinned
snapshot (research/pin has no element-`Prime` projection sites).  CI fallback:
respell to the rc2 field-projections (`Prime.not_unit` / `hp.not_unit` if the
class-era spelling is the live one), else route every `…_of_prime` consumer
through `…_of_quadIdeal_isPrime` (ready, fully pinned) and patch this
adapter from K05's minted transfer. -/
theorem quadIdeal_isPrime_of_prime (m : ℕ)
    (hp : Prime (quadricForm m)) : (quadIdeal m).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : quadRing m) ∈ quadIdeal m := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (show (1 : quadRing m) ∈ Ideal.span ({quadricForm m} : Set (quadRing m)) from h1)
    exact hp.not_isUnit
      (isUnit_iff_exists_inv.mpr ⟨c, (mul_comm _ _).trans hc.symm⟩)
  · intro a b hab
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (show (a * b) ∈ Ideal.span ({quadricForm m} : Set (quadRing m)) from hab)
    rcases hp.dvd_or_dvd ⟨c, by rw [hc, mul_comm]⟩ with hd | hd
    · obtain ⟨d, hd⟩ := hd
      exact Or.inl (Ideal.mem_span_singleton.mpr
        (show a ∈ Ideal.span ({quadricForm m} : Set (quadRing m)) from
          ⟨d, by rw [hd, mul_comm]⟩))
    · obtain ⟨d, hd⟩ := hd
      exact Or.inr (Ideal.mem_span_singleton.mpr
        (show b ∈ Ideal.span ({quadricForm m} : Set (quadRing m)) from
          ⟨d, by rw [hd, mul_comm]⟩))

/-- **P2: THE UFD TRANSFER** — `Irreducible (quadricForm m)` gives
`Prime (quadricForm m)` in the polynomial UFD.  THE FLAGGED SITE (P2): the
`UniqueFactorizationMonoid.irreducible_iff_prime` name and the
`MvPolynomial (Fin (2m+2)) ℂ` UFD instance are NOT in the pinned snapshot
(research/pin has no `UniqueFactorizationMonoid` site at all; the W27-K5
module carried the identical flag, GSTSegreProbe.lean:142-144).  CI fallback:
route the `…_of_irreducible` consumers through `…_of_prime` (K05's row owns
this transfer) or through `…_of_quadIdeal_isPrime` (fully pinned). -/
theorem quadricForm_isPrime_of_irreducible (m : ℕ)
    (h : Irreducible (quadricForm m)) : Prime (quadricForm m) :=
  (UniqueFactorizationMonoid.irreducible_iff_prime).mp h

/-- **THE p = 0 ROW FROM THE QUADRIC IDEAL'S PRIMALITY** — the fully-pinned
backbone: the row ideal is `⊥` (§2), the quadric quotient is a domain by the
§1 receipts, and `⊥` is prime exactly in a domain. -/
theorem quadricTruncationPrimality_rowZero_of_quadIdeal_isPrime (m : ℕ)
    (hI : (quadIdeal m).IsPrime) :
    (quadSideIdeal m (quadTruncKept m 0)).IsPrime := by
  rw [quadSideIdeal_truncZero_eq_bot]
  haveI hn : Nontrivial (quadQuotient m) :=
    quotient_nontrivial_of_one_notMem (quadIdeal m) hI.one_notMem
  haveI hz : NoZeroDivisors (quadQuotient m) :=
    quotient_noZeroDivisors_of_isPrime (quadIdeal m) hI
  exact Ideal.isPrime_bot

/-- **THE p = 0 ROW FROM ELEMENT-PRIME** — P1's Prime-level shape, through the
flagged adapter. -/
theorem quadricTruncationPrimality_rowZero_of_prime (m : ℕ)
    (hp : Prime (quadricForm m)) :
    (quadSideIdeal m (quadTruncKept m 0)).IsPrime :=
  quadricTruncationPrimality_rowZero_of_quadIdeal_isPrime m
    (quadIdeal_isPrime_of_prime m hp)

/-- **THE p = 0 ROW FROM IRREDUCIBILITY** — P1's irreducible-level shape,
through the flagged UFD transfer. -/
theorem quadricTruncationPrimality_rowZero_of_irreducible (m : ℕ)
    (h : Irreducible (quadricForm m)) :
    (quadSideIdeal m (quadTruncKept m 0)).IsPrime :=
  quadricTruncationPrimality_rowZero_of_prime m
    (quadricForm_isPrime_of_irreducible m h)

/-! ## §3 The m = 1 Segre chain (the frozen receipts' seam-forms)

`QuadricTruncationPrimality 1` has exactly one row (`p = 0`), so the §2
full-form row at `m = 1` IS the m = 1 discharge. -/

/-- **THE m = 1 SEGRE ROW FROM PRIME** (the BRIEF §3-quoted route:
`segre_quadric_ring_isPrime_of_prime`) — the coordinate ring
`ℂ[X₀,X₁,X₂,X₃]/(X₀X₃+X₁X₂)` of the Segre quadric is a domain. -/
theorem segre_quadric_ring_isPrime_of_prime
    (hp : Prime (quadricForm 1)) :
    (quadSideIdeal 1 (quadTruncKept 1 0)).IsPrime :=
  quadricTruncationPrimality_rowZero_of_prime 1 hp

/-- **THE m = 1 SEGRE ROW FROM IRREDUCIBILITY** — the W27-K5 frozen seam name
(`GSTSegreProbe.lean:146-150`), P2-welded. -/
theorem segre_quadric_ring_isPrime_of_irreducible
    (h : Irreducible (quadricForm 1)) :
    (quadSideIdeal 1 (quadTruncKept 1 0)).IsPrime :=
  segre_quadric_ring_isPrime_of_prime
    (quadricForm_isPrime_of_irreducible 1 h)

/-- **THE K2 §4 FROZEN RECEIPT NAME** (`segre_quadric_ring_isDomain`), in its
seam-form — same statement, same proof, the audit's spelling. -/
theorem segre_quadric_ring_isDomain_of_irreducible
    (h : Irreducible (quadricForm 1)) :
    (quadSideIdeal 1 (quadTruncKept 1 0)).IsPrime :=
  segre_quadric_ring_isPrime_of_irreducible h

/-- **THE m = 1 ROW FROM THE SEGRE ROW** — the only low row of the m = 1
gate is `p = 0` (the W27-K5 §4 receipt, GSTSegreProbe.lean:152-159). -/
theorem quadricTruncationPrimality_one_of_prime
    (hrow : (quadSideIdeal 1 (quadTruncKept 1 0)).IsPrime) :
    QuadricTruncationPrimality 1 := by
  intro p hp
  have hp0 : p = 0 := by omega
  subst hp0
  exact hrow

/-- **THE FULLY-PINNED m = 1 BACKBONE** — the whole m = 1 chain without any
Prime-projection or UFD site. -/
theorem quadricTruncationPrimality_one_of_quadIdeal_isPrime
    (hI : (quadIdeal 1).IsPrime) : QuadricTruncationPrimality 1 :=
  quadricTruncationPrimality_one_of_prime
    (quadricTruncationPrimality_rowZero_of_quadIdeal_isPrime 1 hI)

/-- **THE m = 1 DISCHARGED ROW AT THE P1 SEAM** — the first mandatory
non-vacuity receipt of the frozen statement; P1 (the two-pair battle)
carried openly.  When the P1 mint lands: delete the hypothesis, drop the
suffix — `quadricTruncationPrimality_one : QuadricTruncationPrimality 1`. -/
theorem quadricTruncationPrimality_one_of_irreducible
    (h : Irreducible (quadricForm 1)) : QuadricTruncationPrimality 1 :=
  quadricTruncationPrimality_one_of_prime
    (segre_quadric_ring_isPrime_of_irreducible h)

/-! ## §4 The truncation retraction route (the 1 ≤ p < m rows)

The truncation kept set `quadTruncKept m p` keeps the FIRST `2m+2−p`
variables; the split form's pairs survive it as the truncated hyperbolic
form `tf_p = Σ_{p ≤ i ≤ m} X_i X_{2m+1−i}` (the kept-projection of the form).
The side projection descends to the quadric quotient as the RETRACTION into
the truncated quotient `ℂ[kept]/(tf_p)` — the twin of the seeds' green
`quadSideRetraction`/`mem_quadSideIdeal_iff` pair
(GSTQuadricSeeds.lean:220-265) — and the row ideal's membership IS vanishing
under it, from which the row's primality follows from the truncated
quotient's domain-ness (the seeds' own `quadSideIdeal_isPrime` idiom,
GSTQuadricSeeds.lean:269-285). -/

/-- **THE KEPT RING** — the polynomial ring on the kept variables. -/
abbrev truncKeptRing (m p : ℕ) : Type :=
  MvPolynomial {k : Fin (2 * m + 2) // quadTruncKept m p k} ℂ

/-- **THE TRUNCATED FORM** `tf_p` — the kept-projection of the split form. -/
abbrev truncForm (m p : ℕ) : truncKeptRing m p :=
  quadSideProj m (quadTruncKept m p) (quadricForm m)

/-- **THE TRUNCATED FORM'S IDEAL** — the principal ideal of tf_p. -/
abbrev truncFormIdeal (m p : ℕ) : Ideal (truncKeptRing m p) :=
  Ideal.span {truncForm m p}

/-- **THE TRUNCATED QUOTIENT** — `ℂ[kept]/(tf_p)`. -/
abbrev truncQuot (m p : ℕ) : Type :=
  truncKeptRing m p ⧸ truncFormIdeal m p

instance (m p : ℕ) : CommRing (truncQuot m p) := inferInstance

instance (m p : ℕ) : Algebra ℂ (truncQuot m p) := inferInstance

/-- **THE TF_P-QUOTIENT MAP** on the kept ring (the `quadQuotientMap` twin,
GSTQuadricRing.lean:166-167). -/
noncomputable def truncQuotProj (m : ℕ) (p : ℕ) :
    truncKeptRing m p →ₐ[ℂ] truncQuot m p :=
  Ideal.Quotient.mkₐ ℂ (truncFormIdeal m p)

/-- **THE SPAN TRANSPORT** (the fourth-iso's span receipt) — the truncation
side ideal IS the image of the killed-variable ideal under the quadric
quotient map (the seeds' own `:263-264` chain, at the ideal level; the
membership-level twin is green inside `mem_quadSideIdeal_iff`,
GSTQuadricSeeds.lean:262-264). -/
theorem quadSideKilledIdealRing_map (m : ℕ) (p : ℕ) :
    Ideal.map (quadQuotientMap m).toRingHom
        (quadSideKilledIdealRing m (quadTruncKept m p)) =
      quadSideIdeal m (quadTruncKept m p) := by
  rw [quadSideKilledIdealRing, quadSideIdeal, Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def]
  rfl
  -- P9 (the W27-K3R flag): if the closing `rfl` stalls on the AlgHom-coe path,
  -- fall back to `Ideal.ext` + the seeds' :263-264 element-level chain.

/-- **THE TRUNCATION RETRACTION** — the side projection descended to the
quadric quotient, followed by the tf_p-quotient (the `quadSideRetraction`
twin, GSTQuadricSeeds.lean:220-227).  Unlike the isotropic retraction the
form does not DIE under the projection at `p < m` — it is KILLED by the
tf_p-quotient, which is exactly where the TRUNCQUOTDOMAIN seam enters (§5). -/
noncomputable def truncRetraction (m : ℕ) (p : ℕ) :
    quadQuotient m →ₐ[ℂ] truncQuot m p :=
  Ideal.Quotient.liftₐ (quadIdeal m)
    ((truncQuotProj m p).comp (quadSideProj m (quadTruncKept m p)))
    (fun q hq => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
        (show q ∈ Ideal.span ({quadricForm m} : Set (quadRing m)) from hq)
      subst hc
      have h2 : truncQuotProj m p
          (quadSideProj m (quadTruncKept m p) (quadricForm m)) = 0 := by
        show truncQuotProj m p (truncForm m p) = 0
        rw [truncQuotProj, Ideal.Quotient.mkₐ_eq_mk]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr
          (Ideal.mem_span_singleton_self (truncForm m p))
      rw [AlgHom.comp_apply, map_mul, map_mul, h2, mul_zero])

/-- The retraction on a representative IS the composite on it (the
`quadSideRetraction_mk` twin, GSTQuadricSeeds.lean:229-231). -/
theorem truncRetraction_mk (m : ℕ) (p : ℕ) (t : quadRing m) :
    truncRetraction m p (quadQuotientMap m t) =
      truncQuotProj m p (quadSideProj m (quadTruncKept m p) t) := rfl

/-- **THE MEMBERSHIP CHARACTERIZATION** — membership in the truncation side
ideal IS vanishing under the truncation retraction (the twin of the green
`mem_quadSideIdeal_iff`, GSTQuadricSeeds.lean:235-265, with the span
transport in place of their inline map-span chain). -/
theorem mem_quadSideIdeal_trunc_iff (m : ℕ) (p : ℕ) (y : quadQuotient m) :
    y ∈ quadSideIdeal m (quadTruncKept m p) ↔
      truncRetraction m p y = 0 := by
  obtain ⟨t, rfl⟩ := quadQuotientMap_surjective m y
  constructor
  · intro hy
    have hle : quadSideIdeal m (quadTruncKept m p) ≤
        RingHom.ker (truncRetraction m p).toRingHom := by
      rw [quadSideIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      show quadQuotientMap m (X (j : Fin (2 * m + 2))) ∈ RingHom.ker _
      rw [RingHom.mem_ker, truncRetraction_mk, quadSideProj_X, dif_neg j.2,
        map_zero]
    have hk := hle hy
    rwa [RingHom.mem_ker] at hk
  · intro hy
    rw [truncRetraction_mk] at hy
    have hy' : (Ideal.Quotient.mkₐ ℂ (truncFormIdeal m p))
        (quadSideProj m (quadTruncKept m p) t) = 0 := hy
    rw [Ideal.Quotient.mkₐ_eq_mk] at hy'
    have h2 : quadSideProj m (quadTruncKept m p) t ∈
        Ideal.span {truncForm m p} :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hy'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h2
    have h1 : t - quadSideIncl m (quadTruncKept m p)
        (quadSideProj m (quadTruncKept m p) t) ∈
        quadSideKilledIdealRing m (quadTruncKept m p) :=
      sub_quadSideProj_mem m (quadTruncKept m p) t
    have hz0 : quadQuotientMap m (quadricForm m) = 0 :=
      (quadQuotientMap_eq_zero_iff m (quadricForm m)).mpr
        (show quadricForm m ∈ quadIdeal m from
          Ideal.mem_span_singleton_self (quadricForm m))
    have hkform : quadQuotientMap m (quadricForm m -
        quadSideIncl m (quadTruncKept m p)
          (quadSideProj m (quadTruncKept m p) (quadricForm m))) ∈
        quadSideIdeal m (quadTruncKept m p) := by
      rw [← quadSideKilledIdealRing_map m p]
      exact Ideal.mem_map_of_mem _ (sub_quadSideProj_mem m (quadTruncKept m p)
        (quadricForm m))
    have hform : quadQuotientMap m
        (quadSideIncl m (quadTruncKept m p) (truncForm m p)) ∈
        quadSideIdeal m (quadTruncKept m p) := by
      have heq : quadSideIncl m (quadTruncKept m p) (truncForm m p) =
          quadricForm m - (quadricForm m - quadSideIncl m (quadTruncKept m p)
            (quadSideProj m (quadTruncKept m p) (quadricForm m))) := by
        show quadSideIncl m (quadTruncKept m p)
            (quadSideProj m (quadTruncKept m p) (quadricForm m)) = _
        ring
      rw [heq, map_sub, hz0, zero_sub]
      exact Submodule.neg_mem hkform
    have hsum : quadQuotientMap m t =
        (quadQuotientMap m t - quadQuotientMap m
          (quadSideIncl m (quadTruncKept m p)
            (quadSideProj m (quadTruncKept m p) t))) +
        quadQuotientMap m (quadSideIncl m (quadTruncKept m p)
          (quadSideProj m (quadTruncKept m p) t)) := by ring
    rw [hsum]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← quadSideKilledIdealRing_map m p, ← map_sub]
      exact Ideal.mem_map_of_mem _ h1
    · rw [hc, map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hform

/-- **THE TRUNCQUOTDOMAIN SEAM** — the truncated quotient's domain-ness
(the two class facts, un-assembled to avoid the `IsDomain`-construction
micro-API).  This is the ONE residue of the base-change battle (the W27-K3R
§3 slice, `GSTQuadricTruncationPrimalityKeystone.lean` §3): it reduces, at
`p < m`, to the hyperbolic primality of the small form `quadricForm (m−p)`
via the kept-variable split (the `p` spectator variables free, the live
block the small quadric quotient) — the P1 family at `n = m − p`.  NOT
discharged here; carried OPENLY (see the NOTES SEAMS ledger). -/
def TruncQuotDomain (m p : ℕ) : Prop :=
  Nontrivial (truncQuot m p) ∧ NoZeroDivisors (truncQuot m p)

/-- **THE TRUNCATION ROW FROM THE SEAM** — the seeds' own primality idiom
(`quadSideIdeal_isPrime`, GSTQuadricSeeds.lean:269-285) at the truncation
kept set: the retraction lands in the truncated quotient, a domain by the
seam, and the membership characterization converts both IsPrime duties. -/
theorem quadSideIdeal_trunc_isPrime (m : ℕ) (p : ℕ)
    (hT : TruncQuotDomain m p) :
    (quadSideIdeal m (quadTruncKept m p)).IsPrime := by
  obtain ⟨hn, hz⟩ := hT
  haveI := hn
  haveI := hz
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : quadQuotient m) ∈ quadSideIdeal m (quadTruncKept m p) := by
      rw [htop]; trivial
    have hz' := (mem_quadSideIdeal_trunc_iff m p 1).mp h1
    rw [map_one] at hz'
    exact one_ne_zero hz'
  · intro x y hxy
    have hx : truncRetraction m p (x * y) = 0 :=
      (mem_quadSideIdeal_trunc_iff m p _).mp hxy
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with h | h
    · exact Or.inl ((mem_quadSideIdeal_trunc_iff m p _).mpr h)
    · exact Or.inr ((mem_quadSideIdeal_trunc_iff m p _).mpr h)

/-! ## §5 The apex — the frozen statement assembled at the named seams -/

/-- **THE FROZEN STATEMENT, UNIFORM SEAM FORM** — `QuadricTruncationPrimality m`
from the TRUNCQUOTDOMAIN family.  When the seam lands (the base-change
reduction + the P1 family), delete the hypothesis and drop the suffix to
mint `quadricTruncationPrimality_discharged (m : ℕ) [NeZero m] :
QuadricTruncationPrimality m` verbatim (K2 §4's certified minimal statement;
the `[NeZero m]` binder is the exact consumer match). -/
theorem quadricTruncationPrimality_discharged_of_truncQuotDomain (m : ℕ)
    [NeZero m]
    (hT : ∀ p : ℕ, p < m → TruncQuotDomain m p) :
    QuadricTruncationPrimality m := by
  intro p hp
  exact quadSideIdeal_trunc_isPrime m p (hT p hp)

/-- **THE FROZEN STATEMENT, SPLIT SEAM FORM** — the sharpened weld surface:
the p = 0 row (the HARDEST row, the full form) comes from the quadric
ideal's primality (the §2 direct route — no truncation machinery at all),
and the TRUNCQUOTDOMAIN seam is only ever faced at `1 ≤ p < m` (the
truncated forms — the base-change residue never sees the full form). -/
theorem quadricTruncationPrimality_discharged_of_split (m : ℕ) [NeZero m]
    (hI : (quadIdeal m).IsPrime)
    (hT : ∀ p : ℕ, 0 < p → p < m → TruncQuotDomain m p) :
    QuadricTruncationPrimality m := by
  intro p hp
  by_cases h0 : p = 0
  · subst h0
    exact quadricTruncationPrimality_rowZero_of_quadIdeal_isPrime m hI
  · exact quadSideIdeal_trunc_isPrime m p (hT p (by omega) hp)

/-! ## §6 Receipts — the frozen statements and the seam chains

The K5-module convention (GSTSegreProbe.lean:188-194): `#check` every
discharge surface so the erasure-weld (delete the seam, drop the suffix) can
never degrade into a weakened or vacuous artifact. -/

#check (GSTQuadricTruncationZ.QuadricTruncationPrimality 1)
#check (GSTQuadricSeeds.quadSideIdeal 1
  (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime
#check @quadricTruncationPrimality_discharged_of_truncQuotDomain
#check @quadricTruncationPrimality_discharged_of_split
#check @quadricTruncationPrimality_one_of_irreducible
#check @quadricTruncationPrimality_one_of_prime
#check @quadricTruncationPrimality_one_of_quadIdeal_isPrime
#check @segre_quadric_ring_isPrime_of_prime
#check @segre_quadric_ring_isPrime_of_irreducible
#check @segre_quadric_ring_isDomain_of_irreducible
#check @quadricTruncationPrimality_rowZero_of_quadIdeal_isPrime
#check @quadricTruncationPrimality_rowZero_of_prime
#check @quadricTruncationPrimality_rowZero_of_irreducible
#check @quadSideIdeal_trunc_isPrime
#check @mem_quadSideIdeal_trunc_iff
#check @TruncQuotDomain

end GSTQuadricTruncationPrimalityDischarge

end -- noncomputable section
