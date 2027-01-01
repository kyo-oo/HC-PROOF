import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricTruncationZ
import GSTQuadricKeptVariable
import GSTG5ComapChain

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R8-K09 — THE LOWER COMAP CHAIN, COMPLETED (the G5 chain war's side-B mirror
# + the middle cell's ruling-lattice assembly)

**Strike K09 of the R8 quadric keystone front (the G5 chain's lower map).**
G5 is the seeds' ruling lattice gate `QuadricRulingLattice m`
(`GSTQuadricSeeds.lean:441-443`):

  Order.coheight (quadricRulingPointA m) = m ∧
    Order.coheight (quadricRulingPointB m) = m

— and THIS IS THE EXACT SHAPE THE MIDDLE CELL CONSUMES: the `2m`-degree
chart's minimal-gate row `quadricMiddleChart_hcCellClosed_minimalGates`
(`GSTQuadricMiddleChartHC.lean:458-472`) takes `G5 : QuadricRulingLattice m`
and reads BOTH conjuncts through the seed cycles
(`quadricRulingSeedA m G5` on `h.1`, `quadricRulingSeedB m G5` on `h.2`,
independence `quadricRulingSeeds_independent m G5`), the ruling seeds the
datum's middle-weight term feeds on.

## THE LANDED STATE (read first, the module's contract with the crest)

* The A-HALF of the lower comap chain LANDED at the Wave-27 crest:
  `GSTG5ComapChain` (R6-C08's drop, registered root) carries the tail-side
  tower `(0) = J₀ ⊊ … ⊊ J_{m-1} ⊊ A` as comaps through the truncations, the
  ruling-A link, and the G5-A lower bound `quadricRulingLatticeA_coheight_ge`
  (`GSTG5ComapChain.lean:740`) with its packaging
  `quadricRulingLatticeA_of_coheight_le` (`:769`) and the ℕ∞ antisymmetry
  helper `quadricScheme_coheight_eq_of_le_of_ge` (`:710`) — CONSUMED here by
  their qualified names (never re-forged, never re-stated).
* The upper transports LANDED (`GSTG5UpperTransport`, R6-C09: the
  `QuadricLinearLatticeUpper` gate, the σ-transport rows), and C11's assembly
  `GSTKeptVariableCorrectedLattice` names the ruling-B coheight `hB` as its
  residual.
* THE SUBSTRATE'S OWN OPEN SEAM — R6-C08's `GSTG5ComapChain.NOTES.md` §7.1,
  the side-B mirror: "the head-side truncation kept sets carry the mirrored
  chain `(0) = J'₀ ⊊ … ⊊ J'_{m-1} ⊊ B` with the witness `X_m` … giving
  `quadricRulingLatticeB_coheight_ge`" — was named openly and NEVER landed.
  THIS MODULE EXECUTES IT.  No corpus module carries any `*B`-mirror row
  (repo-wide grep: `quadTruncKeptB`, `QuadricTruncationPrimalityB`,
  `quadricRulingLatticeB_coheight_ge` — zero hits).

## THE MIRROR (every row a §-transpose of the landed A-chain)

The index reflection `i ↦ 2m+1-i` carries the tail-side truncation kept set
`quadTruncKept m p` (keep the first `2m+2-p` variables) to the HEAD-SIDE
mirror `quadTruncKeptB m p` (keep the last `2m+2-p` variables: `p ≤ i`).
The mirror chain

  (0) = J'₀ ⊊ J'₁ ⊊ … ⊊ J'_{m-1} ⊊ B

— `J'_p = quadSideIdeal m (quadTruncKeptB m p)` the images of the cut HEAD
variables in the quadric quotient, `B = quadricRulingIdealB m` the side-B
ruling ideal — has the SAME length count as the A-chain: `m-1` tower steps
(each `(k+1)`-st cut kills `X_k`, kept at level `k`) plus the ruling step
(the ruling B kills `X_m`, every level `q ≤ m` keeps it — the witness the
substrate named).  EVERY row is a comap through the mirrored truncation (§1):
`J'_p` is the comap of its image through `R → R/J'_q` (`q ≤ p`), the ruling
ideal B is the comap of its image (`q ≤ m+1`), and primality transports both
ways — the mirror of the A-side comap ledger, at the reflected family.

The tower's point side rides the LANDED general-side-family receipts of
`GSTQuadricKeptVariable` (the kept-variable receipt
`quadQuotientMap_X_not_mem_quadSideIdeal_eval` `:217`, the not-irrelevant
receipt `quadSideHomogeneousIdeal_not_irrelevant_le` `:271`, the order bridge
`quadricScheme_le_iff_ideal` `:380`) — the isotropy-free evaluation route that
carried the A-chain, reused VERBATIM at the mirror family (the seeds'
isotropic retraction route is dead at both: the form restricts on the mirror
kept sets exactly as on the tail sets, the surviving pairs
`(i, 2m+1-i)`, `i ∈ [p, m]`).

## THE KILL AND THE ASSEMBLY (the middle cell's exact intake)

`quadricRulingLatticeB_coheight_ge` (§4): under the mirrored hyperbolic
primality keystone `QPB : QuadricTruncationPrimalityB m` (a named gate, the
exact §-transpose of `QuadricTruncationPrimality m`,
`GSTQuadricTruncationZ.lean:195` — the mirror form `tf'_p` is the same
`Σ_{i=p}^{m} X_i X_{2m+1-i}`, `m-p+1 ≥ 2` pairs at `p < m`), the ruling point
B sits below the full mirror tower point chain `rulingB < x'_{m-1} < … < x'₀`,
`m` strict steps upward: `(m : ℕ∞) ≤ coheight rulingB`.  THE LOAD-BEARING
HALF OF G5's SECOND CONJUNCT.

The assemblies (§5) produce the middle cell's exact G5 shape from the two
comap chains:

* `quadricRulingLattice_of_coheight_le` — BOTH conjuncts of
  `QuadricRulingLattice m` from the two lower comap chains (A: the landed
  C08 packaging; B: this module's) plus the two named ruling upper bounds.
* `quadricRulingLattice_of_corrected` — the A-conjunct from the CORRECTED
  LATTICE's own `q = m` anchor `quadricLinearLatticeCorrected_rulingA`
  (`GSTQuadricTruncationZ.lean:312`), the B-conjunct from this module's chain
  plus the B upper bound: the ruling gate fires at the residual set
  `{QH, QPB, hupB}` with NO upper-transport front in the A-path.

Receipt ledger: every statement is proved unconditionally at its stated
gate scope; the mirrored keystone (`QuadricTruncationPrimalityB m`), the
tail keystone (`QuadricTruncationPrimality m`), the corrected gate
(`QuadricLinearLatticeCorrected m`) and the ruling upper bounds enter ONLY
as named hypotheses — verbatim the fronts' own interfaces, never restated as
proved here.  The side-B upper transport (`coheight rulingB ≤ m`) stays a
named seam (C09's σ-transport covers it once the A-side closes; this module
never reads it).  Zero placeholder tokens, zero assumed content, zero
kernel-bridging tactics.  CI-only law: the kernel is the arbiter.
Designated repair points P1-P8 in the footer.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTQuadricTruncationZ GSTQuadricKeptVariable
open MvPolynomial

-- The order on the quadric scheme's points is the SPECIALIZATION order of
-- its Zariski topology (`x ≤ y ↔ x ∈ closure {y}`), provisioned locally —
-- the corpus discipline (`GSTFiniteLinePointAlgebra.lean:802`,
-- `GSTQuadricSeeds.lean:436`, `GSTQuadricKeptVariable.lean:123`): every `≤`
-- and every `Order.coheight` below is stated against this order.
attribute [local instance] specializationOrder

namespace GSTG5ComapChainLower

/-! ## §0 The mirrored kept family (the head-side truncation scaffold) -/

/-- **THE MIRROR KEPT SET** — at weight `p`: the LAST `2m+2-p` variables
(`X_p, …, X_{2m+1}` kept; the head cut `X_0, …, X_{p-1}` killed) — the
index reflection `i ↦ 2m+1-i` of the tail-side family `quadTruncKept m p`
(`GSTQuadricTruncationZ.lean:131`).  At `p < m` the split form restricts on
this set to the SAME truncated hyperbolic form `Σ_{i=p}^{m} X_i X_{2m+1-i}`
(the surviving pairs are the reflection of the A-side's), so the whole
A-chain transposes at it verbatim. -/
def quadTruncKeptB (m p : ℕ) : Fin (2 * m + 2) → Prop :=
  fun i => p ≤ (i : ℕ)

/-- The `p = 0` mirror cut keeps everything (the whole quadric — the
mirror tower's base). -/
theorem quadTruncKeptB_zero (m : ℕ) (i : Fin (2 * m + 2)) : quadTruncKeptB m 0 i :=
  Nat.zero_le _

/-- **THE MIRROR NESTING** — the mirror kept sets nest: the weight-`p` set is
contained in the weight-`q` set whenever `q ≤ p` (a higher weight cuts more
head variables; the transpose of `quadTruncKept_mono`,
`GSTQuadricTruncationZ.lean:143-147`). -/
theorem quadTruncKeptB_mono (m : ℕ) {q p : ℕ} (hqp : q ≤ p) (i : Fin (2 * m + 2))
    (hi : quadTruncKeptB m p i) : quadTruncKeptB m q i := by
  have hi' : p ≤ ((i : Fin (2 * m + 2)) : ℕ) := hi
  show q ≤ ((i : Fin (2 * m + 2)) : ℕ)
  omega

/-- **THE MIRROR KEPT SET AT THE RULING CUT IS SIDE B** — the `(m+1)`-st cut
keeps exactly the tail variables `X_{m+1}, …, X_{2m+1}`: the mirror chain's
top row IS the side-B ruling (the transpose of the A-side
`quadTruncIdeal_rulingA_eq`, `GSTG5ComapChain.lean:469`). -/
theorem quadTruncKeptB_eq_quadSideB (m : ℕ) :
    quadTruncKeptB m (m + 1) = quadSideB m := by
  funext i
  apply propext
  show (m + 1 ≤ (i : ℕ)) ↔ (m < (i : ℕ))
  omega

/-- **THE MIRROR IDEAL CHAIN NESTS** — the mirror truncation ideals nest with
the kept sets (`q ≤ p`: the killed-head-variable spans; the transpose of
`quadTruncIdeal_mono`, `GSTQuadricTruncationZ.lean:168-175`).  The
LOWER-bound scaffold of the mirror chain. -/
theorem quadTruncIdealB_mono (m : ℕ) {q p : ℕ} (hqp : q ≤ p) :
    quadSideIdeal m (quadTruncKeptB m q) ≤ quadSideIdeal m (quadTruncKeptB m p) := by
  rw [quadSideIdeal, quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  refine Ideal.subset_span ⟨⟨j.1, ?_⟩, rfl⟩
  have hj : ¬ (q ≤ ((j.1 : Fin (2 * m + 2)) : ℕ)) := j.2
  show ¬ (p ≤ ((j.1 : Fin (2 * m + 2)) : ℕ))
  omega

/-- **THE MIRROR CHAIN'S BASE IS `(0)`** — the zeroth mirror cut (everything
kept) spans the zero ideal (the landed twin `quadTruncIdeal_zero_eq_bot`,
`GSTQuadricKeptVariable.lean:316-321`, at the mirror family). -/
theorem quadTruncIdealB_zero_eq_bot (m : ℕ) :
    quadSideIdeal m (quadTruncKeptB m 0) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact absurd (quadTruncKeptB_zero m (j : Fin (2 * m + 2))) j.2

/-- The zeroth mirror ideal is below EVERY ideal (the input shape of the
level-0 mirror tower point's maximality, §3). -/
theorem quadTruncIdealB_zero_le (m : ℕ) (J : Ideal (quadQuotient m)) :
    quadSideIdeal m (quadTruncKeptB m 0) ≤ J := by
  rw [quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact absurd (quadTruncKeptB_zero m (j : Fin (2 * m + 2))) j.2

/-- **THE MIRRORED HYPERBOLIC-PRIMALITY KEYSTONE** — the §-transpose of
`QuadricTruncationPrimality m` (`GSTQuadricTruncationZ.lean:195-196`): at
every low weight `p < m` the mirror truncation ideal (the images of the cut
head variables `X_0, …, X_{p-1}`) is prime.  THE ROUTE is the mirror of the
C10 front's own: the quotient by the mirror ideal is the mirror truncated
coordinate ring, on which the restricted form is the SAME
`tf'_p = Σ_{i=p}^{m} X_i X_{2m+1-i}` (`m-p+1 ≥ 2` pairs at `p < m`) — the
two-pair battle (blueprint §5) is family-blind, and the keystone's discharge
(the C10 front's mint) covers both families through the index reflection.
A NAMED GATE here, verbatim the mirror interface; never restated as proved. -/
def QuadricTruncationPrimalityB (m : ℕ) : Prop :=
  ∀ p : ℕ, ∀ (_ : p < m), (quadSideIdeal m (quadTruncKeptB m p)).IsPrime

/-! ## §1 The mirror truncation comap (the hyperbolic lattice through the
head-side truncations) -/

/-- **THE MIRROR TRUNCATED RING** — the `q`-th mirror sub-quadric's
coordinate ring: the quadric quotient by the `q`-th mirror truncation ideal
(`R/J'_q`; the transpose of the A-side `quadTruncRing`,
`GSTG5ComapChain.lean:356`). -/
abbrev quadTruncRingB (m q : ℕ) : Type :=
  quadQuotient m ⧸ quadSideIdeal m (quadTruncKeptB m q)

-- the mirror truncated ring's carrier instance (the landed A-side
-- discipline one family over: the quotient of the corpus-instantiated
-- `quadQuotient m`).  The ℂ-algebra row stays the successor front's
-- extension point (the graded transports) — nothing below consumes it.
instance (m q : ℕ) : CommRing (quadTruncRingB m q) := inferInstance

/-- **THE MIRROR TRUNCATION MAP** — the quotient map of the `q`-th mirror cut
(the comap carrier of the whole §: the hyperbolic lattice's mirror primes
comap through it into the quadric quotient). -/
def quadTruncMapB (m q : ℕ) : quadQuotient m →+* quadTruncRingB m q :=
  Ideal.Quotient.mk (quadSideIdeal m (quadTruncKeptB m q))

/-- The mirror truncation map is surjective (`Ideal.Quotient.mk_surjective`,
corpus-green at `GSTQuadricRing.lean:181`). -/
theorem quadTruncMapB_surjective (m q : ℕ) :
    Function.Surjective (quadTruncMapB m q) :=
  Ideal.Quotient.mk_surjective (I := quadSideIdeal m (quadTruncKeptB m q))

/-- **THE MIRROR KERNEL LAW AS THE COMAP OF ZERO** — the comap of the mirror
truncated ring's zero ideal through the mirror truncation map IS the mirror
truncation ideal `J'_q`: the zeroth row of the mirror hyperbolic lattice,
read as a comap (the transpose of `quadTruncMap_comap_bot`,
`GSTG5ComapChain.lean:386`; membership in the comap of `⊥` is vanishing
(`Submodule.mem_bot`, pinned `RingTheory_Ideal_Lattice.lean:91-92`,
corpus-green at `GSTClassicalHodgeGuardedFrontierConversion.lean:115`), the
quotient zero-membership receipt `Ideal.Quotient.eq_zero_iff_mem`
corpus-green at `GSTQuadricRing.lean:186-189`). -/
theorem quadTruncMapB_comap_bot (m q : ℕ) :
    Ideal.comap (quadTruncMapB m q) ⊥ =
      quadSideIdeal m (quadTruncKeptB m q) := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap] at hx
    have hz : quadTruncMapB m q x = 0 :=
      (Submodule.mem_bot (R := quadTruncRingB m q)).mp hx
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hz
  · intro x hx
    rw [Ideal.mem_comap]
    exact (Submodule.mem_bot (R := quadTruncRingB m q)).mpr
      ((Ideal.Quotient.eq_zero_iff_mem).mpr hx)

/-- **THE COMAP OF A MIRROR HYPERBOLIC PRIME IS PRIME** — the first mirror
comap brick: the preimage of a prime of the mirror truncated ring under the
mirror truncation map is a prime of the quadric quotient (the
ruling-lattice module's own green `quadComap_isPrime` proof shape,
`GSTQuadricRulingLattice.lean:76-100`, mirrored at the mirror truncation
map — the landed A-side twin `quadTruncComap_isPrime`,
`GSTG5ComapChain.lean:408`; the membership route: `Ideal.mem_comap`, pinned
`RingTheory_Ideal_Maps_pin.lean:80`).  The Mathlib-native alternative:
`Ideal.comap_isPrime`, pin `RingTheory_Ideal_Maps_pin.lean:259`. -/
theorem quadTruncComapB_isPrime (m q : ℕ) {K : Ideal (quadTruncRingB m q)}
    (hK : K.IsPrime) : (Ideal.comap (quadTruncMapB m q) K).IsPrime := by
  constructor
  · intro htop
    have hone' : (1 : quadQuotient m) ∈ Ideal.comap (quadTruncMapB m q) K := by
      rw [htop]
      simp
    rw [Ideal.mem_comap, map_one] at hone'
    have hKtop : K = ⊤ := by
      refine le_antisymm le_top (fun y _ => ?_)
      have hy : y * (1 : quadTruncRingB m q) ∈ K :=
        Ideal.mul_mem_left K y hone'
      rwa [mul_one] at hy
    exact hK.1 hKtop
  · intro x y hxy
    rw [Ideal.mem_comap, map_mul] at hxy
    rcases hK.2 hxy with h | h
    · exact Or.inl (by rw [Ideal.mem_comap]; exact h)
    · exact Or.inr (by rw [Ideal.mem_comap]; exact h)

/-- **THE MIRROR TOWER PRIME IS THE COMAP OF ITS HYPERBOLIC IMAGE** — for
`q ≤ p`, the `p`-th mirror truncation ideal is the comap of its image (a row
of the mirror hyperbolic lattice of the `q`-th mirror truncated ring) through
the mirror truncation map: `Ideal.comap_map_of_surjective`
(`research/pin/mathlib-51e6992/RingTheory_Ideal_Maps_pin.lean:587`,
consumed at the pin's own Krull file `:90`/`:129` at the quotient map — the
exact same application shape) gives `comap (map J'_p) = J'_p ⊔ comap ⊥`, the
mirror kernel receipt reads `comap ⊥ = J'_q`, and the mirror nesting law
closes the join at `J'_p` (`sup_eq_left`, the pin's Krull file `:129` shape).
THE MIRROR COMAP CHAIN'S TOWER ROWS. -/
theorem quadTruncIdealB_eq_comap_map (m : ℕ) {q p : ℕ} (hqp : q ≤ p) :
    Ideal.comap (quadTruncMapB m q)
      (Ideal.map (quadTruncMapB m q) (quadSideIdeal m (quadTruncKeptB m p))) =
      quadSideIdeal m (quadTruncKeptB m p) := by
  rw [Ideal.comap_map_of_surjective (quadTruncMapB m q) (quadTruncMapB_surjective m q),
    quadTruncMapB_comap_bot m q]
  exact sup_eq_left.mpr (quadTruncIdealB_mono m hqp)

/-- **THE MIRROR HYPERBOLIC IMAGE OF A TOWER PRIME IS PRIME** — the
primality transport up the mirror truncation (`Ideal.map_isPrime_of_surjective`,
pin `RingTheory_Ideal_Maps_pin.lean:1102-1104`, consumed at the pin's Krull
file `:124`; the kernel bound is the mirror kernel receipt + the nesting
law).  The mirror hyperbolic lattice of the `q`-th truncated ring is the
image of the tower above it. -/
theorem quadTruncMapB_isPrime_image (m : ℕ) {q p : ℕ} (hqp : q ≤ p)
    (hp : (quadSideIdeal m (quadTruncKeptB m p)).IsPrime) :
    (Ideal.map (quadTruncMapB m q) (quadSideIdeal m (quadTruncKeptB m p))).IsPrime := by
  haveI := hp
  exact Ideal.map_isPrime_of_surjective (quadTruncMapB_surjective m q)
    (by rw [RingHom.ker_eq_comap_bot, quadTruncMapB_comap_bot m q]
        exact quadTruncIdealB_mono m hqp)

/-- **THE MIRROR TOWER IS THE SIDE-B RULING AT ITS LIMIT** — the `(m+1)`-st
mirror truncation ideal IS the side-B ruling ideal (the mirror kept set at
`m+1` is `quadSideB`): the mirror chain's top row is the ruling B, and the
gate's scope `p < m` stops exactly below it — the middle weight `p = m` is
the reducible two-rulings row (`tf_m = X_m X_{m+1}`, the `hZne` exclusion's
geometric shadow, `GSTQuadricTruncationZ.lean:43-45`), so the PRIME mirror
chain ends at `J'_{m-1} ⊊ B` (§2), its `m` strict steps the G5-B lower
bound's length. -/
theorem quadTruncIdealB_rulingB_eq (m : ℕ) :
    quadSideIdeal m (quadTruncKeptB m (m + 1)) = quadricRulingIdealB m := by
  have hke : quadTruncKeptB m (m + 1) = quadSideB m := quadTruncKeptB_eq_quadSideB m
  rw [hke]

/-- **THE SIDE-B RULING IS BELOW EVERY MIRROR TRUNCATION IDEAL** — the
mirror kill-set `{X_0, …, X_{q-1}}` sits inside the ruling-B kill-set
`{X_0, …, X_m}` for `q ≤ m+1` (the span argument of the landed A-side twin
`quadTruncIdeal_le_rulingA`, `GSTG5ComapChain.lean:484-492`, at the mirror
side; the generators' membership is the green `mem_quadSideIdeal` route,
`GSTQuadricSeeds.lean:112`). -/
theorem quadTruncIdealB_le_rulingB (m : ℕ) {q : ℕ} (hq : q ≤ m + 1) :
    quadSideIdeal m (quadTruncKeptB m q) ≤ quadricRulingIdealB m := by
  show quadSideIdeal m (quadTruncKeptB m q) ≤ quadSideIdeal m (quadSideB m)
  rw [quadSideIdeal, quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  refine Ideal.subset_span ⟨⟨j.1, ?_⟩, rfl⟩
  have hj : ¬ (q ≤ ((j.1 : Fin (2 * m + 2)) : ℕ)) := j.2
  show ¬ (m < ((j.1 : Fin (2 * m + 2)) : ℕ))
  omega

/-- **THE SIDE-B RULING IS THE COMAP OF ITS HYPERBOLIC IMAGE** — the mirror
chain's TOP row as a comap: for `q ≤ m+1` the ruling-B ideal is the comap of
its image in the `q`-th mirror truncated ring (the same round trip — the
`q`-level mirror ideal sits below the ruling by §1's receipt). -/
theorem quadricRulingIdealB_eq_comap_map (m : ℕ) {q : ℕ} (hq : q ≤ m + 1) :
    Ideal.comap (quadTruncMapB m q)
      (Ideal.map (quadTruncMapB m q) (quadricRulingIdealB m)) =
      quadricRulingIdealB m := by
  rw [Ideal.comap_map_of_surjective (quadTruncMapB m q) (quadTruncMapB_surjective m q),
    quadTruncMapB_comap_bot m q]
  exact sup_eq_left.mpr (quadTruncIdealB_le_rulingB m hq)

/-- **THE SIDE-B RULING'S HYPERBOLIC IMAGE IS PRIME** — the image of the
ruling-B ideal in the mirror truncated ring is prime there (the green
ruling-B primality `quadricRulingIdealB_isPrime`, `GSTQuadricSeeds.lean:392`,
transported up the mirror truncation by the same
`Ideal.map_isPrime_of_surjective` route).  The ruling B IS a row of the
mirror hyperbolic lattice of every truncated ring below it. -/
theorem quadTruncMapB_isPrime_rulingB_image (m : ℕ) {q : ℕ} (hq : q ≤ m + 1) :
    (Ideal.map (quadTruncMapB m q) (quadricRulingIdealB m)).IsPrime := by
  haveI := quadricRulingIdealB_isPrime m
  exact Ideal.map_isPrime_of_surjective (quadTruncMapB_surjective m q)
    (by rw [RingHom.ker_eq_comap_bot, quadTruncMapB_comap_bot m q]
        exact quadTruncIdealB_le_rulingB m hq)

/-! ## §2 The mirror ruling step (the `⊊` of the chain's top) -/

/-- **THE SIDE-B RULING STEP IS STRICT** — the mirror chain's TOP step: the
ruling B kills `X_m`, which every mirror level `q ≤ m` keeps (kept at level
`q` iff `q ≤ m`), so `X_m` lies in the ruling-B ideal and outside `J'_q`
(the kept-variable receipt at the mirror family — the LANDed general
side-family receipt `quadQuotientMap_X_not_mem_quadSideIdeal_eval`,
`GSTQuadricKeptVariable.lean:217`; the substrate's named witness `X_m`, the
reflection of the A-side's `X_{m+1}`).  THE `m`-STEP MIRROR CHAIN BELOW THE
RULING:

  (0) = J'₀ ⊊ J'₁ ⊊ … ⊊ J'_{m-1} ⊊ B

— `m` strict steps (`m-1` tower steps (§3) + this one), the G5-B lower
bound's length. -/
theorem quadTruncIdealB_lt_rulingB (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    quadSideIdeal m (quadTruncKeptB m q) < quadricRulingIdealB m := by
  have hkept : quadTruncKeptB m q ⟨m, by omega⟩ :=
    by show q ≤ m; omega
  have hmem : quadQuotientMap m (X ⟨m, by omega⟩ : quadRing m) ∈
      quadricRulingIdealB m :=
    mem_quadricRulingIdealB m (Nat.le_refl m)
  have hnotmem : quadQuotientMap m (X ⟨m, by omega⟩ : quadRing m) ∉
      quadSideIdeal m (quadTruncKeptB m q) :=
    quadQuotientMap_X_not_mem_quadSideIdeal_eval m (quadTruncKeptB m q) hkept
  exact ⟨quadTruncIdealB_le_rulingB m (by omega), fun hge => hnotmem (hge hmem)⟩

/-! ## §3 The mirror point side (the tower points, the ruling link) -/

/-- **THE MIRROR TRUNCATION POINT** — the `Proj`-point of the mirror
truncation ideal: the mirrored keystone's primality (a named hypothesis)
plus the LANDED general not-irrelevant receipt at the mirror family (the
landed twin `quadTruncPoint`, `GSTQuadricKeptVariable.lean:295-302`, at the
reflected kept set). -/
noncomputable def quadTruncPointB (m : ℕ) (p : ℕ)
    (hprime : (quadSideIdeal m (quadTruncKeptB m p)).IsPrime)
    (a : Fin (2 * m + 2)) (ha : quadTruncKeptB m p a) :
    quadricScheme m where
  asHomogeneousIdeal := quadSideHomogeneousIdeal m (quadTruncKeptB m p)
  isPrime := hprime
  not_irrelevant_le :=
    quadSideHomogeneousIdeal_not_irrelevant_le m (quadTruncKeptB m p) ha

/-- The mirror truncation point's homogeneous ideal IS the mirror truncation
ideal (the seeds' `quadSidePoint_asIdeal` `rfl` twin,
`GSTQuadricSeeds.lean:346-348`). -/
theorem quadTruncPointB_asIdeal (m : ℕ) (p : ℕ)
    (hprime : (quadSideIdeal m (quadTruncKeptB m p)).IsPrime)
    (a : Fin (2 * m + 2)) (ha : quadTruncKeptB m p a) :
    (quadTruncPointB m p hprime a ha).asHomogeneousIdeal.toIdeal =
      quadSideIdeal m (quadTruncKeptB m p) :=
  rfl

/-- **THE MIRROR TOWER POINT** — the level-`p` mirror truncation point at
the canonical mirror kept witness `X_{2m+1}` (the reflection of the A-side's
`X₀`; kept at every level `p ≤ 2m+1`), under the mirrored keystone. -/
noncomputable def quadTruncTowerPointB (m : ℕ) (QPB : QuadricTruncationPrimalityB m)
    (p : ℕ) (hp : p < m) : quadricScheme m :=
  quadTruncPointB m p (QPB p hp) ⟨2 * m + 1, by omega⟩
    (by show p ≤ 2 * m + 1; omega)

/-- The mirror tower point's homogeneous ideal IS the mirror truncation
ideal. -/
theorem quadTruncTowerPointB_asIdeal (m : ℕ) (QPB : QuadricTruncationPrimalityB m)
    (p : ℕ) (hp : p < m) :
    (quadTruncTowerPointB m QPB p hp).asHomogeneousIdeal.toIdeal =
      quadSideIdeal m (quadTruncKeptB m p) :=
  rfl

/-- **THE MIRROR TOWER CHAIN IS STRICT AT THE POINTS** — the level-`(k+1)`
mirror point is strictly below the level-`k` one in the specialization
order: the `(k+1)`-st mirror cut kills `X_k` (kept at level `k`), the
strictness bridged through the LANDED order bridge (the landed twin
`quadTruncTowerPoint_lt`, `GSTQuadricKeptVariable.lean:417-438`, at the
mirror family). -/
theorem quadTruncTowerPointB_lt (m : ℕ) (QPB : QuadricTruncationPrimalityB m)
    {k : ℕ} (hk : k + 1 < m) :
    quadTruncTowerPointB m QPB (k + 1) hk <
      quadTruncTowerPointB m QPB k (Nat.lt_of_succ_lt hk) := by
  have hd : quadTruncKeptB m k ⟨k, by omega⟩ :=
    by show k ≤ k; omega
  have hmem : quadQuotientMap m (X ⟨k, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadTruncKeptB m (k + 1)) := by
    refine mem_quadSideIdeal m (quadTruncKeptB m (k + 1)) ?_
    show ¬ ((k + 1) ≤ k)
    omega
  have hnotmem := quadQuotientMap_X_not_mem_quadSideIdeal_eval m (quadTruncKeptB m k) hd
  have hne : ¬ (quadTruncTowerPointB m QPB k (Nat.lt_of_succ_lt hk) ≤
      quadTruncTowerPointB m QPB (k + 1) hk) := by
    intro hbad
    have hge : quadSideIdeal m (quadTruncKeptB m (k + 1)) ≤
        quadSideIdeal m (quadTruncKeptB m k) :=
      (quadricScheme_le_iff_ideal m _ _).mp hbad
    exact hnotmem (hge hmem)
  refine lt_of_le_not_ge ?_ hne
  exact (quadricScheme_le_iff_ideal m _ _).mpr
    (quadTruncIdealB_mono m (Nat.le_succ k))

/-- **THE LEVEL-ZERO MIRROR POINT IS THE TOP** — its ideal is `(0)` (§0), so
every point of the quadric scheme is below it: the whole quadric's generic
point, `coheight = 0` (the landed twin `quadTruncTowerPoint_isMax`,
`GSTQuadricKeptVariable.lean:444-449`). -/
theorem quadTruncTowerPointB_isMax (m : ℕ) (QPB : QuadricTruncationPrimalityB m)
    (hm : 0 < m) :
    IsMax (quadTruncTowerPointB m QPB 0 hm) := by
  intro y _
  exact (quadricScheme_le_iff_ideal m y (quadTruncTowerPointB m QPB 0 hm)).mpr
    (quadTruncIdealB_zero_le m y.asHomogeneousIdeal.toIdeal)

/-- **THE MIRROR TOWER COHEIGHT LOWER BOUND** — the strict mirror point chain
`x'_p < x'_{p-1} < … < x'₀` (each step §3-strict) with the level-0 point the
top (`coheight = 0`) gives `(p : ℕ∞) ≤ coheight x'_p`, by induction on the
strict chain: the corpus's own `lineClosedPointAt_coheight` route
(`Order.coheight_add_one_le`, pinned
`research/pin/mathlib-51e6992/Order_KrullDimension.lean:306`, consumed at
`GSTFiniteLinePointAlgebra.lean:1211-1214`), iterated `p` times — the
LANDED twin's exact induction shape
(`GSTQuadricKeptVariable.lean:459-483`).  THE LOWER-BOUND HALF OF THE MIRROR
TRUNCATION LATTICE, delivered. -/
theorem quadTruncTowerPointB_coheight_ge (m : ℕ)
    (QPB : QuadricTruncationPrimalityB m) {p : ℕ} (hp : p < m) :
    (p : ℕ∞) ≤ Order.coheight (quadTruncTowerPointB m QPB p hp) := by
  have key : ∀ k : ℕ, ∀ (hk : k ≤ p), (k : ℕ∞) ≤
      Order.coheight (quadTruncTowerPointB m QPB k (by omega)) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hmax : IsMax (quadTruncTowerPointB m QPB 0 (by omega)) :=
          quadTruncTowerPointB_isMax m QPB (by omega)
        have h0 : Order.coheight (quadTruncTowerPointB m QPB 0 (by omega)) = 0 :=
          Order.coheight_eq_zero.mpr hmax
        rw [h0]
        exact le_rfl
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hlt : quadTruncTowerPointB m QPB (k + 1) (by omega) <
            quadTruncTowerPointB m QPB k (by omega) :=
          quadTruncTowerPointB_lt m QPB (by omega)
        have hone := Order.coheight_add_one_le hlt
        rw [Nat.cast_succ]
        exact (add_le_add_left hprev 1).trans hone
  exact key p (Nat.le_refl p)

/-- **THE SIDE-B RULING POINT SITS STRICTLY BELOW EVERY MIRROR TOWER POINT**
— the mirror chain's top link in the specialization order: the ruling-B
ideal strictly contains `J'_q` (§2), so the ruling-B point is strictly below
`x'_q` — the side-B ruling is the first step under the whole mirror tower
chain (the landed A-side twin `quadricRulingPoint_lt_truncTowerPoint`,
`GSTG5ComapChain.lean:633-648`, at the mirror family and the named witness
`X_m`). -/
theorem quadricRulingPointB_lt_truncTowerPointB (m : ℕ)
    (QPB : QuadricTruncationPrimalityB m) {q : ℕ} (hq : q < m) :
    quadricRulingPointB m < quadTruncTowerPointB m QPB q hq := by
  have hkept : quadTruncKeptB m q ⟨m, by omega⟩ :=
    by show q ≤ m; omega
  have hmem : quadQuotientMap m (X ⟨m, by omega⟩ : quadRing m) ∈
      quadricRulingIdealB m :=
    mem_quadricRulingIdealB m (Nat.le_refl m)
  have hnotmem : quadQuotientMap m (X ⟨m, by omega⟩ : quadRing m) ∉
      quadSideIdeal m (quadTruncKeptB m q) :=
    quadQuotientMap_X_not_mem_quadSideIdeal_eval m (quadTruncKeptB m q) hkept
  have hne : ¬ (quadTruncTowerPointB m QPB q hq ≤ quadricRulingPointB m) := by
    intro hbad
    have hge : quadricRulingIdealB m ≤ quadSideIdeal m (quadTruncKeptB m q) :=
      (quadricScheme_le_iff_ideal m _ _).mp hbad
    exact hnotmem (hge hmem)
  refine lt_of_le_not_ge ?_ hne
  exact (quadricScheme_le_iff_ideal m _ _).mpr
    (quadTruncIdealB_le_rulingB m (by omega))

/-! ## §4 THE KILL — the G5-B lower bound and its packaging -/

/-- **THE G5-B LOWER BOUND — THE MIRROR COMAP CHAIN'S KILL.**  Given the
mirrored hyperbolic-primality keystone (`QuadricTruncationPrimalityB m`, a
named gate — the mirror of the C10 front's), the mirror comap chain
delivers the side-B ruling point's coheight lower bound:

  (m : ℕ∞) ≤ Order.coheight (quadricRulingPointB m).

THE ROUTE: the mirror tower chain's bound at level `m-1`
(`(m-1) ≤ coheight x'_{m-1}`, §3's induction over the mirror tower steps)
joined to the side-B ruling link (§3: `rulingB < x'_{m-1}`, the top step's
kept-variable receipt `X_m`), read through `Order.coheight_add_one_le` —
the chain `rulingB < x'_{m-1} < … < x'₀` has `m` strict steps upward, and
the coheight counts them.  THIS IS THE LOAD-BEARING HALF OF G5's SECOND
CONJUNCT (`GSTQuadricSeeds.lean:441-443`) — the substrate's named open seam
(R6-C08's `GSTG5ComapChain.NOTES.md` §7.1), executed.  The upper transport
(C09's σ-route or the B-side upper bound front) closes the conjunct through
the packaging below. -/
theorem quadricRulingLatticeB_coheight_ge (m : ℕ) [NeZero m]
    (QPB : QuadricTruncationPrimalityB m) :
    ((m : ℕ) : ℕ∞) ≤ Order.coheight (quadricRulingPointB m) := by
  have hm : 0 < m := Nat.pos_of_neZero m
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  subst hk
  have hrult : quadricRulingPointB (k + 1) <
      quadTruncTowerPointB (k + 1) QPB k (by omega) :=
    quadricRulingPointB_lt_truncTowerPointB (k + 1) QPB (by omega)
  have hone := Order.coheight_add_one_le hrult
  have htower := quadTruncTowerPointB_coheight_ge (k + 1) QPB (p := k) (by omega)
  rw [Nat.cast_succ]
  exact (add_le_add_left htower 1).trans hone

/-- **G5-B's CONJUNCT FIRES FROM THE UPPER BOUND ALONE** — the packaging
receipt for the chain war's B-side successor: with this module's mirror
comap chain (the lower bound above), the SECOND CONJUNCT of
`QuadricRulingLattice m` (`GSTQuadricSeeds.lean:441-443`)

  Order.coheight (quadricRulingPointB m) = m

discharges from the upper transport `coheight rulingB ≤ m` alone (C09's
σ-transport carries it from the closed A-row; the direct B-side upper bound
front is the mirror of the A-side chain war).  The keystone enters as the
named hypothesis; the mirror comap chain is the load-bearing half; the
ℕ∞ antisymmetry is the LANDED descend-to-ℕ helper
(`GSTG5ComapChain.quadricScheme_coheight_eq_of_le_of_ge`,
`GSTG5ComapChain.lean:710-722` — `ENat.ne_top_iff_exists` +
`ENat.natCast_le_natCast` + `congrArg`, consumed by its qualified name). -/
theorem quadricRulingLatticeB_of_coheight_le (m : ℕ) [NeZero m]
    (QPB : QuadricTruncationPrimalityB m)
    (hup : Order.coheight (quadricRulingPointB m) ≤ ((m : ℕ) : ℕ∞)) :
    Order.coheight (quadricRulingPointB m) = ((m : ℕ) : ℕ∞) :=
  GSTG5ComapChain.quadricScheme_coheight_eq_of_le_of_ge m hup
    (quadricRulingLatticeB_coheight_ge m QPB)

/-! ## §5 The assemblies (the middle cell's exact G5 intake) -/

/-- **THE FULL RULING LATTICE FROM THE TWO LOWER COMAP CHAINS** — the seeds'
gate `QuadricRulingLattice m` (`GSTQuadricSeeds.lean:441-443`, the EXACT
statement shape the middle cell consumes at
`GSTQuadricMiddleChartHC.lean:458-472` through the seed cycles
`quadricRulingSeedA/_B` and `quadricRulingSeeds_independent`) assembles from
BOTH lower comap chains — the A-conjunct through the LANDED A-packaging
(`GSTG5ComapChain.quadricRulingLatticeA_of_coheight_le`, `:769-774`), the
B-conjunct through this module's mirror packaging — plus the two named
ruling upper bounds.  With the two upper transports landed, this row hands
the middle cell its `G5` term whole. -/
theorem quadricRulingLattice_of_coheight_le (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QPB : QuadricTruncationPrimalityB m)
    (hupA : Order.coheight (quadricRulingPointA m) ≤ ((m : ℕ) : ℕ∞))
    (hupB : Order.coheight (quadricRulingPointB m) ≤ ((m : ℕ) : ℕ∞)) :
    GSTQuadricSeeds.QuadricRulingLattice m :=
  ⟨GSTG5ComapChain.quadricRulingLatticeA_of_coheight_le m QP hupA,
    quadricRulingLatticeB_of_coheight_le m QPB hupB⟩

/-- **THE FULL RULING LATTICE, CORRECTED-GATE FACE** — the same middle-cell
intake through the CORRECTED LATTICE (`QuadricLinearLatticeCorrected m`,
`GSTQuadricTruncationZ.lean:266`): the A-conjunct is the corrected gate's
own `q = m` anchor (`quadricLinearLatticeCorrected_rulingA`,
`GSTQuadricTruncationZ.lean:312-317` — the linear top IS the ruling-A
point by W6-H's `rfl` receipt), the B-conjunct is this module's mirror
chain plus the B upper bound.  THE RESIDUAL SET `{QH, QPB, hupB}`: the
A-path runs through the corrected lattice with NO upper-transport front —
the second independent landing of the ruling gate's A-face (C09's
σ-transport route and this row cover each other). -/
theorem quadricRulingLattice_of_corrected (m : ℕ) [NeZero m]
    (QPB : QuadricTruncationPrimalityB m)
    (QH : GSTQuadricTruncationZ.QuadricLinearLatticeCorrected m)
    (hupB : Order.coheight (quadricRulingPointB m) ≤ ((m : ℕ) : ℕ∞)) :
    GSTQuadricSeeds.QuadricRulingLattice m :=
  ⟨GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA m QH,
    quadricRulingLatticeB_of_coheight_le m QPB hupB⟩

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) the `show`-bridges at the mirror family's `Fin` coercions (§2's
  `hkept` `show q ≤ m`, §3's `hd` `show k ≤ k` and the tower point's
  `show p ≤ 2 * m + 1`): the corpus's own Fin-coercion idiom
  (`GSTQuadricSeeds.lean:351-359`, the landed A-side twins'
  `show m + 1 < 2 * m + 2 - q` shape, `GSTG5ComapChain.lean:550-551`); the
  `Fin.val`-of-anonymous-constructor iota-reduction carries them at default
  transparency.  Fallback `change … at …`, or the full-spelling
  `show q ≤ ((⟨m, by omega⟩ : Fin (2 * m + 2)) : ℕ)`.
* (P2) `quadTruncIdealB_le_rulingB`'s generator block (§1): the exact
  transpose of the landed `quadTruncIdeal_le_rulingA`
  (`GSTG5ComapChain.lean:484-492`); if the subtype coercion fights the
  `have hj` restatement, close with `have hj : ¬ (q ≤ (j.1 : ℕ)) := j.2`
  and `omega` (the arithmetic is `j.1 < q ≤ m+1 ⟹ j.1 ≤ m`).
* (P3) the `rfl` asIdeal receipts (§3, the two-delta through
  `quadTruncTowerPointB`/`quadTruncPointB`): the seeds' `rfl` precedent
  (`GSTQuadricSeeds.lean:345-348`) and the landed twins (`rfl` at
  `GSTQuadricKeptVariable.lean:306-311`/`:406-410`); fallback the explicit
  `exact quadTruncPointB_asIdeal m p _ _ _`.
* (P4) the defeq-ascriptions of §3 (the bridge's `.mp`/`.mpr` read at the
  mirror-ideal and ruling-ideal spellings): the points' asIdeal receipts
  are `rfl`, so `exact` closes at default transparency; fallback: rewrite
  the goal with the asIdeal receipts first.
* (P5) the strictness constructors (§2's `⟨_, _⟩` pair — the landed C08
  shape `GSTG5ComapChain.lean:548-558`; §3's `lt_of_le_not_ge` — the landed
  KeptVariable shape `:347`/`:364`/`:436`): both idioms are kernel-green in
  the landed twins; fallback each for the other.
* (P6) the additive lift of the two inductions' successor steps (§3-§4):
  `(add_le_add_left hprev 1).trans hone` — the LANDED KeptVariable idiom
  (`GSTQuadricKeptVariable.lean:482`); fallback `gcongr` (the corpus's
  additive-lift law, `GSTAmbientSubspaceSource.lean:615`) or the
  `exact_mod_cast` route (`GSTQuadricCarrierGrowth.lean:373-378`).
* (P7) `quadTruncRingB`'s `inferInstance` row (§1): the quotient of the
  corpus-instantiated `quadQuotient m` (the landed A-side discipline
  `GSTG5ComapChain.lean:364`); fallback the explicit `Ideal.Quotient`
  constructors.  The ℂ-algebra row is DELIBERATELY ABSENT — nothing below
  consumes it; the successor that needs it adds the same one-line
  `inferInstance`.
* (P8) THE SEQUENCING + RESOLUTION LAWS: imports ONLY registered roots
  (`GSTQuadricTruncationZ`, `GSTQuadricKeptVariable`, `GSTG5ComapChain` —
  all in the lakefile roots lists at the crest); the C08 names are
  consumed QUALIFIED (`GSTG5ComapChain.quadricScheme_coheight_eq_of_le_of_ge`,
  `GSTG5ComapChain.quadricRulingLatticeA_of_coheight_le`) and its namespace
  is NEVER opened — the `GSTQuadricMiddleChartHC` resolution-repair
  precedent (WAVE26-D06): the twin names
  `quadTruncTowerPoint`/`quadricScheme_le_iff_ideal`/`quadTruncIdeal_zero_*`
  live in BOTH `GSTG5ComapChain` and `GSTQuadricKeptVariable`; a double
  open is a two-candidate AMBIGUOUS resolution (the f10a30f kill class).
  Lands as a spine-lib ROOT, never in an ACTIVE/DIAGNOSTICS lane entry. -/

#check quadTruncKeptB
#check quadTruncKeptB_zero
#check quadTruncKeptB_mono
#check quadTruncKeptB_eq_quadSideB
#check quadTruncIdealB_mono
#check quadTruncIdealB_zero_eq_bot
#check quadTruncIdealB_zero_le
#check QuadricTruncationPrimalityB
#check quadTruncRingB
#check quadTruncMapB
#check quadTruncMapB_surjective
#check quadTruncMapB_comap_bot
#check quadTruncComapB_isPrime
#check quadTruncIdealB_eq_comap_map
#check quadTruncMapB_isPrime_image
#check quadTruncIdealB_rulingB_eq
#check quadTruncIdealB_le_rulingB
#check quadricRulingIdealB_eq_comap_map
#check quadTruncMapB_isPrime_rulingB_image
#check quadTruncIdealB_lt_rulingB
#check quadTruncPointB
#check quadTruncPointB_asIdeal
#check quadTruncTowerPointB
#check quadTruncTowerPointB_asIdeal
#check quadTruncTowerPointB_lt
#check quadTruncTowerPointB_isMax
#check quadTruncTowerPointB_coheight_ge
#check quadricRulingPointB_lt_truncTowerPointB
#check quadricRulingLatticeB_coheight_ge
#check quadricRulingLatticeB_of_coheight_le
#check quadricRulingLattice_of_coheight_le
#check quadricRulingLattice_of_corrected

-- the consumed landed anchors (each pin-verified in the header/NOTES)
#check @GSTQuadricSeeds.QuadricRulingLattice
#check @GSTQuadricSeeds.quadricRulingPointA
#check @GSTQuadricSeeds.quadricRulingPointB
#check @GSTQuadricSeeds.quadricRulingIdealB
#check @GSTQuadricSeeds.mem_quadricRulingIdealB
#check @GSTQuadricSeeds.quadricRulingIdealB_isPrime
#check @GSTQuadricTruncationZ.QuadricTruncationPrimality
#check @GSTQuadricTruncationZ.QuadricLinearLatticeCorrected
#check @GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA
#check @GSTQuadricKeptVariable.quadQuotientMap_X_not_mem_quadSideIdeal_eval
#check @GSTQuadricKeptVariable.quadSideHomogeneousIdeal_not_irrelevant_le
#check @GSTQuadricKeptVariable.quadricScheme_le_iff_ideal
#check @GSTG5ComapChain.quadricScheme_coheight_eq_of_le_of_ge
#check @GSTG5ComapChain.quadricRulingLatticeA_of_coheight_le

#print axioms quadTruncIdealB_mono
#print axioms quadTruncIdealB_zero_eq_bot
#print axioms quadTruncIdealB_zero_le
#print axioms quadTruncMapB_comap_bot
#print axioms quadTruncComapB_isPrime
#print axioms quadTruncIdealB_eq_comap_map
#print axioms quadTruncMapB_isPrime_image
#print axioms quadTruncIdealB_rulingB_eq
#print axioms quadTruncIdealB_le_rulingB
#print axioms quadricRulingIdealB_eq_comap_map
#print axioms quadTruncMapB_isPrime_rulingB_image
#print axioms quadTruncIdealB_lt_rulingB
#print axioms quadTruncTowerPointB_lt
#print axioms quadTruncTowerPointB_isMax
#print axioms quadTruncTowerPointB_coheight_ge
#print axioms quadricRulingPointB_lt_truncTowerPointB
#print axioms quadricRulingLatticeB_coheight_ge
#print axioms quadricRulingLatticeB_of_coheight_le
#print axioms quadricRulingLattice_of_coheight_le
#print axioms quadricRulingLattice_of_corrected

end GSTG5ComapChainLower

end -- noncomputable section
