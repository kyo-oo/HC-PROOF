import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricTruncationZ

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-C08 — THE LOWER COMAP CHAIN (the G5 chain war, low-weight half)

**Strike C08 of the GST quadric gates (the G5 chain war's LOWER half).**
G5 is the seeds' ruling lattice gate `QuadricRulingLattice m`
(`GSTQuadricSeeds.lean:441`): `Order.coheight (quadricRulingPointA m) = m`
(and its side-B twin).  C09 owns the UPPER transport (every chain above
the ruling point has length at most `m`, through the side retraction);
THIS MODULE owns the LOWER bound, and its weapon is the COMAP CHAIN
through the truncation tower — the low-weight half of W6-H's corrected
weight map (the mirrored finding, `GSTQuadricTruncationZ.lean:17-56`):
the LOW weights `p < m` are the TRUNCATION SUB-QUADRICS, whose prime
ideals are the tower chain

  (0) = J₀ ⊊ J₁ ⊊ … ⊊ J_{m-1} ⊊ A

— `J_p = quadSideIdeal m (quadTruncKept m p)` the images of the cut
variables in the quadric quotient, `A = quadricRulingIdealA m` the ruling
ideal — EVERY row a comap through the truncation (§3): `J_p` is the
comap of its image (a hyperbolic prime of the `q`-th truncated ring
`R/J_q`) through the truncation quotient map `R → R/J_q`, and the zeroth
row is the comap of the truncated ring's zero ideal.  The chain carries
`m` strict steps below the ruling ideal (the top step's witness
`X_{m+1}`: killed by the ruling, kept at every tower level `q ≤ m`), so
the ruling point sits below the full tower point chain

  rulingA < x_{m-1} < x_{m-2} < … < x₀  (the quadric's generic point),

`m` strict steps upward — the coheight LOWER bound of G5-A:

  `quadricRulingLatticeA_coheight_ge` — `(m : ℕ∞) ≤ coheight rulingA`

given the hyperbolic-primality keystone `QuadricTruncationPrimality m`
(W6-H's gate 1, the C10 front, entered as a named hypothesis — the
keystone's business, never restated here as proved).

## THE COMAP OF THE HYPERBOLIC LATTICE THROUGH THE TRUNCATION (§3)

The ruling-lattice module's §1 bricks (`quadComap_isPrime`,
`GSTQuadricRulingLattice.lean:76`) comap the primes of the HEAD
POLYNOMIAL RING through the side retraction — primes ABOVE the ruling
ideal, the upper transport's raw material.  The lower chain needs primes
BELOW the ruling ideal, and its transport is the truncation quotient
maps: for each `q`, the ring `quadTruncRing m q = R/J_q` (the coordinate
ring of the `q`-th hyperbolic sub-quadric) and the truncation map
`quadTruncMap m q : R → R/J_q` (kernel exactly `J_q`, the comap of the
zero ideal — §3).  Every tower prime `J_p` (`q ≤ p`) and the ruling
ideal `A` itself (`q ≤ m+1`) IS the comap of its image through the
truncation map (`Ideal.comap_map_of_surjective`, the round trip
`J_p ⊔ J_q = J_p` through the tower's own nesting law
`quadTruncIdeal_mono`), and primality transports both ways: the comap of
a hyperbolic prime is prime (`quadTruncComap_isPrime`, the
ruling-lattice module's own green proof mirrored at the truncation map),
and the image of a tower prime in the truncated ring is prime
(`Ideal.map_isPrime_of_surjective` with the kernel law).  The chain's
rows are the comap readings of the hyperbolic lattice of the truncated
rings.

## THE KEPT-VARIABLE RECEIPTS, RE-FORGED (§0-§2)

The strictness of every step is the kept-variable receipt: the
`(k+1)`-st cut kills `X_{2m+1-k}`, which is KEPT (hence absent) at level
`k`; the ruling kills `X_{m+1}`, which is kept at every level `q ≤ m`.
The seeds' retraction route (`quadQuotientMap_X_not_mem_quadSideIdeal`,
`GSTQuadricSeeds.lean:289`) needs isotropy — the form must die under
the side projection — and at the truncation kept sets of the LOW weights
the form RESTRICTS (the antidiagonal pairs `(p,…,m)` survive), so the
retraction route is inert exactly where the chain needs it.  The
evaluation route needs nothing: the ℂ-point `e_a` (all variables zero
except `X_a ↦ 1`) lies ON the quadric (the parity kill: the antidiagonal
never pairs a variable with itself, `2a ≠ 2m+1`), the evaluation
descends to the quadric quotient, every cut variable dies at `e_a`
while the kept variable reads `1` — membership would force `1 = 0`.
The §0-§2 receipts below re-forge the substrate drop's audited proof
bodies verbatim (`GSTQuadricKeptVariable.lean`, the held candidate — this
module lands SELF-CONTAINED on the repo's green imports; the substrate's
own §0-§4 spellings are the same mathematics, and either landing
carries the shared content).

## THE POINT SIDE AND THE KILL (§5-§6)

Under the keystone each `J_p` is prime (`p < m`), the not-irrelevant
receipt (§2) makes it a genuine `Proj` point `x_p` of the quadric
scheme, and the specialization-order bridge (`quadricScheme_le_iff_ideal`
§5: the order is reverse inclusion of homogeneous ideals — the CI-green
`le_iff_ideal` twin of the finite-line module, transposed verbatim)
turns the ideal chain into the point chain: the tower steps
`x_{k+1} < x_k` (§5), the level-0 point is the TOP (its ideal is `(0)`,
`IsMax`, coheight zero), and the ruling point sits strictly below
`x_{m-1}` (§5's new link, the top step's receipt).  The coheight
induction (the corpus's own `Order.coheight_add_one_le` route,
`GSTFiniteLinePointAlgebra.lean:1211-1214`, closed with `gcongr` for the
additive lifts — the corpus's own additive-lift law, never
`add_le_add_right`-orientation roulette) iterates the chain to the LOWER
BOUNDS: `p ≤ coheight x_p` (the low-weight lattice gate's lower half,
`quadricTruncTowerPoint_coheight_ge`) and `m ≤ coheight rulingA` (THE
G5-A KILL, §6).  The antisymmetry closings ride the corpus's green
descend-to-ℕ idiom (`ENat.ne_top_iff_exists` + `ENat.natCast_le_natCast`
+ `congrArg`, the `lineClosedPointAt_coheight` closing,
`GSTFiniteLinePointAlgebra.lean:1253-1262` — never a bare `le_antisymm`
at the ℕ∞ level, where the two bounds can carry different LE-instance
spellings).

## THE PACKAGING (the gates' satisfaction)

* `quadricTruncationLattice_of_coheight_le` (§6): the truncation
  lattice gate at the LOW-WEIGHT SLICE (`QuadricTruncationLattice m`,
  `GSTQuadricTruncationZ.lean:213`) fires from the UPPER bound alone —
  this module supplies the points, the not-irrelevance, and the lower
  bound; the chain war's successor (C09) supplies the upper transport.
* `quadricRulingLatticeA_of_coheight_le` (§6): the FIRST CONJUNCT of
  G5 — `Order.coheight (quadricRulingPointA m) = m` — fires from the
  upper bound alone given the keystone; with C09's transport and C10's
  keystone the G5-A conjunct of the ruling lattice gate is discharged,
  the low-weight comap chain its load-bearing half.

Receipt ledger: every statement is proved unconditionally at its stated
gate scope; the keystone (`QuadricTruncationPrimality m`) and the chain
war's upper bounds enter ONLY as named hypotheses (W6-H's own
interfaces); the side-B mirror (the ruling-B lower chain at the
head-side truncation kept sets) is the SEAM this module names openly —
the same receipts transpose under the index reflection `i ↦ 2m+1-i`.
Zero placeholder tokens, zero assumed content, zero kernel-bridging
tactics.  CI-only law: the kernel is the arbiter.  Designated repair
points P1-P9 in the footer.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTQuadricTruncationZ
open MvPolynomial

-- The order on the quadric scheme's points is the SPECIALIZATION order of
-- its Zariski topology (`x ≤ y ↔ x ∈ closure {y}`), provisioned locally —
-- the corpus discipline (`GSTFiniteLinePointAlgebra.lean:802`,
-- `GSTQuadricSeeds.lean:436`): every `≤` and every `Order.coheight` below
-- is stated against this order.
attribute [local instance] specializationOrder

namespace GSTG5ComapChain

/-! ## §0 The point-evaluation ladder (the closed point `e_a` on the quadric) -/

/-- **THE COORDINATE ASSIGNMENT** — the ℂ-point `e_a` of the ambient
projective space: every variable reads `0` except `X_a`, which reads `1`. -/
def quadEvalAssign (m : ℕ) (a : Fin (2 * m + 2)) : Fin (2 * m + 2) → ℂ :=
  fun j => if j = a then 1 else 0

/-- **THE POINT EVALUATION** — the ℂ-algebra map evaluating a quadric
polynomial at `e_a` (`MvPolynomial.aeval` of the coordinate assignment;
`research/pin/mathlib-51e6992/Algebra_MvPolynomial_Eval.lean:593`, the
`aeval_X` reading `:611`). -/
noncomputable def quadPointEval (m : ℕ) (a : Fin (2 * m + 2)) :
    quadRing m →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (quadEvalAssign m a)

/-- The evaluation reads the variables off the assignment. -/
theorem quadPointEval_X (m : ℕ) (a j : Fin (2 * m + 2)) :
    quadPointEval m a (X j) = quadEvalAssign m a j :=
  MvPolynomial.aeval_X (quadEvalAssign m a) j

/-- **THE PARITY KILL** — the quadric form dies at every coordinate
point: no form term `X_i * X_{2m+1-i}` can read `1` twice, because the
antidiagonal never pairs a variable with itself (`2a ≠ 2m+1`).  This is
the statement that `e_a` lies ON the quadric, for every `a`. -/
theorem quadPointEval_quadricForm (m : ℕ) (a : Fin (2 * m + 2)) :
    quadPointEval m a (quadricForm m) = 0 := by
  unfold quadricForm
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, quadPointEval_X, quadPointEval_X]
  show (if (i.castLE (by omega : m + 1 ≤ 2 * m + 2)) = a then (1 : ℂ) else 0) *
      (if (Fin.mk (2 * m + 1 - (i : ℕ))
          (by omega : 2 * m + 1 - (i : ℕ) < 2 * m + 2)) = a then (1 : ℂ) else 0) = 0
  by_cases hia : (i.castLE (by omega : m + 1 ≤ 2 * m + 2)) = a
  · have hja : ¬ (Fin.mk (2 * m + 1 - (i : ℕ))
        (by omega : 2 * m + 1 - (i : ℕ) < 2 * m + 2)) = a := by
      intro htaileq
      have h1 : (i : ℕ) = (a : ℕ) := congrArg Fin.val hia
      have h2 : (2 * m + 1 - (i : ℕ)) = (a : ℕ) := congrArg Fin.val htaileq
      omega
    rw [if_pos hia, one_mul, if_neg hja]
  · rw [if_neg hia, zero_mul]

/-- The quadric ideal dies under the point evaluation (the form
generates the ideal and dies at `e_a` — the seeds'
`quadIdeal_le_ker_quadSideProj` pattern, `GSTQuadricSeeds.lean:205-216`). -/
theorem quadPointEval_quadIdeal_le (m : ℕ) (a : Fin (2 * m + 2)) :
    quadIdeal m ≤ RingHom.ker (quadPointEval m a).toRingHom := by
  rw [quadIdeal, Ideal.span_le]
  rintro r hr
  unfold quadFormSet at hr
  rw [Set.mem_singleton_iff] at hr
  subst hr

  exact quadPointEval_quadricForm m a

/-- **THE DESCENDED POINT EVALUATION** — the ℂ-algebra map from the quadric
quotient reading a function's value at the ℂ-point `e_a` of the quadric
(the seeds' `quadSideRetraction` descent pattern,
`GSTQuadricSeeds.lean:220-227`). -/
noncomputable def quadPointQuotientEval (m : ℕ) (a : Fin (2 * m + 2)) :
    quadQuotient m →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (quadIdeal m) (quadPointEval m a)
    (fun p hp => by
      have hk := quadPointEval_quadIdeal_le m a hp
      rwa [RingHom.mem_ker] at hk)

/-- The descended evaluation on a quotient image is the ring-level
evaluation (the seeds' `quadSideRetraction_mk` receipt, `:229-231`). -/
theorem quadPointQuotientEval_mk (m : ℕ) (a : Fin (2 * m + 2)) (t : quadRing m) :
    quadPointQuotientEval m a (quadQuotientMap m t) = quadPointEval m a t := rfl

/-- The descended evaluation reads a variable image off the assignment:
`X_j ↦ [j = a]`. -/
theorem quadPointQuotientEval_mk_X (m : ℕ) (a j : Fin (2 * m + 2)) :
    quadPointQuotientEval m a (quadQuotientMap m (X j)) = quadEvalAssign m a j := by
  rw [quadPointQuotientEval_mk, quadPointEval_X]

/-! ## §1 THE KEPT-VARIABLE RECEIPT (isotropy dropped) -/

/-- **THE KEPT-VARIABLE RECEIPT (the general side-family form).**  A kept
variable's image does not lie in the side ideal: the ℂ-point `e_a` lies
on the subvariety the killed variables cut out (every killed `X_j`
vanishes at it, `a ≠ j`), so the whole side ideal dies under the
descended evaluation — while `X_a` reads `1`.  THE ISOTROPY HYPOTHESIS
IS DROPPED: the seeds' retraction route
(`quadQuotientMap_X_not_mem_quadSideIdeal`, `GSTQuadricSeeds.lean:289`)
needs `QuadSideIsotropic` (the form must die under the side projection —
at the truncation kept sets of the low weights the form RESTRICTS); the
evaluation route needs nothing, and so carries the truncation ideals. -/
theorem quadQuotientMap_X_not_mem_quadSideIdeal_eval (m : ℕ)
    (S : Fin (2 * m + 2) → Prop) {a : Fin (2 * m + 2)} (ha : S a) :
    quadQuotientMap m (X a) ∉ quadSideIdeal m S := by
  intro hmem
  -- the side ideal dies at the ℂ-point e_a: every generator does
  have hle : quadSideIdeal m S ≤ RingHom.ker (quadPointQuotientEval m a).toRingHom := by
    rw [quadSideIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    show quadQuotientMap m (X (j : Fin (2 * m + 2))) ∈
      RingHom.ker (quadPointQuotientEval m a).toRingHom
    rw [RingHom.mem_ker]
    show quadPointQuotientEval m a (quadQuotientMap m (X (j : Fin (2 * m + 2)))) = 0
    rw [quadPointQuotientEval_mk_X]
    unfold quadEvalAssign
    refine if_neg ?_
    intro hja
    exact j.2 (by rw [hja]; exact ha)
  -- but the kept variable reads 1 at e_a
  have hk := hle hmem
  erw [RingHom.mem_ker, quadPointQuotientEval_mk_X m a a] at hk
  unfold quadEvalAssign at hk
  rw [if_pos rfl] at hk
  exact one_ne_zero hk

/-- **THE TRUNCATION INSTANCE** — at weight `p`, a kept variable's image
(index `< 2m+2-p`) does not lie in the truncation ideal `J_p`.  THE
RECEIPT of every strict step of the tower chain and of the ruling step
(the chain strictness's raw material). -/
theorem quadTruncKeptVariable_not_mem (m : ℕ) (p : ℕ) (a : Fin (2 * m + 2))
    (ha : quadTruncKept m p a) :
    quadQuotientMap m (X a) ∉ quadSideIdeal m (quadTruncKept m p) :=
  quadQuotientMap_X_not_mem_quadSideIdeal_eval m (quadTruncKept m p) ha

/-! ## §2 The not-irrelevant receipt and the truncation point -/

/-- **THE NOT-IRRELEVANT RECEIPT (the `HomogeneousIdeal` shape)** — a
side ideal with a kept witness does not swallow the irrelevant ideal:
the kept variable's image is a degree-one element OF the irrelevant
ideal (`quadQuotientMap_X_mem_quadGrading_one`,
`GSTQuadricSeeds.lean:301`) that is absent from the side ideal (§1).
The exact `not_irrelevant_le` shape the `ProjectiveSpectrum`
constructor consumes (the seeds' `quadSidePoint` argument block,
`GSTQuadricSeeds.lean:330-343`). -/
theorem quadSideHomogeneousIdeal_not_irrelevant_le (m : ℕ)
    (S : Fin (2 * m + 2) → Prop) {a : Fin (2 * m + 2)} (ha : S a) :
    ¬ (HomogeneousIdeal.irrelevant (quadGrading m)) ≤
      quadSideHomogeneousIdeal m S := by
  intro hle
  have hmem : quadQuotientMap m (X a) ∈ quadSideIdeal m S := by
    have h1 : quadQuotientMap m (X a) ∈
        (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem (quadGrading m) (by omega)
        (quadQuotientMap_X_mem_quadGrading_one m a)
    have h2 : (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal ≤
        quadSideIdeal m S := by
      show (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal ≤
        (quadSideHomogeneousIdeal m S).toIdeal
      exact (toIdeal_le_toIdeal_iff).mpr hle
    exact h2 h1
  exact quadQuotientMap_X_not_mem_quadSideIdeal_eval m S ha hmem

/-- **THE TRUNCATION POINT** — the `Proj`-point of the truncation ideal:
the keystone's primality (a named hypothesis, the C10 front) plus this
module's not-irrelevant receipt (the seeds' `quadSidePoint` twin,
`GSTQuadricSeeds.lean:325`). -/
noncomputable def quadTruncPoint (m : ℕ) (p : ℕ)
    (hprime : (quadSideIdeal m (quadTruncKept m p)).IsPrime)
    (a : Fin (2 * m + 2)) (ha : quadTruncKept m p a) :
    quadricScheme m where
  asHomogeneousIdeal := quadSideHomogeneousIdeal m (quadTruncKept m p)
  isPrime := hprime
  not_irrelevant_le :=
    quadSideHomogeneousIdeal_not_irrelevant_le m (quadTruncKept m p) ha

/-- The truncation point's homogeneous ideal IS the truncation ideal
(the seeds' `quadSidePoint_asIdeal` twin, `:345-348`). -/
theorem quadTruncPoint_asIdeal (m : ℕ) (p : ℕ)
    (hprime : (quadSideIdeal m (quadTruncKept m p)).IsPrime)
    (a : Fin (2 * m + 2)) (ha : quadTruncKept m p a) :
    (quadTruncPoint m p hprime a ha).asHomogeneousIdeal.toIdeal =
      quadSideIdeal m (quadTruncKept m p) :=
  rfl

/-- **THE CHAIN'S BASE IS `(0)`** — the zeroth truncation ideal
(everything kept, nothing killed) is the zero ideal. -/
theorem quadTruncIdeal_zero_eq_bot (m : ℕ) :
    quadSideIdeal m (quadTruncKept m 0) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact absurd (quadTruncKept_zero m (j : Fin (2 * m + 2))) j.2

/-- The zeroth truncation ideal is below EVERY ideal (the input shape of
the level-0 tower point's maximality, §5). -/
theorem quadTruncIdeal_zero_le (m : ℕ) (J : Ideal (quadQuotient m)) :
    quadSideIdeal m (quadTruncKept m 0) ≤ J := by
  rw [quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact absurd (quadTruncKept_zero m (j : Fin (2 * m + 2))) j.2

/-! ## §3 The truncation comap (the hyperbolic lattice through the
truncation) -/

/-- **THE TRUNCATED RING** — the `q`-th hyperbolic sub-quadric's
coordinate ring: the quadric quotient by the `q`-th truncation ideal
(`R/J_q`; at the low weights the split form restricts to the truncated
hyperbolic form `tf_q = Σ_{i=q}^{m} X_i X_{2m+1-i}` on the kept
variables, and this quotient is its coordinate ring — W6-H's route
ledger, `GSTQuadricTruncationZ.lean:183-186`). -/
abbrev quadTruncRing (m q : ℕ) : Type :=
  quadQuotient m ⧸ quadSideIdeal m (quadTruncKept m q)

-- the truncated ring's carrier instance (the `GSTQuadricRing.lean:158`
-- discipline one level down: the quotient of the corpus-instantiated
-- `quadQuotient m`).  The ℂ-algebra row is the successor front's extension
-- point (C09's graded transports) — nothing below consumes it, so it is
-- left to the module that first needs it.
instance (m q : ℕ) : CommRing (quadTruncRing m q) := inferInstance

/-- **THE TRUNCATION MAP** — the quotient map of the `q`-th truncation
(the comap carrier of the whole §: the hyperbolic lattice's primes
comap through it into the quadric quotient). -/
def quadTruncMap (m q : ℕ) : quadQuotient m →+* quadTruncRing m q :=
  Ideal.Quotient.mk (quadSideIdeal m (quadTruncKept m q))

/-- The truncation map is surjective (`Ideal.Quotient.mk_surjective`,
corpus-green at `GSTQuadricRing.lean:181`). -/
theorem quadTruncMap_surjective (m q : ℕ) :
    Function.Surjective (quadTruncMap m q) :=
  Ideal.Quotient.mk_surjective (I := quadSideIdeal m (quadTruncKept m q))

/-- **THE KERNEL LAW AS THE COMAP OF THE ZERO IDEAL** — the comap of the
truncated ring's zero ideal through the truncation map IS the truncation
ideal `J_q`: the zeroth row of the hyperbolic lattice, read as a comap
(membership in the comap of `⊥` is vanishing under the map
(`Submodule.mem_bot`, pinned `RingTheory_Ideal_Lattice.lean:92`,
corpus-green at `GSTClassicalHodgeGuardedFrontierConversion.lean:115`),
and the quotient's zero-membership receipt is `Ideal.Quotient.eq_zero_iff_mem`,
corpus-green at `GSTQuadricRing.lean:186-189`). -/
theorem quadTruncMap_comap_bot (m q : ℕ) :
    Ideal.comap (quadTruncMap m q) ⊥ =
      quadSideIdeal m (quadTruncKept m q) := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap] at hx
    have hz : quadTruncMap m q x = 0 :=
      (Submodule.mem_bot (R := quadTruncRing m q)).mp hx
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hz
  · intro x hx
    rw [Ideal.mem_comap]
    exact (Submodule.mem_bot (R := quadTruncRing m q)).mpr
      ((Ideal.Quotient.eq_zero_iff_mem).mpr hx)

/-- **THE COMAP OF A HYPERBOLIC PRIME IS PRIME** — the first comap brick
at the truncation: the preimage of a prime of the truncated ring under
the truncation map is a prime of the quadric quotient (the
ruling-lattice module's own green `quadComap_isPrime` proof, mirrored
verbatim at the truncation map — `GSTQuadricRulingLattice.lean:76-100`;
the membership route: comap membership is the map membership,
`Ideal.mem_comap`, `research/pin/mathlib-51e6992/RingTheory_Ideal_Maps_pin.lean:80`).
The Mathlib-native alternative: `Ideal.comap_isPrime`, pin `:258-260`. -/
theorem quadTruncComap_isPrime (m q : ℕ) {K : Ideal (quadTruncRing m q)}
    (hK : K.IsPrime) : (Ideal.comap (quadTruncMap m q) K).IsPrime := by
  constructor
  · intro htop
    have hone' : (1 : quadQuotient m) ∈ Ideal.comap (quadTruncMap m q) K := by
      rw [htop]
      simp
    rw [Ideal.mem_comap, map_one] at hone'
    have hKtop : K = ⊤ := by
      refine le_antisymm le_top (fun y _ => ?_)
      have hy : y * (1 : quadTruncRing m q) ∈ K :=
        Ideal.mul_mem_left K y hone'
      rwa [mul_one] at hy
    exact hK.1 hKtop
  · intro x y hxy
    rw [Ideal.mem_comap, map_mul] at hxy
    rcases hK.2 hxy with h | h
    · exact Or.inl (by rw [Ideal.mem_comap]; exact h)
    · exact Or.inr (by rw [Ideal.mem_comap]; exact h)

/-- **THE TOWER PRIME IS THE COMAP OF ITS HYPERBOLIC IMAGE** — for
`q ≤ p`, the `p`-th truncation ideal is the comap of its image (a row of
the hyperbolic lattice of the `q`-th truncated ring) through the
truncation map: `Ideal.comap_map_of_surjective`
(`research/pin/mathlib-51e6992/RingTheory_Ideal_Maps_pin.lean:587-588`,
consumed at the pin's own Krull file `:90`/`:129`) gives
`comap (map J_p) = J_p ⊔ comap ⊥`, the comap-of-zero receipt (§) reads
`comap ⊥ = J_q`, and the tower's own nesting law `quadTruncIdeal_mono`
(`GSTQuadricTruncationZ.lean:168`) closes the join at `J_p`.  THE
COMAP CHAIN'S TOWER ROWS. -/
theorem quadTruncIdeal_eq_comap_map (m : ℕ) {q p : ℕ} (hqp : q ≤ p) :
    Ideal.comap (quadTruncMap m q)
      (Ideal.map (quadTruncMap m q) (quadSideIdeal m (quadTruncKept m p))) =
      quadSideIdeal m (quadTruncKept m p) := by
  rw [Ideal.comap_map_of_surjective (quadTruncMap m q) (quadTruncMap_surjective m q),
    quadTruncMap_comap_bot m q]
  exact sup_eq_left.mpr (quadTruncIdeal_mono m hqp)

/-- **THE HYPERBOLIC IMAGE OF A TOWER PRIME IS PRIME** — the primality
transport up the truncation: a tower prime's image in the truncated
ring is prime there (`Ideal.map_isPrime_of_surjective`,
`research/pin/mathlib-51e6992/RingTheory_Ideal_Maps_pin.lean:1102-1104`,
consumed at the pin's Krull file `:124`; the kernel bound is the
comap-of-zero receipt + the nesting law).  The hyperbolic lattice of the
`q`-th truncated ring is the image of the tower above it. -/
theorem quadTruncMap_isPrime_image (m : ℕ) {q p : ℕ} (hqp : q ≤ p)
    (hp : (quadSideIdeal m (quadTruncKept m p)).IsPrime) :
    (Ideal.map (quadTruncMap m q) (quadSideIdeal m (quadTruncKept m p))).IsPrime := by
  haveI := hp
  exact Ideal.map_isPrime_of_surjective (quadTruncMap_surjective m q)
    (by rw [RingHom.ker_eq_comap_bot, quadTruncMap_comap_bot m q]
        exact quadTruncIdeal_mono m hqp)

/-- **THE TOWER IS THE RULING AT ITS LIMIT** — the `(m+1)`-st truncation
ideal IS the ruling ideal A (the truncation kept set at `m+1` is the
side-A kept set): the chain's top row is the ruling, and the gate's
scope `p < m` stops exactly below it — the middle weight `p = m` is the
reducible row (`tf_m = X_m X_{m+1}`, the two-rulings phenomenon, the
`hZne` exclusion of `GSTQuadricTruncationZ.lean:43-45`), so the PRIME
chain ends at `J_{m-1} ⊊ A` (§4), its `m` strict steps the G5-A lower
bound's length. -/
theorem quadTruncIdeal_rulingA_eq (m : ℕ) :
    quadSideIdeal m (quadTruncKept m (m + 1)) = quadricRulingIdealA m := by
  have hke : quadTruncKept m (m + 1) = quadSideA m := by
    funext i
    apply propext
    show ((i : ℕ) < 2 * m + 2 - (m + 1)) ↔ ((i : ℕ) < m + 1)
    omega
  rw [hke]

/-- **THE RULING IS BELOW EVERY TRUNCATION IDEAL** — the truncation
kill-set `{2m+2-q, …, 2m+1}` sits inside the ruling kill-set
`{m+1, …, 2m+1}` for `q ≤ m+1` (the W6-H `quadTruncIdeal_mono` argument
block, `GSTQuadricTruncationZ.lean:168-175`, at the ruling side; the
generators' membership is the green `mem_quadricRulingIdealA`,
`GSTQuadricSeeds.lean:371`). -/
theorem quadTruncIdeal_le_rulingA (m : ℕ) {q : ℕ} (hq : q ≤ m + 1) :
    quadSideIdeal m (quadTruncKept m q) ≤ quadricRulingIdealA m := by
  show quadSideIdeal m (quadTruncKept m q) ≤ quadSideIdeal m (quadSideA m)
  rw [quadSideIdeal, quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  refine Ideal.subset_span ⟨⟨j.1, ?_⟩, rfl⟩
  have hj : ¬ ((j.1 : Fin (2 * m + 2)) : ℕ) < 2 * m + 2 - q := j.2
  show ¬ ((j.1 : Fin (2 * m + 2)) : ℕ) < m + 1
  omega

/-- **THE RULING IDEAL IS THE COMAP OF ITS HYPERBOLIC IMAGE** — the
chain's TOP row as a comap: for `q ≤ m+1` the ruling ideal is the comap
of its image in the `q`-th truncated ring (the same round trip — the
`q`-level truncation ideal sits below the ruling by §4's receipt). -/
theorem quadricRulingIdealA_eq_comap_map (m : ℕ) {q : ℕ} (hq : q ≤ m + 1) :
    Ideal.comap (quadTruncMap m q)
      (Ideal.map (quadTruncMap m q) (quadricRulingIdealA m)) =
      quadricRulingIdealA m := by
  rw [Ideal.comap_map_of_surjective (quadTruncMap m q) (quadTruncMap_surjective m q),
    quadTruncMap_comap_bot m q]
  exact sup_eq_left.mpr (quadTruncIdeal_le_rulingA m hq)

/-- **THE RULING'S HYPERBOLIC IMAGE IS PRIME** — the image of the ruling
ideal in the truncated ring is prime there (the green ruling-A
primality `quadricRulingIdealA_isPrime`, `GSTQuadricSeeds.lean:389`,
transported up the truncation by the same
`Ideal.map_isPrime_of_surjective` route).  The ruling IS a row of the
hyperbolic lattice of every truncated ring below it. -/
theorem quadTruncMap_isPrime_rulingA_image (m : ℕ) {q : ℕ} (hq : q ≤ m + 1) :
    (Ideal.map (quadTruncMap m q) (quadricRulingIdealA m)).IsPrime := by
  haveI := quadricRulingIdealA_isPrime m
  exact Ideal.map_isPrime_of_surjective (quadTruncMap_surjective m q)
    (by rw [RingHom.ker_eq_comap_bot, quadTruncMap_comap_bot m q]
        exact quadTruncIdeal_le_rulingA m hq)

/-! ## §4 The chain strictness (the `⊊` of `(0) = J₀ ⊊ … ⊊ A`) -/

/-- **THE TOWER STEP IS STRICT** — every cut adds a genuinely new
generator: the variable `X_{2m+1-k}` that the `(k+1)`-st cut kills is
KEPT (hence absent, by §1) at level `k`.  The strict steps of the
tower chain. -/
theorem quadTruncIdeal_step_lt (m : ℕ) {k : ℕ} (hk : k ≤ 2 * m + 1) :
    quadSideIdeal m (quadTruncKept m k) <
      quadSideIdeal m (quadTruncKept m (k + 1)) := by
  have hd : quadTruncKept m k ⟨2 * m + 1 - k, by omega⟩ :=
    by show 2 * m + 1 - k < 2 * m + 2 - k; omega
  have hmem : quadQuotientMap m (X ⟨2 * m + 1 - k, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadTruncKept m (k + 1)) := by
    refine mem_quadSideIdeal m (quadTruncKept m (k + 1)) ?_
    show ¬ (2 * m + 1 - k < 2 * m + 2 - (k + 1))
    omega
  have hnotmem := quadTruncKeptVariable_not_mem m k ⟨2 * m + 1 - k, by omega⟩ hd
  exact ⟨quadTruncIdeal_mono m (by omega),
    fun hge => hnotmem (hge hmem)⟩

/-- **THE RULING STEP IS STRICT** — the chain's TOP step: the ruling
kills `X_{m+1}`, which every tower level `q ≤ m` keeps (kept at level
`q` iff `m+1 < 2m+2-q`, i.e. `q < m+1`), so `X_{m+1}` lies in the
ruling ideal and outside `J_q`.  THE `m`-STEP CHAIN BELOW THE RULING:

  (0) = J₀ ⊊ J₁ ⊊ … ⊊ J_{m-1} ⊊ A

— `m` strict steps (`m-1` tower steps + this one), the G5-A lower
bound's length. -/
theorem quadTruncIdeal_lt_rulingA (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    quadSideIdeal m (quadTruncKept m q) < quadricRulingIdealA m := by
  have hkept : quadTruncKept m q ⟨m + 1, by omega⟩ :=
    by show m + 1 < 2 * m + 2 - q; omega
  have hmem : quadQuotientMap m (X ⟨m + 1, by omega⟩ : quadRing m) ∈
      quadricRulingIdealA m :=
    mem_quadricRulingIdealA m (Nat.le_refl (m + 1))
  have hnotmem : quadQuotientMap m (X ⟨m + 1, by omega⟩ : quadRing m) ∉
      quadSideIdeal m (quadTruncKept m q) :=
    quadTruncKeptVariable_not_mem m q ⟨m + 1, by omega⟩ hkept
  exact ⟨quadTruncIdeal_le_rulingA m (by omega), fun hge => hnotmem (hge hmem)⟩

/-! ## §5 The point side (the order bridge, the tower points, the
ruling link) -/

/-- **THE QUADRIC'S ORDER BRIDGE** — the specialization order on the
quadric scheme's points is reverse inclusion of homogeneous ideals (the
CI-green `le_iff_ideal` of the finite-line module,
`GSTFiniteLinePointAlgebra.lean:807-823`, transposed verbatim: every
ingredient — `ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure`
(pinned `ProjectiveSpectrum_Topology.lean:312`),
`vanishingIdeal_singleton` (`:111`), `mem_zeroLocus` (`:76`),
`specializes_iff_mem_closure` (corpus-green `:819`) — is generic in the
grading).  The generic point is the TOP, closed points the BOTTOM;
coheight counts the strict chains upward. -/
theorem quadricScheme_le_iff_ideal (m : ℕ) (x y : quadricScheme m) :
    x ≤ y ↔ y.asHomogeneousIdeal.toIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
  have key : ∀ a b : ProjectiveSpectrum (quadGrading m),
      a ∈ closure ({b} : Set (ProjectiveSpectrum (quadGrading m))) ↔
        b.asHomogeneousIdeal.toIdeal ≤ a.asHomogeneousIdeal.toIdeal := by
    intro a b
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.mem_zeroLocus _ _ _
  constructor
  · intro h
    have hc : x ∈ closure ({y} : Set (quadricScheme m)) :=
      (specializes_iff_mem_closure (x := y) (y := x)).mp h
    exact (key x y).mp hc
  · intro h
    have hc : x ∈ closure ({y} : Set (quadricScheme m)) := (key x y).mpr h
    exact (specializes_iff_mem_closure (x := y) (y := x)).mpr hc

/-- **THE TOWER POINT** — the level-`p` truncation point at the canonical
kept witness `X₀` (kept at every level `p ≤ 2m+1`), under the keystone. -/
noncomputable def quadTruncTowerPoint (m : ℕ) (QP : QuadricTruncationPrimality m)
    (p : ℕ) (hp : p < m) : quadricScheme m :=
  quadTruncPoint m p (QP p hp) ⟨0, by omega⟩
    (by show (0 : ℕ) < 2 * m + 2 - p; omega)

/-- The tower point's homogeneous ideal IS the truncation ideal. -/
theorem quadTruncTowerPoint_asIdeal (m : ℕ) (QP : QuadricTruncationPrimality m)
    (p : ℕ) (hp : p < m) :
    (quadTruncTowerPoint m QP p hp).asHomogeneousIdeal.toIdeal =
      quadSideIdeal m (quadTruncKept m p) :=
  rfl

/-- **THE TOWER CHAIN IS STRICT AT THE POINTS** — the level-`(k+1)` point
is strictly below the level-`k` point in the specialization order: the
order bridge turns the ideal strictness into the order strictness
through the points' own ideals (the corpus's `lineClosedPointAt_lt`
pattern, `GSTFiniteLinePointAlgebra.lean:1186-1204`). -/
theorem quadTruncTowerPoint_lt (m : ℕ) (QP : QuadricTruncationPrimality m)
    {k : ℕ} (hk : k + 1 < m) :
    quadTruncTowerPoint m QP (k + 1) hk <
      quadTruncTowerPoint m QP k (by omega) := by
  have hd : quadTruncKept m k ⟨2 * m + 1 - k, by omega⟩ :=
    by show 2 * m + 1 - k < 2 * m + 2 - k; omega
  have hmem : quadQuotientMap m (X ⟨2 * m + 1 - k, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadTruncKept m (k + 1)) := by
    refine mem_quadSideIdeal m (quadTruncKept m (k + 1)) ?_
    show ¬ (2 * m + 1 - k < 2 * m + 2 - (k + 1))
    omega
  have hnotmem := quadTruncKeptVariable_not_mem m k ⟨2 * m + 1 - k, by omega⟩ hd
  refine ⟨(quadricScheme_le_iff_ideal m _ _).mpr
      (quadTruncIdeal_mono m (by omega)), fun hbad => ?_⟩
  have hge : quadSideIdeal m (quadTruncKept m (k + 1)) ≤
      quadSideIdeal m (quadTruncKept m k) :=
    (quadricScheme_le_iff_ideal m _ _).mp hbad
  exact hnotmem (hge hmem)

/-- **THE RULING POINT SITS STRICTLY BELOW EVERY TOWER POINT** — the
chain's top link in the specialization order: the ruling ideal strictly
contains `J_q` (§4), so the ruling point is strictly below `x_q` — the
ruling is the first step under the whole tower chain. -/
theorem quadricRulingPoint_lt_truncTowerPoint (m : ℕ)
    (QP : QuadricTruncationPrimality m) {q : ℕ} (hq : q < m) :
    quadricRulingPointA m < quadTruncTowerPoint m QP q hq := by
  have hkept : quadTruncKept m q ⟨m + 1, by omega⟩ :=
    by show m + 1 < 2 * m + 2 - q; omega
  have hmem : quadQuotientMap m (X ⟨m + 1, by omega⟩ : quadRing m) ∈
      quadricRulingIdealA m :=
    mem_quadricRulingIdealA m (Nat.le_refl (m + 1))
  have hnotmem : quadQuotientMap m (X ⟨m + 1, by omega⟩ : quadRing m) ∉
      quadSideIdeal m (quadTruncKept m q) :=
    quadTruncKeptVariable_not_mem m q ⟨m + 1, by omega⟩ hkept
  refine ⟨(quadricScheme_le_iff_ideal m _ _).mpr
      (quadTruncIdeal_le_rulingA m (by omega)), fun hbad => ?_⟩
  have hge : quadricRulingIdealA m ≤ quadSideIdeal m (quadTruncKept m q) :=
    (quadricScheme_le_iff_ideal m _ _).mp hbad
  exact hnotmem (hge hmem)

/-- **THE LEVEL-ZERO TOWER POINT IS THE TOP** — its ideal is `(0)` (§2),
so every point of the quadric scheme is below it: it is the generic
point of the whole quadric (the corpus's `lineGenericPoint_coheight`
twin, `GSTFiniteLinePointAlgebra.lean:937-941`). -/
theorem quadTruncTowerPoint_isMax (m : ℕ) (QP : QuadricTruncationPrimality m)
    (hm : 0 < m) :
    IsMax (quadTruncTowerPoint m QP 0 hm) := by
  intro y _
  exact (quadricScheme_le_iff_ideal m y (quadTruncTowerPoint m QP 0 hm)).mpr
    (quadTruncIdeal_zero_le m y.asHomogeneousIdeal.toIdeal)

/-- **THE COHEIGHT LOWER BOUND AT THE TOWER** — the strict point chain
`x_p < x_{p-1} < … < x₀` (each step §5-strict) with the level-0 point
the top (`coheight = 0`) gives `(p : ℕ∞) ≤ coheight x_p`, by induction
on the strict chain: the corpus's own `lineClosedPointAt_coheight`
route (`Order.coheight_add_one_le`,
`research/pin/mathlib-51e6992/Order_KrullDimension.lean:306`, consumed
at `GSTFiniteLinePointAlgebra.lean:1212`), iterated `p` times.  THE
LOWER-BOUND HALF OF THE TRUNCATION LATTICE GATE (W6-H's route (ii)),
delivered at the low-weight slice. -/
theorem quadTruncTowerPoint_coheight_ge (m : ℕ) (QP : QuadricTruncationPrimality m)
    {p : ℕ} (hp : p < m) :
    ((p : ℕ) : ℕ∞) ≤ Order.coheight (quadTruncTowerPoint m QP p hp) := by
  have key : ∀ k : ℕ, ∀ (hk : k ≤ p), ((k : ℕ) : ℕ∞) ≤
      Order.coheight (quadTruncTowerPoint m QP k (by omega)) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hmax : IsMax (quadTruncTowerPoint m QP 0 (by omega)) :=
          quadTruncTowerPoint_isMax m QP (by omega)
        have h0 : Order.coheight (quadTruncTowerPoint m QP 0 (by omega)) = 0 :=
          Order.coheight_eq_zero.mpr hmax
        rw [h0]
        exact le_rfl
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlt : quadTruncTowerPoint m QP (k + 1) (by omega) <
            quadTruncTowerPoint m QP k (by omega) :=
          quadTruncTowerPoint_lt m QP (by omega)
        have hone := Order.coheight_add_one_le hlt
        rw [Nat.cast_succ]
        calc ((k : ℕ) : ℕ∞) + 1 ≤
            Order.coheight (quadTruncTowerPoint m QP k (by omega)) + 1 := by
              gcongr

          _ ≤ Order.coheight (quadTruncTowerPoint m QP (k + 1) (by omega)) := hone
  exact key p (Nat.le_refl p)

/-! ## §6 THE LOWER COMAP CHAIN — the kill and the gates' packaging -/

/-- **THE ANTISYMMETRY HELPER AT ℕ∞** — the corpus's green descend-to-ℕ
closing: an ℕ∞-valued coheight pinned between two ℕ-casts is the cast of
the ℕ-level antisymmetry (`ENat.ne_top_iff_exists` +
`ENat.natCast_le_natCast` + `congrArg`, the
`lineClosedPointAt_coheight` closing,
`GSTFiniteLinePointAlgebra.lean:1253-1262` — never a bare `le_antisymm`
at the ℕ∞ level, where the two bounds can carry different LE-instance
spellings). -/
theorem quadricScheme_coheight_eq_of_le_of_ge (m : ℕ) {x : quadricScheme m}
    {p : ℕ} (hup : Order.coheight x ≤ ((p : ℕ) : ℕ∞))
    (hge : ((p : ℕ) : ℕ∞) ≤ Order.coheight x) :
    Order.coheight x = ((p : ℕ) : ℕ∞) := by
  have hnetop : Order.coheight x ≠ ⊤ := by
    intro htop
    rw [htop] at hup
    exact absurd hup (by simp)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hup hge ⊢
  exact congrArg ((↑) : ℕ → ℕ∞)
    (le_antisymm (α := ℕ) (ENat.natCast_le_natCast.mp hup)
      (ENat.natCast_le_natCast.mp hge))

/-- **THE G5-A LOWER BOUND — THE LOWER COMAP CHAIN'S KILL.**  Given the
hyperbolic-primality keystone (`QuadricTruncationPrimality m`, the C10
front, a named hypothesis), the comap chain delivers the ruling point's
coheight lower bound:

    (m : ℕ∞) ≤ Order.coheight (quadricRulingPointA m).

THE ROUTE: the tower chain's bound at level `m-1`
(`(m-1) ≤ coheight x_{m-1}`, §5's induction over the tower steps)
joined to the ruling link (§5: `rulingA < x_{m-1}`, the top step's
kept-variable receipt `X_{m+1}`), read through
`Order.coheight_add_one_le` — the chain
`rulingA < x_{m-1} < … < x₀` has `m` strict steps upward, and the
coheight counts them.  THIS IS THE LOAD-BEARING HALF OF G5-A: the
upper transport (C09) closes the gate through the packaging receipt
below. -/
theorem quadricRulingLatticeA_coheight_ge (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m) :
    ((m : ℕ) : ℕ∞) ≤ Order.coheight (quadricRulingPointA m) := by
  have hm : 0 < m := Nat.pos_of_neZero m
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  subst hk
  have hrult : quadricRulingPointA (k + 1) <
      quadTruncTowerPoint (k + 1) QP k (by omega) :=
    quadricRulingPoint_lt_truncTowerPoint (k + 1) QP (by omega)
  have hone := Order.coheight_add_one_le hrult
  have htower := quadTruncTowerPoint_coheight_ge (k + 1) QP (p := k) (by omega)
  rw [Nat.cast_succ]
  calc ((k : ℕ) : ℕ∞) + 1 ≤
      Order.coheight (quadTruncTowerPoint (k + 1) QP k (by omega)) + 1 := by
        gcongr
        exact htower
    _ ≤ Order.coheight (quadricRulingPointA (k + 1)) := hone

/-- **G5-A'S FIRST CONJUNCT FIRES FROM THE UPPER BOUND ALONE** — the
packaging receipt for the chain war's successor (C09): with this
module's comap chain (the lower bound above), the FIRST CONJUNCT of
`QuadricRulingLattice m` (`GSTQuadricSeeds.lean:441-443`)

    Order.coheight (quadricRulingPointA m) = m

discharges from the upper transport `coheight rulingA ≤ m` alone (the
strict-chain transport through the side retraction, the polynomial
coheight bound — C09's front).  The keystone enters as the named
hypothesis; the low-weight comap chain is the load-bearing half. -/
theorem quadricRulingLatticeA_of_coheight_le (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (hup : Order.coheight (quadricRulingPointA m) ≤ ((m : ℕ) : ℕ∞)) :
    Order.coheight (quadricRulingPointA m) = ((m : ℕ) : ℕ∞) :=
  quadricScheme_coheight_eq_of_le_of_ge m hup
    (quadricRulingLatticeA_coheight_ge m QP)

/-- **THE TRUNCATION LATTICE GATE FIRES FROM THE UPPER BOUND ALONE** —
the low-weight slice's gate (`QuadricTruncationLattice m`,
`GSTQuadricTruncationZ.lean:213`): this module supplies the points
(§2, the keystone + the not-irrelevant receipt), their ideals (§5), and
the coheight lower bound at every low weight (§5's induction); the
chain war's remaining half — the upper transport `coheight x_p ≤ p`
(the strict-chain transport through the truncated rings' gradings, the
polynomial coheight bounds) — discharges the gate at the whole
low-weight slice. -/
theorem quadricTruncationLattice_of_coheight_le (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hup : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (quadTruncTowerPoint m QP p hp) ≤ ((p : ℕ) : ℕ∞)) :
    QuadricTruncationLattice m := by
  intro p hp
  refine ⟨quadTruncTowerPoint m QP p hp, quadTruncTowerPoint_asIdeal m QP p hp, ?_⟩
  exact quadricScheme_coheight_eq_of_le_of_ge m (hup p hp)
    (quadTruncTowerPoint_coheight_ge m QP hp)

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) the §0 `show`-bridges at the `Fin` coercions (the parity kill's
  value ascriptions `h1`/`h2`, the `if`-unfold of `quadEvalAssign`):
  the corpus's own Fin-coercion idiom (`GSTQuadricSeeds.lean:351-359`,
  `GSTHyperbolicPrimality.lean:51-58`); fallback `change … at …`.
* (P2) `unfold quadEvalAssign` + the `if_neg` generator side (§1): if
  the unfold leaves a folded spelling, close with
  `simp only [quadEvalAssign]`; the `j.2 (by rw [hja]; exact ha)` kill
  is direction-robust (fallback `fun hja => j.2 (hja ▸ ha)`).
* (P3) the `rfl` asIdeal receipts (§2/§5, one extra delta through
  `quadTruncTowerPoint`/`quadTruncPoint`): the seeds' `rfl` precedent
  (`GSTQuadricSeeds.lean:345-348`); fallback the explicit
  `exact quadTruncPoint_asIdeal … _ _`.
* (P4) `quadricScheme_le_iff_ideal` (§5): the verbatim transpose of the
  CI-green `le_iff_ideal` — the one defeq load is the `Proj`-carrier
  (`quadricScheme m`'s points against `ProjectiveSpectrum (quadGrading m)`),
  the twin's own load; fallback: spell the `key` lemma's closure over
  the Scheme's underlying set type.
* (P5) the defeq-ascriptions of §5 (the bridge's `.mp`/`.mpr` read at
  the truncation-ideal and ruling-ideal spellings): the points' asIdeal
  receipts are `rfl`, so `exact` closes at default transparency;
  fallback: rewrite the goal with the asIdeal receipts first.
* (P6) the `⟨_, _⟩` strictness constructors (§4/§5, both the ideal and
  the point level): the corpus's `lineClosedPointAt_lt` precedent
  (`GSTFiniteLinePointAlgebra.lean:1186`); fallback `lt_of_le_not_le`
  with the same two components.
* (P7) the additive lifts of the two inductions (§5/§6): `gcongr` —
  the corpus's own additive-lift law (`GSTAmbientSubspaceSource.lean:615`,
  never `add_le_add_right`, whose left/right orientation in this
  Mathlib generation is nonstandard); fallback for a stuck `gcongr`:
  the `exact_mod_cast` route of `quadric_carriers_positive_dimensional`
  (`GSTQuadricCarrierGrowth.lean:373-378`).
* (P8) `quadTruncRing`'s `inferInstance` row (§3): the quotient
  of the corpus-instantiated `quadQuotient m` (the `GSTQuadricRing.lean:158`
  discipline one level down); fallback the explicit `Ideal.Quotient`
  constructors.  The ℂ-algebra row is DELIBERATELY ABSENT — nothing in
  this module consumes it; the successor that needs it (C09's graded
  transports) adds it with the same one-line `inferInstance`.
* (P9) THE SEQUENCING LAW: this module imports `GSTQuadricTruncationZ`
  (registered at `7dc47c2`, in the current roots list) — its CI verdict
  is downstream of that module's cone (and, through it, W4-C's).  Legal
  as a spine-lib ROOT (the W6-H precedent); NEVER add this module to an
  ACTIVE/DIAGNOSTICS lane entry.  THE SUBSTRATE LAW: the §0-§2/§5
  receipts re-forge the held candidate `GSTQuadricKeptVariable`'s
  audited bodies verbatim; if the substrate lands FIRST, the duplicated
  rows can be swapped for its imports in one pass (the names and
  statements are identical modulo the namespace) — and the reverse order
  needs nothing (the substrate carries none of §3/§4's ruling rows). -/

#check quadEvalAssign
#check quadPointEval
#check quadPointEval_X
#check quadPointEval_quadricForm
#check quadPointEval_quadIdeal_le
#check quadPointQuotientEval
#check quadPointQuotientEval_mk
#check quadPointQuotientEval_mk_X
#check quadQuotientMap_X_not_mem_quadSideIdeal_eval
#check quadTruncKeptVariable_not_mem
#check quadSideHomogeneousIdeal_not_irrelevant_le
#check quadTruncPoint
#check quadTruncPoint_asIdeal
#check quadTruncIdeal_zero_eq_bot
#check quadTruncIdeal_zero_le
#check quadTruncRing
#check quadTruncMap
#check quadTruncMap_surjective
#check quadTruncMap_comap_bot
#check quadTruncComap_isPrime
#check quadTruncIdeal_eq_comap_map
#check quadTruncMap_isPrime_image
#check quadTruncIdeal_rulingA_eq
#check quadTruncIdeal_le_rulingA
#check quadricRulingIdealA_eq_comap_map
#check quadTruncMap_isPrime_rulingA_image
#check quadTruncIdeal_step_lt
#check quadTruncIdeal_lt_rulingA
#check quadricScheme_le_iff_ideal
#check quadTruncTowerPoint
#check quadTruncTowerPoint_asIdeal
#check quadTruncTowerPoint_lt
#check quadricRulingPoint_lt_truncTowerPoint
#check quadTruncTowerPoint_isMax
#check quadTruncTowerPoint_coheight_ge
#check quadricScheme_coheight_eq_of_le_of_ge
#check quadricRulingLatticeA_coheight_ge
#check quadricRulingLatticeA_of_coheight_le
#check quadricTruncationLattice_of_coheight_le
#check quadTruncKept
#check quadTruncIdeal_mono
#check QuadricTruncationPrimality
#check QuadricTruncationLattice
#check quadricRulingPointA
#check quadricRulingIdealA
#check quadricRulingIdealA_isPrime

#print axioms quadPointEval_quadricForm
#print axioms quadQuotientMap_X_not_mem_quadSideIdeal_eval
#print axioms quadTruncKeptVariable_not_mem
#print axioms quadSideHomogeneousIdeal_not_irrelevant_le
#print axioms quadTruncIdeal_zero_eq_bot
#print axioms quadTruncIdeal_zero_le
#print axioms quadTruncMap_comap_bot
#print axioms quadTruncComap_isPrime
#print axioms quadTruncIdeal_eq_comap_map
#print axioms quadTruncMap_isPrime_image
#print axioms quadTruncIdeal_rulingA_eq
#print axioms quadTruncIdeal_le_rulingA
#print axioms quadricRulingIdealA_eq_comap_map
#print axioms quadTruncMap_isPrime_rulingA_image
#print axioms quadTruncIdeal_step_lt
#print axioms quadTruncIdeal_lt_rulingA
#print axioms quadricScheme_le_iff_ideal
#print axioms quadTruncTowerPoint_lt
#print axioms quadricRulingPoint_lt_truncTowerPoint
#print axioms quadTruncTowerPoint_isMax
#print axioms quadTruncTowerPoint_coheight_ge
#print axioms quadricScheme_coheight_eq_of_le_of_ge
#print axioms quadricRulingLatticeA_coheight_ge
#print axioms quadricRulingLatticeA_of_coheight_le
#print axioms quadricTruncationLattice_of_coheight_le

end GSTG5ComapChain

end -- noncomputable section
