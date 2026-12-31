import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricTruncationZ

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE25-G3 — THE KEPT-VARIABLE RECEIPT (G3-3: not-irrelevant + the tower's strictness)

**Strike G3-3 of the GST quadric gates (M1's truncation front).**  W6-H's Z
truncation family (`GSTQuadricTruncationZ.lean`, the corrected route split)
names THE KEPT-VARIABLE RECEIPT as the load-bearing input of gate 2
(`QuadricTruncationLattice`, `:213`) — twice:

* **route (i), the point's existence half**: the truncation ideal
  `J_p := quadSideIdeal m (quadTruncKept m p)` (the images of the cut variables
  in the quadric quotient) is a genuine `Proj` ideal — the `ProjectiveSpectrum`
  constructor needs its primality (gate 1, the hyperbolic-primality keystone,
  `QuadricTruncationPrimality`, `:195`) AND its not-irrelevance (the ideal must
  not swallow the irrelevant ideal: `not_irrelevant_le`, the structure's third
  field, `research/pin/mathlib-51e6992/ProjectiveSpectrum_Topology.lean:57`);
* **route (ii), the LOWER bound half**: the tower chain
  `(0) = J₀ ⊊ J₁ ⊊ … ⊊ J_p` — `quadTruncIdeal_mono` (`:168`) gives the nesting
  `≤`, gate 1 gives each step's primality, and THE STRICT STEPS ARE THE
  KEPT-VARIABLE RECEIPTS AT EACH LEVEL (the variable that dies at the next cut
  is kept — hence absent — at the current one).

THIS MODULE delivers both halves, unconditionally, plus the point-side
assembly that consumes them.

## THE ROUTE — THE CLOSED-POINT EVALUATION (the degree argument, embodied)

The named route (W6-H's docstring): "in the truncated coordinate ring the
form is homogeneous of degree two, so the degree-one component of the
principal ideal it generates is zero — a kept variable's image misses the
ideal".  The implementation here is SHARPER: the point evaluation at the
coordinate vector `e_a` (all variables sent to `0` except `X_a`, which goes to
`1`).  The evaluation kills the quadric form for EVERY `a` — the antidiagonal
never pairs a variable with itself (`2a ≠ 2m+1`, the parity kill), so
`e_a` is a ℂ-point ON the quadric — and it descends to the quadric quotient
(`§0`).  Under the descended map:

* every killed variable's image dies (`X_j ↦ [j = a] = 0` for killed `j`, as
  `a ≠ j`), so the whole truncation ideal `J_p` dies at `e_a`;
* the kept variable's image survives (`X_a ↦ 1`).

So `quadQuotientMap m (X a) ∈ J_p` would force `1 = 0`.  THE RECEIPT, at every
side-family ideal, with NO isotropy hypothesis (the seeds' twin
`quadQuotientMap_X_not_mem_quadSideIdeal`, `GSTQuadricSeeds.lean:289`, needs
`QuadSideIsotropic` for its retraction route; the evaluation route needs
nothing — and the truncation kept sets at the LOW weights `p ≤ m` are exactly
the ANISOTROPIC ones, where the retraction route is dead):

  `quadQuotientMap_X_not_mem_quadSideIdeal_eval` (§1) — for ANY
  `S : Fin (2m+2) → Prop` and ANY kept `a` (`S a`).

Geometrically: `e_a` lies ON the `p`-th truncation sub-quadric `T_p` (all its
killed coordinates vanish, and it is on the quadric), so `T_p` is NONEMPTY,
so `J_p` does not contain the irrelevant ideal — the not-irrelevant receipt
(§2), in the exact `HomogeneousIdeal` shape the `ProjectiveSpectrum`
constructor consumes (the seeds' `quadSidePoint` pattern, `:325-343`).

## What this module lands

* §0 the point-evaluation ladder: the assignment, the ℂ-algebra map, the
  PARITY KILL (the form dies at `e_a`), the descent to the quadric quotient;
* §1 THE KEPT-VARIABLE RECEIPT (the frozen statement): the general
  side-family version (isotropy DROPPED), the truncation instance
  `quadTruncKeptVariable_not_mem`, and the `p = 0` bottom instance — the
  variable images are nonzero in the quadric quotient (`X_a` is no multiple
  of the quadric form: the degree-one content of the receipt);
* §2 THE NOT-IRRELEVANT RECEIPTS and THE TRUNCATION POINT: the
  `HomogeneousIdeal`-level not-irrelevance for any side ideal with a kept
  witness, the POINT CONSTRUCTOR `quadTruncPoint` (gate 1 as a hypothesis +
  this module's receipt = W6-H's route (i), the existence half, delivered),
  and the `(0) = J₀` rows (the chain's base: `J₀` is `⊥`, and `≤` every ideal);
* §3 THE TOWER CHAIN STRICTNESS: the incremental `J_k < J_{k+1}` (the dying
  variable of each cut) and the pairwise `J_q < J_p` (`q < p`) — the
  strictness of `(0) = J₀ ≤ J₁ ≤ …`, the strict-step content of W6-H's
  route (ii);
* §4 THE LOWER-BOUND SCAFFOLD (the point side): the quadric's order bridge
  `quadricScheme_le_iff_ideal` (the CI-green `le_iff_ideal` twin of the
  finite-line module, `GSTFiniteLinePointAlgebra.lean:807-823`, transposed
  verbatim), the tower points `quadTruncTowerPoint` (given gate 1), the
  strict point chain `x_{k+1} < x_k` (each point's ideal IS its truncation
  ideal, so the ideal strictness IS the order strictness), the level-0
  tower point is the TOP of the specialization order (`IsMax`, its ideal is
  `⊥` — the whole quadric's generic point, `coheight = 0`), and THE
  COHEIGHT LOWER BOUND `(p : ℕ∞) ≤ coheight x_p` by induction on the strict
  chain — the corpus's own `lineClosedPointAt_coheight` route
  (`Order.coheight_add_one_le`, `GSTFiniteLinePointAlgebra.lean:1211-1214`),
  iterated `p` times.  The packaging receipt `quadricTruncationLattice_of_coheight_le`
  then reads: THE UPPER BOUND ALONE (the chain war's remaining half)
  DISCHARGES GATE 2.

Honesty ledger: every statement is proved unconditionally at its stated
scope; gate 1 (`QuadricTruncationPrimality`) enters only as a named
hypothesis (W6-H's own interface — the truncation point's primality is the
keystone's business, G3-2's front, never restated here as a gate).  No
`sorry`, no `admit`, no new axioms, no `native_decide`.  CI-only law: the
kernel is the arbiter.  Designated repair points P1-P7 in the footer.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTQuadricTruncationZ
open MvPolynomial

private theorem enat_sandwich {x y : ℕ∞} (h : x ≤ y) (g : y ≤ x) : x = y := le_antisymm h g


-- The order on the quadric scheme's points is the SPECIALIZATION order of
-- its Zariski topology (`x ≤ y ↔ x ∈ closure {y}`), provisioned locally —
-- the corpus discipline (`GSTFiniteLinePointAlgebra.lean:802`,
-- `GSTQuadricSeeds.lean:436`, `GSTQuadricRulingAction.lean:75`): every `≤`
-- and every `Order.coheight` below is stated against this order.
attribute [local instance] specializationOrder

namespace GSTQuadricKeptVariable

/-! ## §0 The point-evaluation ladder (the closed point `e_a` on the quadric) -/

/-- **THE COORDINATE ASSIGNMENT** — the ℂ-point `e_a` of the ambient
projective space: every variable reads `0` except `X_a`, which reads `1`. -/
def quadEvalAssign (m : ℕ) (a : Fin (2 * m + 2)) : Fin (2 * m + 2) → ℂ :=
  fun j => if j = a then 1 else 0

/-- **THE POINT EVALUATION** — the ℂ-algebra map evaluating a quadric
polynomial at `e_a` (`MvPolynomial.aeval` of the coordinate assignment,
`research/pin/mathlib-51e6992/Algebra_MvPolynomial_Eval.lean:593`). -/
noncomputable def quadPointEval (m : ℕ) (a : Fin (2 * m + 2)) :
    quadRing m →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (quadEvalAssign m a)

/-- The evaluation reads the variables off the assignment
(`MvPolynomial.aeval_X`, the pin `:611`). -/
theorem quadPointEval_X (m : ℕ) (a j : Fin (2 * m + 2)) :
    quadPointEval m a (X j) = quadEvalAssign m a j :=
  MvPolynomial.aeval_X (quadEvalAssign m a) j

/-- **THE PARITY KILL** — the quadric form dies at every coordinate point:
no form term `X_i * X_{2m+1-i}` can read `1` twice, because the antidiagonal
never pairs a variable with itself (`2a ≠ 2m+1`).  This is the honest
statement that `e_a` lies ON the quadric, for every `a`. -/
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

/-- The quadric ideal dies under the point evaluation (the form generates
the ideal and dies at `e_a` — the seeds' `quadIdeal_le_ker_quadSideProj`
pattern, `GSTQuadricSeeds.lean:205-216`). -/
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
(the seeds' `quadSideRetraction` descent pattern, `GSTQuadricSeeds.lean:220`). -/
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

/-! ## §1 THE KEPT-VARIABLE RECEIPT -/

/-- **THE KEPT-VARIABLE RECEIPT (the frozen statement, general side-family
form).**  A kept variable's image does not lie in the side ideal: the
ℂ-point `e_a` lies on the subvariety the killed variables cut out (every
killed `X_j` vanishes at it, `a ≠ j`), so the whole side ideal dies under
the descended evaluation — while `X_a` reads `1`.  THE ISOTROPY HYPOTHESIS
IS DROPPED: the seeds' retraction route
(`quadQuotientMap_X_not_mem_quadSideIdeal`, `GSTQuadricSeeds.lean:289`) needs
`QuadSideIsotropic` (the form must die under the side projection — false for
the truncation kept sets at the low weights, where the form RESTRICTS); the
evaluation route needs nothing, and so covers the anisotropic truncation
ideals — W6-H's route (i) input, at every side family. -/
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

/-- **THE TRUNCATION INSTANCE** — the kept-variable receipt at the truncation
kept sets: at weight `p`, a kept variable's image (index `< 2m+2-p`) does not
lie in the truncation ideal `J_p`.  This is THE receipt of the strike: the
input of the truncation point's existence (§2) and the strictness of each
tower step (§3). -/
theorem quadTruncKeptVariable_not_mem (m : ℕ) (p : ℕ) (a : Fin (2 * m + 2))
    (ha : quadTruncKept m p a) :
    quadQuotientMap m (X a) ∉ quadSideIdeal m (quadTruncKept m p) :=
  quadQuotientMap_X_not_mem_quadSideIdeal_eval m (quadTruncKept m p) ha

/-- **THE `p = 0` BOTTOM INSTANCE** — the variable images are NONZERO in the
quadric quotient: at the bottom of the tower the kept set is everything and
the side ideal is `⊥`, so the receipt reads `quadQuotientMap m (X a) ≠ 0` —
no variable is a multiple of the quadric form (the degree-one content of
the receipt, at the tower's base). -/
theorem quadQuotientMap_X_ne_zero (m : ℕ) (a : Fin (2 * m + 2)) :
    quadQuotientMap m (X a) ≠ 0 := by
  intro hzero
  exact quadTruncKeptVariable_not_mem m 0 a (quadTruncKept_zero m a)
    (by rw [hzero]; exact Submodule.zero_mem _)

/-! ## §2 The not-irrelevant receipts and the truncation point -/

/-- **THE NOT-IRRELEVANT RECEIPT (the `HomogeneousIdeal` shape)** — a side
ideal with a kept witness does not swallow the irrelevant ideal: the kept
variable's image is a degree-one element OF the irrelevant ideal
(`quadQuotientMap_X_mem_quadGrading_one`, `GSTQuadricSeeds.lean:301`) that is
absent from the side ideal (§1).  This is the exact `not_irrelevant_le` shape
the `ProjectiveSpectrum` constructor consumes (the seeds' `quadSidePoint`
argument block, `GSTQuadricSeeds.lean:330-343`). -/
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
gate 1's primality plus this module's not-irrelevant receipt.  W6-H's
`QuadricTruncationLattice` route (i), THE EXISTENCE HALF, delivered as a
constructor (the seeds' `quadSidePoint` twin, `GSTQuadricSeeds.lean:325`):
the kept witness `a` carries the not-irrelevance, the primality is a named
hypothesis (the keystone's business, never restated). -/
noncomputable def quadTruncPoint (m : ℕ) (p : ℕ)
    (hprime : (quadSideIdeal m (quadTruncKept m p)).IsPrime)
    (a : Fin (2 * m + 2)) (ha : quadTruncKept m p a) :
    quadricScheme m where
  asHomogeneousIdeal := quadSideHomogeneousIdeal m (quadTruncKept m p)
  isPrime := hprime
  not_irrelevant_le :=
    quadSideHomogeneousIdeal_not_irrelevant_le m (quadTruncKept m p) ha

/-- The truncation point's homogeneous ideal IS the truncation ideal
(the seeds' `quadSidePoint_asIdeal` twin, `GSTQuadricSeeds.lean:345-348`). -/
theorem quadTruncPoint_asIdeal (m : ℕ) (p : ℕ)
    (hprime : (quadSideIdeal m (quadTruncKept m p)).IsPrime)
    (a : Fin (2 * m + 2)) (ha : quadTruncKept m p a) :
    (quadTruncPoint m p hprime a ha).asHomogeneousIdeal.toIdeal =
      quadSideIdeal m (quadTruncKept m p) :=
  rfl

/-- **THE CHAIN'S BASE IS `⊥`** — the zeroth truncation ideal (everything
kept, nothing killed) is the zero ideal: the tower chain begins at `(0)`
exactly as the ledger reads it. -/
theorem quadTruncIdeal_zero_eq_bot (m : ℕ) :
    quadSideIdeal m (quadTruncKept m 0) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact absurd (quadTruncKept_zero m (j : Fin (2 * m + 2))) j.2

/-- The zeroth truncation ideal is below EVERY ideal (the empty-span
elimination; the input shape of the level-0 tower point's maximality, §4). -/
theorem quadTruncIdeal_zero_le (m : ℕ) (J : Ideal (quadQuotient m)) :
    quadSideIdeal m (quadTruncKept m 0) ≤ J := by
  rw [quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact absurd (quadTruncKept_zero m (j : Fin (2 * m + 2))) j.2

/-! ## §3 The tower chain strictness (the `⊊` of `(0) = J₀ ≤ J₁ ≤ …`) -/

/-- **THE STEP IS STRICT** — every cut adds a genuinely new generator: the
variable `X_{2m+1-k}` that the `(k+1)`-st cut kills is KEPT (hence absent,
by §1) at level `k`.  The strict steps of W6-H's route (ii), the
kept-variable receipts at each level. -/
theorem quadTruncIdeal_step_lt (m : ℕ) {k : ℕ} (hk : k ≤ 2 * m + 1) :
    quadSideIdeal m (quadTruncKept m k) < quadSideIdeal m (quadTruncKept m (k + 1)) := by
  have hd : quadTruncKept m k ⟨2 * m + 1 - k, by omega⟩ :=
    by show 2 * m + 1 - k < 2 * m + 2 - k; omega
  have hmem : quadQuotientMap m (X ⟨2 * m + 1 - k, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadTruncKept m (k + 1)) := by
    refine mem_quadSideIdeal m (quadTruncKept m (k + 1)) ?_
    show ¬ (2 * m + 1 - k < 2 * m + 2 - (k + 1))
    omega
  have hnotmem := quadTruncKeptVariable_not_mem m k ⟨2 * m + 1 - k, by omega⟩ hd
  refine lt_of_le_not_ge (quadTruncIdeal_mono m (Nat.le_succ k)) ?_
  intro hge
  exact hnotmem (hge hmem)

/-- **THE PAIRWISE STRICTNESS** — the tower is strictly increasing along the
whole meaningful range `q < p ≤ 2m+2`: the first variable the `p`-th cut
kills (`X_{2m+2-p}`) is kept at every level `q < p`. -/
theorem quadTruncIdeal_lt (m : ℕ) {q p : ℕ} (hqp : q < p) (hp : p ≤ 2 * m + 2) :
    quadSideIdeal m (quadTruncKept m q) < quadSideIdeal m (quadTruncKept m p) := by
  have hd : quadTruncKept m q ⟨2 * m + 2 - p, by omega⟩ :=
    by show 2 * m + 2 - p < 2 * m + 2 - q; omega
  have hmem : quadQuotientMap m (X ⟨2 * m + 2 - p, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadTruncKept m p) := by
    refine mem_quadSideIdeal m (quadTruncKept m p) ?_
    show ¬ (2 * m + 2 - p < 2 * m + 2 - p)
    omega
  have hnotmem := quadTruncKeptVariable_not_mem m q ⟨2 * m + 2 - p, by omega⟩ hd
  refine lt_of_le_not_ge (quadTruncIdeal_mono m hqp.le) ?_
  intro hge
  exact hnotmem (hge hmem)

/-! ## §4 The lower-bound scaffold (the gate-2 chain side, at the points) -/

/-- **THE QUADRIC'S ORDER BRIDGE** — the specialization order on the quadric
scheme's points is reverse inclusion of homogeneous ideals (the CI-green
`le_iff_ideal` of the finite-line module, `GSTFiniteLinePointAlgebra.lean:807-823`,
transposed verbatim: `finiteLineScheme M = Proj (lineGrading M)` becomes
`quadricScheme m = Proj (quadGrading m)`, and every ingredient of the proof —
`ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure`,
`vanishingIdeal_singleton`, `mem_zeroLocus`,
`specializes_iff_mem_closure` — is generic in the grading).  The generic
point is the TOP, the closed points the BOTTOM; coheight counts the strict
chains upward. -/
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
kept witness `X₀` (kept at every level `p ≤ 2m+1`), under gate 1. -/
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

/-- **THE TOWER CHAIN IS STRICT AT THE POINTS** — the level-`(k+1)` point is
strictly below the level-`k` point in the specialization order: the order
bridge turns the ideal strictness (§3) into the order strictness through the
points' own ideals (the corpus's `lineClosedPointAt_lt` pattern,
`GSTFiniteLinePointAlgebra.lean:1186`). -/
theorem quadTruncTowerPoint_lt (m : ℕ) (QP : QuadricTruncationPrimality m)
    {k : ℕ} (hk : k + 1 < m) :
    quadTruncTowerPoint m QP (k + 1) hk <
      quadTruncTowerPoint m QP k (Nat.lt_of_succ_lt hk) := by
  have hd : quadTruncKept m k ⟨2 * m + 1 - k, by omega⟩ :=
    by show 2 * m + 1 - k < 2 * m + 2 - k; omega
  have hmem : quadQuotientMap m (X ⟨2 * m + 1 - k, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadTruncKept m (k + 1)) := by
    refine mem_quadSideIdeal m (quadTruncKept m (k + 1)) ?_
    show ¬ (2 * m + 1 - k < 2 * m + 2 - (k + 1))
    omega
  have hnotmem := quadTruncKeptVariable_not_mem m k ⟨2 * m + 1 - k, by omega⟩ hd
  have hne : ¬ (quadTruncTowerPoint m QP k (Nat.lt_of_succ_lt hk) ≤
      quadTruncTowerPoint m QP (k + 1) hk) := by
    intro hbad
    have hge : quadSideIdeal m (quadTruncKept m (k + 1)) ≤
        quadSideIdeal m (quadTruncKept m k) :=
      (quadricScheme_le_iff_ideal m _ _).mp hbad
    exact hnotmem (hge hmem)
  refine lt_of_le_not_ge ?_ hne
  exact (quadricScheme_le_iff_ideal m _ _).mpr
    (quadTruncIdeal_mono m (Nat.le_succ k))

/-- **THE LEVEL-ZERO TOWER POINT IS THE TOP** — its ideal is `⊥` (§2), so
every point of the quadric scheme is below it: it is the generic point of
the whole quadric, `coheight = 0` (the corpus's `lineGenericPoint_coheight`
twin, `GSTFiniteLinePointAlgebra.lean:937-941`). -/
theorem quadTruncTowerPoint_isMax (m : ℕ) (QP : QuadricTruncationPrimality m)
    (hm : 0 < m) :
    IsMax (quadTruncTowerPoint m QP 0 hm) := by
  intro y _
  exact (quadricScheme_le_iff_ideal m y (quadTruncTowerPoint m QP 0 hm)).mpr
    (quadTruncIdeal_zero_le m y.asHomogeneousIdeal.toIdeal)

/-- **THE COHEIGHT LOWER BOUND** — the strict point chain
`x_p < x_{p-1} < … < x₀` (each step §4-strict) with the level-0 point the
top (`coheight = 0`) gives `(p : ℕ∞) ≤ coheight x_p`, by induction on the
strict chain: the corpus's own `lineClosedPointAt_coheight` route
(`Order.coheight_add_one_le`,
`research/pin/mathlib-51e6992/Order_KrullDimension.lean:306`, consumed at
`GSTFiniteLinePointAlgebra.lean:1212`), iterated `p` times.  THIS IS THE
LOWER-BOUND HALF OF GATE 2 (W6-H's route (ii)), delivered. -/
theorem quadTruncTowerPoint_coheight_ge (m : ℕ) (QP : QuadricTruncationPrimality m)
    {p : ℕ} (hp : p < m) :
    (p : ℕ∞) ≤ Order.coheight (quadTruncTowerPoint m QP p hp) := by
  have key : ∀ k : ℕ, ∀ (hk : k ≤ p), (k : ℕ∞) ≤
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
        have hprev := ih (Nat.le_of_succ_le hk)
        have hlt : quadTruncTowerPoint m QP (k + 1) (by omega) <
            quadTruncTowerPoint m QP k (by omega) :=
          quadTruncTowerPoint_lt m QP (by omega)
        have hone := Order.coheight_add_one_le hlt
        rw [Nat.cast_succ]
        exact (add_le_add_left hprev 1).trans hone
  exact key p (Nat.le_refl p)

/-- **THE UPPER BOUND ALONE DISCHARGES GATE 2** — the packaging receipt for
the chain war's successor: with this module's point constructor (route (i)),
not-irrelevance (route (i)), and coheight lower bound (route (ii), the
strict tower chain), the truncation lattice gate
(`QuadricTruncationLattice m`, `GSTQuadricTruncationZ.lean:213`) reduces to
the UPPER bound `coheight x_p ≤ p` alone (the strict-chain transport through
the quotient's grading, the polynomial coheight bound — the G5 upper-bound
templates).  One application, zero new proof content below the bound. -/
theorem quadricTruncationLattice_of_coheight_le (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hup : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞)) :
    QuadricTruncationLattice m := by
  intro p hp
  refine ⟨quadTruncTowerPoint m QP p hp, quadTruncTowerPoint_asIdeal m QP p hp, ?_⟩
  apply enat_sandwich
  · exact hup p hp
  · exact quadTruncTowerPoint_coheight_ge m QP hp

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) the `show`-bridges at the `Fin` coercions (§0's `h1`/`h2` value
  ascriptions, §1's `show … = 0` unfold of `quadEvalAssign`): the corpus's
  own Fin-coercion idiom (`GSTQuadricSeeds.lean:351-359`); fallback
  `change … at …`, or `Fin.val_inj`-side steps.
* (P2) `unfold quadEvalAssign` before the `if`-rewrites (§1): if the unfold
  leaves a `(quadEvalAssign m a ↑j)`-spelling, close the generator case with
  `simp only [quadEvalAssign]` and `omega` for the `¬(↑j = a)` side (the
  `j.2 (by rw [hja]; exact ha)` term is direction-robust: fallback
  `fun hja => j.2 (hja ▸ ha)`).
* (P3) `quadricScheme_le_iff_ideal` (§4): the verbatim transpose of the
  CI-green `le_iff_ideal` — the one defeq load is the `Proj`-carrier
  (`quadricScheme m`'s points against `ProjectiveSpectrum (quadGrading m)`),
  the twin's own load; fallback: spell the `key` lemma's closure over the
  Scheme's underlying set type.
* (P4) the ENat arithmetic of §4's induction (`Nat.cast_succ`,
  `add_le_add_right`): fallback `gcongr`/`exact_mod_cast` (the corpus's
  `quadric_carriers_positive_dimensional` route,
  `GSTQuadricCarrierGrowth.lean:373-378`).
* (P5) `quadTruncTowerPoint_asIdeal`/`quadTruncPoint_asIdeal` are `rfl`
  (the seeds' `quadSidePoint_asIdeal` precedent, `:345-348`); if the
  two-def delta (`quadTruncTowerPoint` through `quadTruncPoint`) fights
  `rfl`, close with `exact quadTruncPoint_asIdeal m p (QP p hp) _ _`.
* (P6) the defeq-ascriptions of §4 (`(quadricScheme_le_iff_ideal m _ _).mp hbad`
  read at the truncation-ideal spelling): the points' asIdeal receipts are
  `rfl`, so `exact` closes at default transparency; fallback: rewrite the
  goal with the receipts first (`rw [quadTruncTowerPoint_asIdeal]`).
* (P7) THE SEQUENCING LAW: this module imports `GSTQuadricTruncationZ`
  (registered at `7dc47c2`, in the current roots list) — its CI verdict is
  downstream of that module's cone (and, through it, W4-C's).  Legal as a
  spine-lib ROOT; NEVER add this module to an ACTIVE/DIAGNOSTICS lane entry. -/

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
#check quadQuotientMap_X_ne_zero
#check quadSideHomogeneousIdeal_not_irrelevant_le
#check quadTruncPoint
#check quadTruncPoint_asIdeal
#check quadTruncIdeal_zero_eq_bot
#check quadTruncIdeal_zero_le
#check quadTruncIdeal_step_lt
#check quadTruncIdeal_lt
#check quadricScheme_le_iff_ideal
#check quadTruncTowerPoint
#check quadTruncTowerPoint_asIdeal
#check quadTruncTowerPoint_lt
#check quadTruncTowerPoint_isMax
#check quadTruncTowerPoint_coheight_ge
#check quadricTruncationLattice_of_coheight_le
#check quadTruncKept
#check quadTruncIdeal_mono
#check quadSideIdeal
#check quadSideHomogeneousIdeal
#check quadSidePoint
#check QuadricTruncationPrimality
#check QuadricTruncationLattice

#print axioms quadPointEval_quadricForm
#print axioms quadQuotientMap_X_not_mem_quadSideIdeal_eval
#print axioms quadTruncKeptVariable_not_mem
#print axioms quadQuotientMap_X_ne_zero
#print axioms quadSideHomogeneousIdeal_not_irrelevant_le
#print axioms quadTruncIdeal_zero_eq_bot
#print axioms quadTruncIdeal_step_lt
#print axioms quadTruncIdeal_lt
#print axioms quadricScheme_le_iff_ideal
#print axioms quadTruncTowerPoint_lt
#print axioms quadTruncTowerPoint_isMax
#print axioms quadTruncTowerPoint_coheight_ge
#print axioms quadricTruncationLattice_of_coheight_le

end GSTQuadricKeptVariable

end -- noncomputable section
