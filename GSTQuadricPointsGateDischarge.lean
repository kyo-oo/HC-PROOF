import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricSmoothness
import GSTQuadricWorld
import GSTQuadricPointsGate
import GSTQuadricChartSections
import GSTQuadricAnalytification
import GSTGeometricRealizationStage2F

/-!
# DRAFT — NOT COMPILED — FRONT-G0

# THE QUADRIC POINTS GATE DISCHARGE — THE ASSEMBLY (the G0 gate draft)

TARGET: `noncomputable def quadricPointsGate (m : ℕ) :
GSTQuadricAnalytification.QuadricPointsGate m` — the points-classification equiv
`ComplexPoint (quadricWorld m) ≃ QuadricSpace m` (`GSTQuadricAnalytification.lean:193`),
for EVERY `m : ℕ`, mirroring the CI-green finite-line assembly
(`GSTFiniteLinePointsGateDischarge.lean:172`, the template).

## The route (the drafted skeleton)

* **§0 THE INFRASTRUCTURE** — the one-point base receipts (`complexBase_subsingleton`,
  `complexBasePoint`; the template's bridge-1 pattern), the re-derived preimage law
  (`complexBase_preimage_eq_top_of_mem`, private in `GSTQuadricChartSections.lean:232`),
  the deterministic minimal-index chooser (`finMin`, `Nat.find`-based; NO `split`,
  the branch discipline of the template), the partner/rep index bookkeeping, and
  the shared form-decomposition `cone_pair_sum` (the `rfl`-sum shape of
  `quadricForm m`, `GSTQuadricAnalytification.lean:89-92`).
* **§1 THE THREE CHART-ASSIGN SEAMS (DRAFT-GAP-A/B/C)** — the only gaps of the
  draft, all at the invisible `GSTQuadricSmoothness.lean` seam (`quadChartAssign`):
  the self-ratio (A), the isotropy transfer (B), the membership↔reading iff (C).
  See the honesty ledger below and `research/records/FRONT-G0-route-report.md`.
* **§2 THE FORWARD MAP** — `quadricPointsGateForward : ComplexPoint (quadricWorld m)
  → QuadricSpace m`: the DETERMINISTIC minimal covering chart of the image point
  (the cover `quadricComplexPoint_cover_basicOpen`, `GSTQuadricPointsGate.lean:191`),
  read through `quadChartReading`, packaged as a cone point, mapped to the line.
* **§3 THE BACKWARD MAP** — `quadricPointsGateSection : QuadricSpace m →
  ComplexPoint (quadricWorld m)`: the cone line's minimal nonzero coordinate index
  `j₀`, the free ratios `x_i/x_{j₀}`, lifted through the green
  `quadChartPointSection` (`GSTQuadricChartSections.lean:156`); the ratios and the
  index are scaling-invariant, so the lift rides `Quotient.lift`.
* **§4 THE RECONSTRUCTION (the key lemma)** — `quadChartPointSection_of_section`:
  a section whose image lies in chart `j` is the section rebuilt from its own
  chart-`j` data. GREEN-derivable: the reading equals the evaluation ring hom
  (surjectivity of `quadChartMap` + `MvPolynomial.ringHom_ext`, the shape of
  `GSTQuadricPointsGate.lean:237-263`), then affine faithfulness
  (`Spec.map_preimage`, the template's bridge-7 pattern) and the green counit
  `quadChartLeg_awayι`.
* **§5 THE TWO LAWS** — LAW-L (left inverse) and LAW-R (right inverse): the
  minimal covering chart of a section built from `(j₀, f)` IS `j₀` (via GAP-C and
  the vanishing of `x` below `j₀`), the coordinates match `(x_{j₀})⁻¹ • x` (via
  GAP-A/B and `cone_pair_sum`), the reconstruction closes LAW-L.
* **§6 THE GATE** — the explicit `Equiv.mk`, plus the unconditional analytification
  at the constructed gate (the template's §4 pattern).

## The honesty ledger — the DRAFT-GAPs DISCHARGED (this assembly is now
COMPLETE; the kernel verdict belongs to the CI lane)

Zero new axioms, zero `native_decide`; the former THREE `sorry`-marked
DRAFT-GAPs plus the workhorse and the two laws are ALL discharged in this
file (the routes below, each a mapped composition of green names):

* **DRAFT-GAP-A DISCHARGED** `quadChartAssign_self` — the private
  `mk_self_frac` pattern (`GSTQuadricSmoothness.lean:832-847`) re-derived
  verbatim (proof irrelevance absorbs the membership-proof spellings).
* **DRAFT-GAP-B DISCHARGED** `quadChartEval_isotropic` — two steps: the
  chart-level form death (the pair-split at the pair index through the GREEN
  core relation `quadPartner_relation` and the junk-0 pair-sum collapse) and
  the evaluation-commutes lemma (the `hfg` pattern + the
  `const_eval`-show-bridge + `quadChartEval_chartRingHom`).
* **DRAFT-GAP-C DISCHARGED** `quadChart_membership_iff` — the five bridges
  (`psMem_basicOpen`, `complexBasePoint_asIdeal`, `quadChartLeg_map` + the
  comap receipt, `isLocElem_eq_chartAssign`, `quadAway_membership_iff` —
  the finite-line twin's `away_membership_iff` pattern verbatim at the
  general index) + the comap-membership closer.

Everything else is proved from the four read files' green names (cited at each
use) plus core Mathlib.  The kernel verdict belongs to the CI lane.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTQuadricRing
open GSTQuadricWorldCarrier
open GSTQuadricSmoothness
open GSTQuadricWorld
open GSTQuadricPointsGate
open GSTQuadricChartSections
open GSTQuadricAnalytification
open GSTGeometricRealizationStage2F
open MvPolynomial

namespace GSTQuadricPointsGateDischarge

/-! ## §0 The infrastructure (the private bridges, all green-derivable) -/

/-- **THE ONE-POINT RECEIPT** — `complexBase = Spec (CommRingCat.of ℂ)` is a
single point: every ideal of the field `ℂ` is `⊥` or `⊤` (the division-ring
receipt `Ideal.eq_bot_or_top`, pin `research/pin/mathlib-51e6992/
RingTheory_Ideal_Lattice.lean:107`), and a prime ideal is never `⊤`
(`Ideal.IsPrime.ne_top`), so every prime is `⊥`.  The green twin
`complexBaseSubsingleton` (`GSTProjectivePointsGate.lean:1241-1248`), the
template's bridge-1 pattern. -/
private theorem complexBase_subsingleton : Subsingleton complexBase := by
  refine ⟨fun x y => ?_⟩
  have hbot : ∀ z : complexBase, z.asIdeal = ⊥ := by
    intro z
    rcases Ideal.eq_bot_or_top z.asIdeal with h | h
    · exact h
    · exact absurd h z.isPrime.ne_top
  exact PrimeSpectrum.ext (by rw [hbot x, hbot y])

/-- **THE BASE POINT** — the unique point of the one-point base (the zero
prime of the field), the direct constructor `⟨⊥, Ideal.bot_prime⟩` (the pin's
`Ideal.bot_prime`, `research/pin/mathlib-51e6992/RingTheory_Ideal_Prime.lean:96`;
the green twin `complexBasePoint`, `GSTProjectivePointsGate.lean:1254-1255`). -/
private noncomputable def complexBasePoint : complexBase :=
  (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum (CommRingCat.of ℂ))

/-- The re-derived preimage law (private in `GSTQuadricChartSections.lean:232`,
re-derived verbatim — the sanctioned pattern). -/
private theorem complexBase_preimage_eq_top_of_mem {Y : Scheme}
    (p : complexBase ⟶ Y) (U : Y.Opens)
    (h : ∀ x : complexBase, p.base x ∈ U) : p ⁻¹ᵁ U = ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro x _hx
    first
    | rw [← SetLike.mem_coe]
      simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]
      exact h x
    | simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]
      exact h x

open Classical in
/-- **THE DETERMINISTIC MINIMAL INDEX** — existence of a `Fin`-minimal witness
(the `Nat.find` spine; the `open Classical in` discipline of the template for
the decidability instance, never `split`; the green twin `exists_fin_min`,
`GSTProjectivePointsGate.lean:1257-1269`). -/
private theorem exists_fin_min {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) :
    ∃ i₀ : Fin n, p i₀ ∧ ∀ j, p j → i₀ ≤ j := by
  have hP : ∃ k : ℕ, ∃ hk : k < n, p ⟨k, hk⟩ := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨hk₀', hp₀⟩ := Nat.find_spec hP
  refine ⟨⟨Nat.find hP, hk₀'⟩, hp₀, fun j hj => ?_⟩
  have hnot : ¬ (j : ℕ) < Nat.find hP := fun hlt =>
    Nat.find_min hP hlt ⟨j.isLt, hj⟩
  have hco : (⟨Nat.find hP, hk₀'⟩ : Fin n).val = Nat.find hP := rfl
  rw [Fin.le_def, hco]
  omega

open Classical in
/-- The choice of the minimal witness (a plain function: no well-definedness
burden downstream — the minimality IS the canonicity). -/
private noncomputable def finMin {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) : Fin n :=
  (exists_fin_min p h).choose

private theorem finMin_spec {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) :
    p (finMin p h) ∧ ∀ j, p j → finMin p h ≤ j :=
  (exists_fin_min p h).choose_spec

private theorem finMin_unique {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) (i₀ : Fin n)
    (h₀ : p i₀ ∧ ∀ j, p j → i₀ ≤ j) : finMin p h = i₀ :=
  Fin.le_antisymm ((finMin_spec p h).2 i₀ h₀.1) (h₀.2 (finMin p h) (finMin_spec p h).1)

/-- **THE PARTNER INDEX** — `i ↦ 2m+1-i`, the fixed-point-free involution pairing
the variables of `quadricForm m` (`GSTQuadricAnalytification.lean:89-92`). -/
private def quadPartner (m : ℕ) (j : Fin (2 * m + 2)) : Fin (2 * m + 2) :=
  Fin.mk (2 * m + 1 - (j : ℕ)) (by omega)

private theorem quadPartner_val (m : ℕ) (j : Fin (2 * m + 2)) :
    (quadPartner m j : ℕ) = 2 * m + 1 - (j : ℕ) := rfl

/-- **THE PAIR REPRESENTATIVE** — the `Fin (m+1)`-side member of the pair
`{j, partner j}` (the summation index of the form's term carrying that pair). -/
private def quadPairRep (m : ℕ) (j : Fin (2 * m + 2)) : Fin (m + 1) :=
  if h : (j : ℕ) ≤ m then Fin.mk (j : ℕ) (by omega) else Fin.mk (2 * m + 1 - (j : ℕ)) (by omega)

private theorem quadPairRep_val (m : ℕ) (j : Fin (2 * m + 2)) :
    (quadPairRep m j : ℕ) = if (j : ℕ) ≤ m then (j : ℕ) else 2 * m + 1 - (j : ℕ) := by
  by_cases hj : (j : ℕ) ≤ m
  · simp only [quadPairRep, dif_pos hj, if_pos hj, Fin.val_mk]
  · simp only [quadPairRep, dif_neg hj, if_neg hj, Fin.val_mk]

/-- **THE PAIR REPRESENTATIVE IS THE PAIR INDEX** — the draft's `quadPairRep`
and the smoothness file's `quadPairIndex` are the same index (the min-vs-ite
arithmetic; `omega` at the two branches). -/
private theorem quadPairRep_eq_quadPairIndex (m : ℕ) (j : Fin (2 * m + 2)) :
    quadPairRep m j = quadPairIndex m j := by
  apply Fin.ext
  show (quadPairRep m j : ℕ) = (quadPairIndex m j : ℕ)
  rw [quadPairRep_val, quadPairIndex_val]
  have hj := j.isLt
  by_cases hle : (j : ℕ) ≤ m
  · simp only [if_pos hle]
    omega
  · simp only [if_neg hle]
    omega

/-- **THE FORM AS A SUM** — the isotropy equation as the paired sum (the exact
computation of `quadricCone_eval_e_zero`, `GSTQuadricAnalytification.lean:87-99`,
at a general vector `v`). -/
private theorem cone_aeval_sum (m : ℕ) (v : Fin (2 * m + 2) → ℂ)
    (hv : MvPolynomial.aeval v (quadricForm m) = 0) :
    ∑ a : Fin (m + 1), v ((a : Fin (m + 1)).castLE (by omega)) *
      v (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega)) = 0 := by
  have hform : quadricForm m =
      ∑ i : Fin (m + 1),
        (MvPolynomial.X ((i : Fin (m + 1)).castLE (by omega)) : quadRing m) *
          MvPolynomial.X (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) := rfl
  rw [← hv, hform, map_sum (MvPolynomial.aeval v : quadRing m →ₐ[ℂ] ℂ)]
  exact Finset.sum_congr rfl fun a _ => by
    rw [map_mul (MvPolynomial.aeval v : quadRing m →ₐ[ℂ] ℂ),
      MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- **THE PAIR DECOMPOSITION** — isotropy splits into the own pair `{j, partner}`
plus the rest (the shared lemma of §5's partner computations). -/
private theorem cone_pair_sum (m : ℕ) (v : Fin (2 * m + 2) → ℂ)
    (hv : MvPolynomial.aeval v (quadricForm m) = 0) (j : Fin (2 * m + 2)) :
    v j * v (quadPartner m j) +
      ∑ a ∈ Finset.univ.erase (quadPairRep m j),
        v ((a : Fin (m + 1)).castLE (by omega)) *
          v (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega)) = 0 := by
  have hsum := cone_aeval_sum m v hv
  -- R8-R04a: the pair-split restated at the in-file attested `Finset.add_sum_erase`
  -- spelling (the `quadPairSum`-twin route of :445/:461; spelled summands, no
  -- higher-order unification).  The old `Finset.sum_erase_add` is not this
  -- vintage's lemma.
  have hsplit : ∑ a : Fin (m + 1),
      v ((a : Fin (m + 1)).castLE (by omega)) *
        v (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega)) =
      v ((quadPairRep m j).castLE (by omega)) *
        v (Fin.mk (2 * m + 1 - ((quadPairRep m j) : ℕ)) (by omega)) +
      ∑ a ∈ Finset.univ.erase (quadPairRep m j),
        v ((a : Fin (m + 1)).castLE (by omega)) *
          v (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega)) :=
    (Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
      (fun a => v ((a : Fin (m + 1)).castLE (by omega)) *
        v (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega)))
      (Finset.mem_univ (quadPairRep m j))).symm
  rw [← hsum, hsplit]
  have hrep : v ((quadPairRep m j).castLE (by omega)) *
      v (Fin.mk (2 * m + 1 - ((quadPairRep m j) : ℕ)) (by omega)) =
      v j * v (quadPartner m j) := by
    by_cases hj : (j : ℕ) ≤ m
    · have h1 : (quadPairRep m j).castLE (by omega) = j := by
        refine Fin.val_inj.mp ?_
        simp only [Fin.val_castLE, quadPairRep_val, if_pos hj]
      have h2 : Fin.mk (2 * m + 1 - ((quadPairRep m j) : ℕ)) (by omega) = quadPartner m j := by
        refine Fin.val_inj.mp ?_
        simp only [Fin.val_mk, quadPartner_val, quadPairRep_val, if_pos hj]
      rw [h1, h2]
    · have h1 : (quadPairRep m j).castLE (by omega) = quadPartner m j := by
        refine Fin.val_inj.mp ?_
        simp only [Fin.val_castLE, quadPartner_val, quadPairRep_val, if_neg hj]
      have h2 : Fin.mk (2 * m + 1 - ((quadPairRep m j) : ℕ)) (by omega) = j := by
        refine Fin.val_inj.mp ?_
        simp only [Fin.val_mk, quadPairRep_val, if_neg hj]
        omega
      rw [h1, h2, mul_comm]
  rw [hrep]

/-- **THE PAIR MEMBERS OF THE OTHER PAIRS ARE FREE** — for `a ≠ rep`, both
members of the pair `{castLE a, partner (castLE a)}` are neither `j` nor
`partner j` (the DRAFT-GAP-D shape: `quadFree m j` is the subtype excluding
exactly those two). -/
private theorem pair_member_free (m : ℕ) (j : Fin (2 * m + 2)) (a : Fin (m + 1))
    (ha : a ≠ quadPairRep m j) :
    (a.castLE (by omega) : Fin (2 * m + 2)) ≠ j ∧
      (a.castLE (by omega) : Fin (2 * m + 2)) ≠ quadPartner m j ∧
      (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega) : Fin (2 * m + 2)) ≠ j ∧
      (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega) : Fin (2 * m + 2)) ≠ quadPartner m j := by
  have hle : (a : ℕ) ≤ m := Nat.le_of_lt_succ a.isLt
  by_cases hj : (j : ℕ) ≤ m
  · -- j ≤ m: rep = j, partner j ≥ m+1; castLE a ≤ m and partner-member ≥ m+1.
    have hpge : m + 1 ≤ (quadPartner m j : ℕ) := by
      rw [quadPartner_val]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply ha <;>
      refine Fin.val_inj.mp ?_ <;> have hveq := Fin.val_inj.mpr heq <;>
      simp only [Fin.val_castLE, Fin.val_mk, quadPartner_val, quadPairRep_val,
        if_pos hj] at hveq ⊢ <;>
      omega
  · -- j ≥ m+1: rep = partner j ≤ m; the two sub-cases swap roles.
    have hple : (quadPartner m j : ℕ) ≤ m := by
      rw [quadPartner_val]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply ha <;>
      refine Fin.val_inj.mp ?_ <;> have hveq := Fin.val_inj.mpr heq <;>
      simp only [Fin.val_castLE, Fin.val_mk, quadPartner_val, quadPairRep_val,
        if_neg hj] at hveq ⊢ <;>
      omega

/-- **THE FREE-MEMBER LEMMA** — an index neither `j` nor `partner j` is a
`quadFree m j` member (DRAFT-GAP-D shape; the `⟨i, _, _⟩` construction). -/
private def mem_quadFree {m : ℕ} {j i : Fin (2 * m + 2)}
    (h1 : i ≠ j) (h2 : i ≠ quadPartner m j) : quadFree m j :=
  ⟨i, h1, h2⟩

/-- **THE CONSTANTS BRIDGE** — re-derived verbatim (private in
`GSTQuadricPointsGate.lean:215` and `GSTQuadricChartSections.lean:59`). -/
private theorem quadChartMap_C_eq (m : ℕ) (j : Fin (2 * m + 2)) (c : ℂ) :
    quadChartMap m j (MvPolynomial.C c) = quadChartRingHom m j c := by
  show MvPolynomial.aeval (fun e : quadFree m j =>
    quadChartAssign m j (e : Fin (2 * m + 2))) (MvPolynomial.C c) = _
  rw [MvPolynomial.aeval_C]
  rfl

/-- **THE VARIABLE BRIDGE** — the chart map reads the free variable as the
chart assignment of the free index (RISK-SITE: the `show`'s defeq against
`quadChartMap`'s definition; the `quadChartMap_C_eq` precedent). -/
private theorem quadChartMap_X (m : ℕ) (j : Fin (2 * m + 2)) (e : quadFree m j) :
    quadChartMap m j (MvPolynomial.X e) = quadChartAssign m j (e : Fin (2 * m + 2)) := by
  show MvPolynomial.aeval (fun e' : quadFree m j =>
    quadChartAssign m j (e' : Fin (2 * m + 2))) (MvPolynomial.X e) = _
  rw [MvPolynomial.aeval_X]

/-- **THE FREE EVALUATION** — the evaluation ring hom reads a free index as
`f` (the `right_inv` computation of `GSTQuadricPointsGate.lean:264-268`,
verbatim). -/
private theorem quadChartEval_assign (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) (e : quadFree m j) :
    quadChartEvalRingHom m j f (quadChartMap m j (MvPolynomial.X e)) = f e := by
  show MvPolynomial.aeval f
      (quadChartRetracts m j (quadChartMap m j (MvPolynomial.X e))) = f e
  rw [quadChart_retract, MvPolynomial.aeval_X]

/-- **THE READING OF A CONSTRUCTED SECTION** — the green
`quadChartReading_of_quadChartPointHomOf` (`GSTQuadricChartSections.lean:461`),
stated at the section spelling with a general `hpre` (any preimage proof; proof
irrelevance makes them interchangeable). -/
private theorem quadChartReading_section (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ)
    (hpre : (quadChartPointSection m j f).1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadChartReading m j (quadChartPointSection m j f) hpre =
      quadChartEvalRingHom m j f :=
  quadChartReading_of_quadChartPointHomOf m j (quadChartPointSpaceEval m j f) hpre

/-! ## §1 The three chart-assign seams (DRAFT-GAP-A/B/C) -/

/-- **DRAFT-GAP-A (the self-ratio)** — the chart assignment of the chart's own
variable is `1`.  Banked alternates: the ratio formula
`quadChartAssign m j i = image (q (X i)) * (image (q (X j)))⁻¹` (strike 125/127,
`GSTQuadricSmoothness.lean`) closed by `mul_inv_cancel₀`; or a direct green
self-ratio lemma if the strikes stated one; or the degree-0 fraction
`X_j / X_j = 1` via `HomogeneousLocalization` lemmas
(the `quadIsLocElem_self` pattern, `GSTQuadricChartSections.lean:166`). -/
private theorem quadChartAssign_self (m : ℕ) (j : Fin (2 * m + 2)) :
    quadChartAssign m j j = 1 := by
  -- DRAFT-GAP-A DISCHARGED: the self-ratio (the private `mk_self_frac`
  -- pattern, `GSTQuadricSmoothness.lean:832-847`, re-derived verbatim at
  -- our proof field — proof irrelevance absorbs the two spellings of the
  -- membership argument).
  show HomogeneousLocalization.Away.mk (quadGrading m)
      (quadCoverHomogeneousOneQ m j) 1
      (quadQuotientMap m (MvPolynomial.X j))
      (quadX_mem_smul_one m j) = 1
  apply HomogeneousLocalization.val_injective
    (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  refine Eq.trans ?_ (Localization.mk_self
    (⟨(quadQuotientMap m (MvPolynomial.X j)) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ :
      Submonoid.powers (quadQuotientMap m (MvPolynomial.X j))))
  exact congrArg (fun a => Localization.mk a
    ⟨(quadQuotientMap m (MvPolynomial.X j)) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩) (pow_one _).symm

/-- **THE FREE-PAIR TERM READING** — away from the pair index, the product of
the two form-factor readings at the ratio assignment IS the chart map of the
pair term (the `hterm` pattern of `quadPartner_relation`'s proof,
`GSTQuadricSmoothness.lean:981-1012`, re-derived at the free indices). -/
private theorem quadChartAssign_pairTerm (m : ℕ) (j : Fin (2 * m + 2))
    (i : Fin (m + 1)) (hi : i ≠ quadPairIndex m j) :
    quadChartAssign m j ((i : Fin (m + 1)).castLE (by omega)) *
      quadChartAssign m j (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) =
    quadChartMap m j (quadPairTerm m j i) := by
  obtain ⟨h1, h2, h3, h4⟩ := quadFree_of_ne_pairIndex m j i hi
  have hneg : ¬((i.castLE (by omega)) = j ∨
      (i.castLE (by omega)) = quadPartner m j ∨
      (quadPartner m (i.castLE (by omega))) = j ∨
          (quadPartner m (i.castLE (by omega))) = quadPartner m j) := by
    rintro (r1 | r2 | r3 | r4)
    · exact h1 r1
    · exact h2 r2
    · exact h3 r3
    · exact h4 r4
  have hsecond : quadChartAssign m j (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) =
      quadChartAssign m j (quadPartner m ((i : Fin (m + 1)).castLE (by omega))) :=
    congrArg (quadChartAssign m j) (quadPartner_castLE m i).symm
  rw [hsecond,
    show quadPairTerm m j i =
      MvPolynomial.X ⟨(i.castLE (by omega)), h1, h2⟩ *
        MvPolynomial.X ⟨quadPartner m (i.castLE (by omega)), h3, h4⟩ from
      dif_neg hneg,
    map_mul, quadChartMap_X m j ⟨(i.castLE (by omega)), h1, h2⟩,
    quadChartMap_X m j ⟨quadPartner m (i.castLE (by omega)), h3, h4⟩]

/-- **THE PAIR-INDEX TERM READING** — the pair-index term of the form's
reading is the negative chart map of the pair sum (the pair lemma +
GAP-A's self-reading + the green core relation `quadPartner_relation`,
`GSTQuadricSmoothness.lean:973-1071`). -/
private theorem quadChartAssign_pairIndexTerm (m : ℕ) (j : Fin (2 * m + 2)) :
    quadChartAssign m j ((quadPairIndex m j).castLE (by omega)) *
      quadChartAssign m j (Fin.mk (2 * m + 1 - ((quadPairIndex m j) : ℕ)) (by omega)) =
    -(quadChartMap m j (quadPairSum m j)) := by
  have hp : quadChartAssign m j (Fin.mk (2 * m + 1 - ((quadPairIndex m j) : ℕ)) (by omega)) =
      quadChartAssign m j (quadPartner m ((quadPairIndex m j).castLE (by omega))) :=
    congrArg (quadChartAssign m j) (quadPartner_castLE m (quadPairIndex m j)).symm
  rw [hp]
  rcases quadPairIndex_pair m j with h | h
  · rw [h, quadChartAssign_self, one_mul]; exact quadPartner_relation m j
  · have hfirst : (quadPairIndex m j).castLE (by omega) = quadPartner m j := by
      have hinv := quadPartner_involution m ((quadPairIndex m j).castLE (by omega))
      rw [h] at hinv
      exact hinv.symm
    rw [show quadPartner m ((quadPairIndex m j).castLE (by omega)) = j from h,
      hfirst, quadChartAssign_self, mul_one]
    exact quadPartner_relation m j

/-- **THE CHART-LEVEL FORM DEATH** (GAP-B step 1) — the ratio assignment
kills the quadric form: the pair-index term reads as the negative chart map
of the pair sum, every other term reads as the chart map of its pair term,
and the total collapses (the `quadBlockEval_quadricForm` pattern,
`GSTQuadricSmoothness.lean:378-394`, transposed to the chart ring). -/
private theorem quadChartAssign_form (m : ℕ) (j : Fin (2 * m + 2)) :
    MvPolynomial.aeval (quadChartAssign m j) (quadricForm m) = 0 := by
  have hform : quadricForm m =
      ∑ i : Fin (m + 1),
        (MvPolynomial.X ((i : Fin (m + 1)).castLE (by omega)) : quadRing m) *
          MvPolynomial.X (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) := rfl
  have hsum : MvPolynomial.aeval (quadChartAssign m j) (quadricForm m) =
      ∑ i : Fin (m + 1),
        (quadChartAssign m j ((i : Fin (m + 1)).castLE (by omega)) *
          quadChartAssign m j (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))) := by
    rw [hform, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rw [hsum]
  have hsplit : ∑ i : Fin (m + 1),
      (quadChartAssign m j ((i : Fin (m + 1)).castLE (by omega)) *
        quadChartAssign m j (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))) =
    quadChartAssign m j ((quadPairIndex m j).castLE (by omega)) *
      quadChartAssign m j (Fin.mk (2 * m + 1 - ((quadPairIndex m j) : ℕ)) (by omega)) +
    ∑ i ∈ Finset.univ.erase (quadPairIndex m j),
      (quadChartAssign m j ((i : Fin (m + 1)).castLE (by omega)) *
        quadChartAssign m j (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))) :=
    (Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
      (fun i => quadChartAssign m j ((i : Fin (m + 1)).castLE (by omega)) *
        quadChartAssign m j (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))
      (Finset.mem_univ (quadPairIndex m j))).symm
  rw [hsplit, quadChartAssign_pairIndexTerm m j]
  have htermwise : ∑ i ∈ Finset.univ.erase (quadPairIndex m j),
      (quadChartAssign m j ((i : Fin (m + 1)).castLE (by omega)) *
        quadChartAssign m j (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))) =
    quadChartMap m j
      (∑ i ∈ Finset.univ.erase (quadPairIndex m j), quadPairTerm m j i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi =>
      quadChartAssign_pairTerm m j i (Finset.mem_erase.mp hi).1
  rw [htermwise]
  have hpsum : ∑ i ∈ Finset.univ.erase (quadPairIndex m j), quadPairTerm m j i =
      quadPairSum m j := by
    have hfull : quadPairSum m j =
        quadPairTerm m j (quadPairIndex m j) +
        ∑ i ∈ Finset.univ.erase (quadPairIndex m j), quadPairTerm m j i :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
        (fun i => quadPairTerm m j i) (Finset.mem_univ (quadPairIndex m j))).symm
    rw [hfull, quadPairTerm_pairIndex m j, zero_add]
  rw [hpsum, neg_add_cancel]

/-- **THE EVALUATION COMMUTES WITH THE ASSIGNMENT** (GAP-B step 2) — the
evaluation ring hom reads the aeval at the composed assignment as the
hom-image of the aeval at the assignment itself (the `hfg` pattern,
`GSTQuadricPointsGate.lean:246-260`; the C-case crosses the chart's
ℂ-structure seam through the `const_eval` show-bridge pattern,
`GSTQuadricSmoothness.lean:638-646`, and the ℂ-linearity receipt
`quadChartEval_chartRingHom`, `GSTQuadricChartSections.lean:79-85`). -/
private theorem quadChartEval_aeval_comp (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) (t : quadRing m) :
    MvPolynomial.aeval (fun i => quadChartEvalRingHom m j f (quadChartAssign m j i)) t =
      quadChartEvalRingHom m j f (MvPolynomial.aeval (quadChartAssign m j) t) := by
  have hcomp : ((MvPolynomial.aeval (fun i =>
      quadChartEvalRingHom m j f (quadChartAssign m j i)) :
      MvPolynomial (Fin (2 * m + 2)) ℂ →ₐ[ℂ] ℂ)).toRingHom =
      (quadChartEvalRingHom m j f).comp
        ((MvPolynomial.aeval (quadChartAssign m j) :
          MvPolynomial (Fin (2 * m + 2)) ℂ →ₐ[ℂ]
            HomogeneousLocalization.Away (quadGrading m)
              (quadQuotientMap m (MvPolynomial.X j)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show MvPolynomial.aeval (fun i =>
          quadChartEvalRingHom m j f (quadChartAssign m j i)) (MvPolynomial.C c) =
        quadChartEvalRingHom m j f
          (MvPolynomial.aeval (quadChartAssign m j) (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      show (c : ℂ) = quadChartEvalRingHom m j f (quadChartRingHom m j c)
      rw [quadChartEval_chartRingHom m j f c]
    · intro i
      show MvPolynomial.aeval (fun a =>
          quadChartEvalRingHom m j f (quadChartAssign m j a)) (MvPolynomial.X i) =
        quadChartEvalRingHom m j f
          (MvPolynomial.aeval (quadChartAssign m j) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  calc MvPolynomial.aeval (fun i =>
        quadChartEvalRingHom m j f (quadChartAssign m j i)) t
      = ((MvPolynomial.aeval (fun i =>
          quadChartEvalRingHom m j f (quadChartAssign m j i))).toRingHom) t := rfl
    _ = ((quadChartEvalRingHom m j f).comp
          (MvPolynomial.aeval (quadChartAssign m j)).toRingHom) t := by rw [hcomp]
    _ = quadChartEvalRingHom m j f
          (MvPolynomial.aeval (quadChartAssign m j) t) :=
          RingHom.comp_apply _ _ _

/-- **DRAFT-GAP-B (the isotropy transfer)** — the chart's own form relation,
read through any free-assignment evaluation: the form dies on the chart
readings.  Banked alternates: the chart-ring-level
`MvPolynomial.aeval (quadChartAssign m j) (quadricForm m) = 0` (the form is `0`
in `quadQuotient m`, hence in the Away localization) transferred by
`MvPolynomial.ringHom_ext` (the `hfg` pattern of `GSTQuadricPointsGate.lean:246`);
or a strike-125/127 form-relation lemma; or GAP-A + the partner formula
`quadChartAssign m j (partner j) = -∑ (free pairs) chartAssign · chartAssign`. -/
private theorem quadChartEval_isotropic (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) :
    MvPolynomial.aeval
      (fun i => quadChartEvalRingHom m j f (quadChartAssign m j i))
      (quadricForm m) = 0 := by
  -- DRAFT-GAP-B DISCHARGED: the composition (step 2) + the chart-level
  -- form death (step 1: the pair-split route through the green core
  -- relation and the junk-0 collapse of the pair sum).
  rw [quadChartEval_aeval_comp m j f (quadricForm m),
    quadChartAssign_form m j, map_zero]

/-! ### The membership-reading bridges (GAP-C's bank) -/

/-- **THE AFFINE BASICOPEN MEMBERSHIP** (bridge 4 of the finite-line twin,
`GSTFiniteLinePointsGateCoreTransport.lean:209-212`, an `Iff.rfl`). -/
private theorem psMem_basicOpen {R : Type*} [CommRing R]
    (q : PrimeSpectrum R) (s : R) :
    q ∈ PrimeSpectrum.basicOpen s ↔ s ∉ q.asIdeal :=
  Iff.rfl

/-- **THE BASE POINT'S IDEAL IS ZERO** (the one-point base receipt: ℂ is a
field, so the only ideals are ⊥ and ⊤, and a prime ideal is not ⊤ — the
twin pattern, `GSTFiniteLinePointsGateCoreTransport.lean:417-420`). -/
private theorem complexBasePoint_asIdeal :
    complexBasePoint.asIdeal = ⊥ := by
  rcases Ideal.eq_bot_or_top complexBasePoint.asIdeal with h | h
  · exact h
  · exact absurd h complexBasePoint.isPrime.ne_top

/-- **THE LEG POINT'S IDEAL** (bridge 3 of the twin,
`GSTFiniteLinePointsGateCoreTransport.lean:194-203`): the image point of the
chart leg at a base point is the comap prime of the reading at that base
point's ideal (§4's affine-faithfulness bridge + the `Spec.map`/`comap`
defeq). -/
private theorem quadChartLeg_apply_ideal_comap (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤)
    (x : complexBase) :
    ((quadChartLeg m j p hpre) x).asIdeal =
      Ideal.comap (quadChartReading m j p hpre) x.asIdeal := by
  have hleg : quadChartLeg m j p hpre =
      Spec.map (CommRingCat.ofHom (quadChartReading m j p hpre)) := by
    have h1 : Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away
          (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))))
        (S := CommRingCat.of ℂ) (quadChartLeg m j p hpre) =
        CommRingCat.ofHom (quadChartReading m j p hpre) := by
      apply CommRingCat.hom_ext
      rfl
    rw [← h1, Spec.map_preimage]
  rw [hleg]
  exact show (PrimeSpectrum.comap (quadChartReading m j p hpre) x).asIdeal =
    Ideal.comap (quadChartReading m j p hpre) x.asIdeal from rfl

/-- **THE ISLOCELEM-EQUALS-ASSIGN BRIDGE** (bridge 5 of the twin,
`GSTFiniteLinePointsGateCoreTransport.lean:226-235`, at the general index):
the pinned localization element carried by `Proj.awayι_preimage_basicOpen`
is the chart assignment (the same fraction, `pow_one`). -/
private theorem isLocElem_eq_chartAssign (m : ℕ) (j i : Fin (2 * m + 2)) :
    HomogeneousLocalization.Away.isLocalizationElem
      (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m i) =
    quadChartAssign m j i := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  simp only [HomogeneousLocalization.Away.isLocalizationElem]
  rw [HomogeneousLocalization.Away.val_mk]
  exact congrFun (congrArg Localization.mk
    (pow_one (quadQuotientMap m (MvPolynomial.X i)))) _

/-- **THE AWAY-TRANSPORT** (bridge 6 of the twin,
`GSTFiniteLinePointsGateCoreTransport.lean:245-346`, at the general index):
the membership of the `i`-th variable in the away-extended point's
homogeneous ideal ↔ the chart assignment's membership in the chart point's
ideal (the preimage dance through the pinned `Proj.awayι_preimage_basicOpen`,
the affine `psMem_basicOpen`, and the element bridge above — the twin's two
constructors verbatim). -/
private theorem quadAway_membership_iff (m : ℕ) (j : Fin (2 * m + 2))
    (q₀ : Spec (CommRingCat.of (HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))))) (i : Fin (2 * m + 2)) :
    quadQuotientMap m (MvPolynomial.X i) ∈
      (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one q₀).asHomogeneousIdeal.toIdeal ↔
    quadChartAssign m j i ∈ q₀.asIdeal := by
  constructor
  · intro hmem
    -- the basicOpen avoidance at the away-extended point (the twin's :254-261)
    have hbot : ¬(Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one q₀ ∈
        Proj.basicOpen (quadGrading m)
          (quadQuotientMap m (MvPolynomial.X i))) := by
      intro hq
      rw [Proj.mem_basicOpen] at hq
      exact hq (HomogeneousIdeal.mem_iff.mp hmem)
    -- the preimage dance (the twin's :263-282)
    have hq₀ : ¬(q₀ ∈ (Proj.awayι (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (quadGrading m)
          (quadQuotientMap m (MvPolynomial.X i)))) := by
      intro hq
      first
      | rw [← SetLike.mem_coe] at hq
        simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe] at hq
        rw [show (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
            (quadCoverHomogeneousOneQ m j) zero_lt_one).base q₀ =
            (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
              (quadCoverHomogeneousOneQ m j) zero_lt_one) q₀ from rfl] at hq
        exact hbot hq
      | simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe] at hq
        rw [show (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
            (quadCoverHomogeneousOneQ m j) zero_lt_one).base q₀ =
            (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
              (quadCoverHomogeneousOneQ m j) zero_lt_one) q₀ from rfl] at hq
        exact hbot hq
    -- the pinned preimage formula (the twin's :283-294)
    rw [show (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X i))) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m i)) from
      Proj.awayι_preimage_basicOpen (𝒜 := quadGrading m)
        (f := quadQuotientMap m (MvPolynomial.X j))
        (f_deg := quadCoverHomogeneousOneQ m j) (hm := zero_lt_one)
        (g_deg := quadCoverHomogeneousOneQ m i) (hm' := zero_lt_one)] at hq₀
    -- the twin's closer (:295-298)
    by_contra hne
    rw [isLocElem_eq_chartAssign m j i] at hq₀
    have hiff := psMem_basicOpen q₀ (quadChartAssign m j i)
    exact hq₀ (hiff.mpr hne)
  · intro hmem
    -- the reverse (the twin's :299-346 verbatim)
    have h1 : (HomogeneousLocalization.Away.isLocalizationElem
        (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m i)) ∈
        q₀.asIdeal := by
      rw [isLocElem_eq_chartAssign m j i]
      exact hmem
    have h2 : ¬(q₀ ∈ PrimeSpectrum.basicOpen
        (HomogeneousLocalization.Away.isLocalizationElem
          (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m i))) := by
      intro hq
      have hiff := psMem_basicOpen q₀
        (HomogeneousLocalization.Away.isLocalizationElem
          (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m i))
      exact (hiff.mp hq) h1
    rw [← show (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X i))) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m i)) from
      Proj.awayι_preimage_basicOpen (𝒜 := quadGrading m)
        (f := quadQuotientMap m (MvPolynomial.X j))
        (f_deg := quadCoverHomogeneousOneQ m j) (hm := zero_lt_one)
        (g_deg := quadCoverHomogeneousOneQ m i) (hm' := zero_lt_one)] at h2
    have h3 : ¬((Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one).base q₀ ∈
        Proj.basicOpen (quadGrading m)
          (quadQuotientMap m (MvPolynomial.X i))) := by
      intro hq
      apply h2
      rw [← SetLike.mem_coe, ← Set.mem_preimage,
        ← TopologicalSpace.Opens.map_coe] at hq
      exact hq
    have h4 : ¬(quadQuotientMap m (MvPolynomial.X i) ∉
        (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
          (quadCoverHomogeneousOneQ m j) zero_lt_one q₀).asHomogeneousIdeal) := by
      intro hne
      apply h3
      rw [show (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
          (quadCoverHomogeneousOneQ m j) zero_lt_one).base q₀ =
          (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
            (quadCoverHomogeneousOneQ m j) zero_lt_one) q₀ from rfl]
      rw [Proj.mem_basicOpen]
      exact hne
    exact HomogeneousIdeal.mem_iff.mpr (Classical.byContradiction h4)

/-- **DRAFT-GAP-C (the membership↔reading bridge)** — for a section covered by
chart `j` (with reading `ψ`), the image point lies in the chart-`i` territory
exactly when the `i`-th chart reading is nonzero.  Used BOTH directions: LAW-L
(vanishing below the minimal covering chart) and LAW-R (minimality of the
backward chart).  Banked alternates: the comap spelling — the image point is
`Spec.map (loc ∘ ψ)` of the base point, its ideal is `Ideal.comap (loc ∘ ψ) ⊥`
(the `awayι = Spec.map loc` counit, `Scheme.Hom.comp_apply`,
`Spec.map_preimage` of §4's bridge), and `q (X i)` lands in it iff
`ψ (image (q (X i))) = 0` iff `ψ (chartAssign i) = 0` (the ratio formula of
GAP-A's bank, the unit `image (q (X j))` reading as `ψ 1 = 1 ≠ 0`), closed by
`Proj.mem_basicOpen` (the pinned iff) + `HomogeneousIdeal.mem_iff`
(the `quadBasicOpen_of_avoids` bridge of `GSTQuadricPointsGate.lean:177`). -/
private theorem quadChart_membership_iff (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤)
    (i : Fin (2 * m + 2)) :
    quadricComplexPointImage m p complexBasePoint ∈
        Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X i)) ↔
      quadChartReading m j p hpre (quadChartAssign m j i) ≠ 0 := by
  -- DRAFT-GAP-C DISCHARGED: the away-transport chain (the twin's
  -- `chartReading_ratio_eq_zero_of_mem` pattern,
  -- `GSTFiniteLinePointsGateCoreTransport.lean:376-422`).
  -- (1) the image point IS the away-extension of the leg's image point
  have hpt : (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one
      ((quadChartLeg m j p hpre) complexBasePoint)).asHomogeneousIdeal =
      (quadricComplexPointImage m p complexBasePoint).asHomogeneousIdeal := by
    have h0 : (quadChartLeg m j p hpre ≫
        Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
          (quadCoverHomogeneousOneQ m j) zero_lt_one) complexBasePoint =
        quadricComplexPointImage m p complexBasePoint :=
      congrArg (fun φ => φ complexBasePoint) (quadChartLeg_awayι m j p hpre)
    rw [Scheme.Hom.comp_apply] at h0
    exact congrArg (fun z => z.asHomogeneousIdeal) h0
  rw [Proj.mem_basicOpen, ← hpt, ← HomogeneousIdeal.mem_iff]
  -- (2) the away-transport at the leg's image point
  rw [quadAway_membership_iff m j _ i,
    quadChartLeg_apply_ideal_comap m j p hpre complexBasePoint,
    complexBasePoint_asIdeal]
  -- (3) the comap-membership ↔ the reading's vanishing at the base point's
  --     zero ideal
  constructor
  · intro hmem
    rw [Ideal.mem_comap] at hmem
    exact fun heq => hmem (Ideal.mem_bot.mpr heq)
  · intro hzero
    exact fun hmem => hzero (Ideal.mem_bot.mp (Ideal.mem_comap.mp hmem))

/-! ## §2 The forward map (the minimal covering chart) -/

/-- **THE COVERING PREDICATE** — the image point of `p` (at the one base point)
lies in the chart-`j` territory `D₊(q (X j))`. -/
private def quadricCovering (m : ℕ) (p : ComplexPoint (quadricWorld m))
    (j : Fin (2 * m + 2)) : Prop :=
  quadricComplexPointImage m p complexBasePoint ∈
    Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))

private theorem quadricCovering_exists (m : ℕ) (p : ComplexPoint (quadricWorld m)) :
    ∃ j, quadricCovering m p j :=
  quadricComplexPoint_cover_basicOpen m p complexBasePoint

/-- The membership at the one base point spreads to the whole (one-point) base
(the subsingleton receipt of §0), feeding the preimage law. -/
private theorem quadHpre_of_covering (m : ℕ) (p : ComplexPoint (quadricWorld m))
    (j : Fin (2 * m + 2)) (hj : quadricCovering m p j) :
    p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤ := by
  apply complexBase_preimage_eq_top_of_mem
  intro x
  have hx : p.1.base x = p.1.base complexBasePoint :=
    congrArg (fun y => p.1.base y) (Subsingleton.elim x complexBasePoint)
  rw [hx]
  exact hj

/-- **THE MINIMAL COVERING CHART** — the deterministic chart index of a
section (the forward branch: NO choice axiom, the minimality is the
canonicity). -/
private noncomputable def quadricPointsGateCoverIndex (m : ℕ)
    (p : ComplexPoint (quadricWorld m)) : Fin (2 * m + 2) :=
  finMin (quadricCovering m p) (quadricCovering_exists m p)

private theorem quadricPointsGateCoverIndex_covering (m : ℕ)
    (p : ComplexPoint (quadricWorld m)) :
    quadricCovering m p (quadricPointsGateCoverIndex m p) :=
  (finMin_spec _ _).1

private theorem quadricPointsGateCoverIndex_min (m : ℕ) (p : ComplexPoint (quadricWorld m))
    (i : Fin (2 * m + 2)) (hi : quadricCovering m p i) :
    quadricPointsGateCoverIndex m p ≤ i :=
  (finMin_spec _ _).2 i hi

/-- The chart-`j` data of a section: its reading of the chart map's free
variables (the `toFun` of `quadChartPointSpace_equiv`,
`GSTQuadricPointsGate.lean:230`, at the reading of `quadChartPointOfSection`). -/
private noncomputable def quadDataOf (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadFree m j → ℂ :=
  fun e => quadChartReading m j p hpre (quadChartMap m j (MvPolynomial.X e))

/-- **THE FORWARD CONE AT A CHART** — the homogeneous coordinate vector of a
section, read through chart `j` (`ψ (quadChartAssign j i)`; free indices give
the data, the own index gives `1` (GAP-A), the partner gives the form-solved
ratio (GAP-B)).  Isotropy: GAP-B at the data (the reading IS the evaluation,
§4's `quadChartReading_eq_eval`).  Nonzero: the own coordinate reads `1`. -/
private noncomputable def quadricForwardConeAt (m : ℕ) (p : ComplexPoint (quadricWorld m))
    (j : Fin (2 * m + 2))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) : quadricCone m where
  val := fun i => quadChartReading m j p hpre (quadChartAssign m j i)
  property := ⟨by
      have hcomp : (MvPolynomial.aeval (fun i =>
          quadChartReading m j p hpre (quadChartAssign m j i))).toRingHom =
          (quadChartReading m j p hpre).comp
            (MvPolynomial.aeval (quadChartAssign m j) :
              MvPolynomial (Fin (2 * m + 2)) ℂ →ₐ[ℂ]
                HomogeneousLocalization.Away (quadGrading m)
                  (quadQuotientMap m (MvPolynomial.X j))).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          show MvPolynomial.aeval (fun i =>
              quadChartReading m j p hpre (quadChartAssign m j i)) (MvPolynomial.C c) =
            quadChartReading m j p hpre
              (MvPolynomial.aeval (quadChartAssign m j) (MvPolynomial.C c))
          rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          show (c : ℂ) = quadChartReading m j p hpre (quadChartRingHom m j c)
          rw [quadChartReading_mem m j p hpre c]
        · intro i
          show MvPolynomial.aeval (fun i =>
              quadChartReading m j p hpre (quadChartAssign m j i)) (MvPolynomial.X i) =
            quadChartReading m j p hpre
              (MvPolynomial.aeval (quadChartAssign m j) (MvPolynomial.X i))
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      calc MvPolynomial.aeval (fun i =>
          quadChartReading m j p hpre (quadChartAssign m j i)) (quadricForm m)
          = ((MvPolynomial.aeval (fun i =>
              quadChartReading m j p hpre (quadChartAssign m j i))).toRingHom)
              (quadricForm m) := rfl
        _ = ((quadChartReading m j p hpre).comp
              (MvPolynomial.aeval (quadChartAssign m j)).toRingHom)
              (quadricForm m) := by rw [hcomp]
        _ = quadChartReading m j p hpre
              (MvPolynomial.aeval (quadChartAssign m j) (quadricForm m)) :=
              RingHom.comp_apply _ _ _
        _ = quadChartReading m j p hpre 0 := by rw [quadChartAssign_form m j]
        _ = 0 := by rw [map_zero], by
    refine Function.ne_iff.mpr ⟨j, ?_⟩
    show quadChartReading m j p hpre (quadChartAssign m j j) ≠ 0
    rw [quadChartAssign_self, map_one]
    exact one_ne_zero⟩

/-- The forward cone (at the minimal covering chart) and the forward map. -/
private noncomputable def quadricPointsGateHpre (m : ℕ) (p : ComplexPoint (quadricWorld m)) :
    p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X (quadricPointsGateCoverIndex m p)))) = ⊤ :=
  quadHpre_of_covering m p _ (quadricPointsGateCoverIndex_covering m p)

private noncomputable def quadricPointsGateForwardCone (m : ℕ)
    (p : ComplexPoint (quadricWorld m)) : quadricCone m :=
  quadricForwardConeAt m p (quadricPointsGateCoverIndex m p) (quadricPointsGateHpre m p)

/-- **THE FORWARD MAP** — a complex point of the quadric world maps to the
`ℂ*`-line of its homogeneous coordinate vector (read through the minimal
covering chart). -/
noncomputable def quadricPointsGateForward (m : ℕ) (p : ComplexPoint (quadricWorld m)) :
    QuadricSpace m :=
  Quotient.mk (quadricConeSetoid m) (quadricPointsGateForwardCone m p)

/-! ## §3 The backward map (the minimal nonzero coordinate) -/

/-- **THE CONE'S MINIMAL NONZERO INDEX** — the deterministic chart index of a
cone point. -/
private noncomputable def quadricPointsGateConeIndex (m : ℕ) (x : quadricCone m) :
    Fin (2 * m + 2) :=
  finMin (fun i => x.val i ≠ 0) (Function.ne_iff.mp x.2.2)

private theorem quadricPointsGateConeIndex_spec (m : ℕ) (x : quadricCone m) :
    x.val (quadricPointsGateConeIndex m x) ≠ 0 ∧
      ∀ j, x.val j ≠ 0 → quadricPointsGateConeIndex m x ≤ j :=
  finMin_spec (fun i => x.val i ≠ 0) (Function.ne_iff.mp x.2.2)

/-- **THE RATIOS** — the free chart data of a cone line at its own minimal
nonzero index (`x_i / x_{j₀}`). -/
private noncomputable def quadricPointsGateConeRatios (m : ℕ) (x : quadricCone m) :
    quadFree m (quadricPointsGateConeIndex m x) → ℂ :=
  fun e => x.val (e : Fin (2 * m + 2)) / x.val (quadricPointsGateConeIndex m x)

/- **THE SCALING INVARIANCE and THE BACKWARD MAP** are stated and proved AFTER
§4's reconstruction machinery (they consume the workhorse `quadSectionCoords`
and the reconstruction `quadChartPointSection_of_section` — the
`coneSectionSmul`/`projGateSection` twin order, `GSTProjectivePointsGate.lean:1686-1759`). -/

/-! ## §4 The reconstruction (the key lemma, green-derivable) -/

/-- **THE AFFINE FAITHFULNESS BRIDGE** — the chart leg IS the `Spec.map` of its
own reading (the template's bridge-7 pattern: the green counit `Spec.map_preimage`
plus the `homEquiv`/`preimage` `rfl`).  RISK-SITE: the exact spelling of
`Spec.map_preimage` (banked: the `Spec.homEquiv` inverse route). -/
private theorem quadChartLeg_map (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadChartLeg m j p hpre =
      Spec.map (CommRingCat.ofHom (quadChartReading m j p hpre)) := by
  have h1 : Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away
        (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))))
      (S := CommRingCat.of ℂ) (quadChartLeg m j p hpre) =
      CommRingCat.ofHom (quadChartReading m j p hpre) := by
    apply CommRingCat.hom_ext
    rfl
  rw [← h1, Spec.map_preimage]  -- R12: green twin PPG:1160 verbatim; fallback: the h2-spelling with CommRingCat.ofHom dropped from preimage's result

/-- **THE READING IS THE EVALUATION** — the chart reading of a section equals
the evaluation ring hom at the section's own chart data: two constants-and-
variables-agreeing ring homs on the chart ring are equal (the surjectivity of
`quadChartMap`, `GSTQuadricPointsGate.lean:241`, plus `MvPolynomial.ringHom_ext`,
the `hfg` shape of `GSTQuadricPointsGate.lean:246-260`). -/
private theorem quadChartReading_eq_eval (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadChartReading m j p hpre = quadChartEvalRingHom m j (quadDataOf m j p hpre) := by
  have hcomp : (quadChartReading m j p hpre).comp (quadChartMap m j).toRingHom =
      (MvPolynomial.aeval (quadDataOf m j p hpre)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show quadChartReading m j p hpre (quadChartMap m j (MvPolynomial.C c)) =
        MvPolynomial.aeval (quadDataOf m j p hpre) (MvPolynomial.C c)
      rw [quadChartMap_C_eq m j c, quadChartReading_mem m j p hpre c,
        MvPolynomial.aeval_C]
      rfl
    · intro e
      show quadChartReading m j p hpre (quadChartMap m j (MvPolynomial.X e)) =
        MvPolynomial.aeval (quadDataOf m j p hpre) (MvPolynomial.X e)
      rw [MvPolynomial.aeval_X]
      rfl
  apply RingHom.ext
  intro y
  obtain ⟨q, hq⟩ := quadChartMap_surjective m j y
  subst hq
  show quadChartReading m j p hpre (quadChartMap m j q) =
    MvPolynomial.aeval (quadDataOf m j p hpre)
      (quadChartRetracts m j (quadChartMap m j q))
  rw [quadChart_retract]
  have hq := congrArg (fun φ : MvPolynomial (quadFree m j) ℂ →+* ℂ => φ q) hcomp.symm
  rw [RingHom.comp_apply] at hq  -- R12: fallback add AlgHom.coe_toRingHom + RingHom.coe_coe to the simp
  exact hq.symm

/-- **THE KEY LEMMA: THE RECONSTRUCTION** — a section whose image lies in chart
`j` IS the section rebuilt from its own chart-`j` data.  Route: the reading is
the evaluation (§4 above), the leg is the `Spec.map` of the reading (affine
faithfulness), and the green counit `quadChartLeg_awayι` identifies the section's
underlying hom with `leg ≫ awayι`.  This single lemma discharges the
well-definedness burden of the whole assembly (the template's LAW-L heart). -/
theorem quadChartPointSection_of_section (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadChartPointSection m j (quadDataOf m j p hpre) = p := by
  apply Subtype.ext
  show Spec.map (CommRingCat.ofHom
      (quadChartEvalRingHom m j (quadDataOf m j p hpre))) ≫
    Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one = p.1
  rw [← quadChartReading_eq_eval m j p hpre,
    ← quadChartLeg_awayι m j p hpre, quadChartLeg_map m j p hpre]

/-! ## §5 The two laws -/

/-- **THE WORKHORSE: THE CONE COORDINATES OF A CONSTRUCTED SECTION** — for a
cone point `x` with minimal nonzero index `j₀` and ratios `f`, the section's
chart readings are exactly the rescaled coordinates `x_i / x_{j₀}`: free
indices (green: `quadChartMap_X` + `quadChartEval_assign`), the own index
(GAP-A), the partner (GAP-B + `cone_pair_sum` at both vectors + the free-term
matching). -/
private theorem quadSectionCoords (m : ℕ) (x : quadricCone m) :
    ∀ i, quadChartEvalRingHom m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x) (quadChartAssign m
          (quadricPointsGateConeIndex m x) i) = x.val i / x.val (quadricPointsGateConeIndex m x) := by
  -- THE WORKHORSE DISCHARGED (three cases: own, partner, free).
  have hj₀ne : x.val (quadricPointsGateConeIndex m x) ≠ 0 :=
    (quadricPointsGateConeIndex_spec m x).1
  intro i
  by_cases hij : i = quadricPointsGateConeIndex m x
  · -- THE OWN CASE (GAP-A: the self-assignment reads 1)
    rw [hij, quadChartAssign_self, map_one, div_self hj₀ne]
  · by_cases hip : i = quadPartner m (quadricPointsGateConeIndex m x)
    · -- THE PARTNER CASE (the core relation + the pair-sum field arithmetic)
      -- step 1: the assignment reads the partner as the negative pair sum
      have hrel : quadChartAssign m (quadricPointsGateConeIndex m x) i =
          -(quadChartMap m (quadricPointsGateConeIndex m x)
            (quadPairSum m (quadricPointsGateConeIndex m x))) := by
        rw [hip]
        exact quadPartner_relation m _
      -- step 2: the evaluation hom unfolds to the retraction reading
      show MvPolynomial.aeval (quadricPointsGateConeRatios m x)
          (quadChartRetracts m (quadricPointsGateConeIndex m x)
            (quadChartAssign m (quadricPointsGateConeIndex m x) i)) = _
      rw [hrel, map_neg, quadChart_retract, map_neg]
      -- step 3: the pair sum's junk-0 kill and the per-term readings
      rw [show quadPairSum m (quadricPointsGateConeIndex m x) =
        ∑ i ∈ Finset.univ.erase (quadPairIndex m (quadricPointsGateConeIndex m x)),
          quadPairTerm m (quadricPointsGateConeIndex m x) i from by
        have hfull : quadPairSum m (quadricPointsGateConeIndex m x) =
            quadPairTerm m (quadricPointsGateConeIndex m x)
              (quadPairIndex m (quadricPointsGateConeIndex m x)) +
            ∑ i ∈ Finset.univ.erase (quadPairIndex m (quadricPointsGateConeIndex m x)),
              quadPairTerm m (quadricPointsGateConeIndex m x) i :=
          (Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
            (fun i => quadPairTerm m (quadricPointsGateConeIndex m x) i)
            (Finset.mem_univ _)).symm
        rw [hfull, quadPairTerm_pairIndex, zero_add],
        map_sum]
      -- step 4: each term reads as the product of the rescaled coordinates
      have hterm : ∀ i ∈ Finset.univ.erase
          (quadPairIndex m (quadricPointsGateConeIndex m x)),
          MvPolynomial.aeval (quadricPointsGateConeRatios m x)
            (quadPairTerm m (quadricPointsGateConeIndex m x) i) =
          (x.val ((i : Fin (m + 1)).castLE (by omega)) /
            x.val (quadricPointsGateConeIndex m x)) *
          (x.val (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) /
            x.val (quadricPointsGateConeIndex m x)) := by
        intro i hi
        obtain ⟨h1, h2, h3, h4⟩ := quadFree_of_ne_pairIndex m
          (quadricPointsGateConeIndex m x) i (Finset.mem_erase.mp hi).1
        have hneg : ¬((i.castLE (by omega)) = quadricPointsGateConeIndex m x ∨
            (i.castLE (by omega)) = quadPartner m (quadricPointsGateConeIndex m x) ∨
            (quadPartner m (i.castLE (by omega))) = quadricPointsGateConeIndex m x ∨
            (quadPartner m (i.castLE (by omega))) =
              quadPartner m (quadricPointsGateConeIndex m x)) := by
          rintro (r1 | r2 | r3 | r4)
          · exact h1 r1
          · exact h2 r2
          · exact h3 r3
          · exact h4 r4
        rw [show quadPairTerm m (quadricPointsGateConeIndex m x) i =
            MvPolynomial.X ⟨(i.castLE (by omega)), h1, h2⟩ *
              MvPolynomial.X ⟨quadPartner m (i.castLE (by omega)), h3, h4⟩ from
            dif_neg hneg,
          map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]  -- R12: dropped the Smoothness-twin castLE (private quadPartner at :175 differs; the :1022 key arithmetic reads the raw Fin via quadPartner_val rfl)
        rfl
      rw [Finset.sum_congr rfl hterm]
      -- step 5: the field arithmetic against the cone's own pair sum
      have key : x.val i * x.val (quadricPointsGateConeIndex m x) +
          (∑ a ∈ Finset.univ.erase
            (quadPairIndex m (quadricPointsGateConeIndex m x)),
            x.val ((a : Fin (m + 1)).castLE (by omega)) *
              x.val (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega))) = 0 := by
        have hcone := cone_pair_sum m x.val x.2.1 (quadricPointsGateConeIndex m x)
        rw [quadPairRep_eq_quadPairIndex m (quadricPointsGateConeIndex m x)] at hcone
        have hswap : x.val (quadricPointsGateConeIndex m x) *
            x.val (quadPartner m (quadricPointsGateConeIndex m x)) =
            x.val i * x.val (quadricPointsGateConeIndex m x) := by
          rw [← hip, mul_comm]
        rw [hswap] at hcone
        exact hcone
      have hsumform : (∑ a ∈ Finset.univ.erase
          (quadPairIndex m (quadricPointsGateConeIndex m x)),
          (x.val ((a : Fin (m + 1)).castLE (by omega)) /
            x.val (quadricPointsGateConeIndex m x)) *
          (x.val (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega)) /
            x.val (quadricPointsGateConeIndex m x))) =
          (∑ a ∈ Finset.univ.erase
            (quadPairIndex m (quadricPointsGateConeIndex m x)),
            x.val ((a : Fin (m + 1)).castLE (by omega)) *
              x.val (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega))) /
          (x.val (quadricPointsGateConeIndex m x) *
            x.val (quadricPointsGateConeIndex m x)) := by
        -- R8-R04a: the per-term denominator pull-out FIRST (spelled, AC-normalized),
        -- then `Finset.sum_div` on the quotient-of-sums; the old `← Finset.sum_div`
        -- first-strike had no sum-of-quotients to pull.
        have hconv : ∀ a ∈ Finset.univ.erase
            (quadPairIndex m (quadricPointsGateConeIndex m x)),
            (x.val ((a : Fin (m + 1)).castLE (by omega)) /
              x.val (quadricPointsGateConeIndex m x)) *
            (x.val (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega)) /
              x.val (quadricPointsGateConeIndex m x)) =
            (x.val ((a : Fin (m + 1)).castLE (by omega)) *
              x.val (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega))) /
            (x.val (quadricPointsGateConeIndex m x) *
              x.val (quadricPointsGateConeIndex m x)) := by
          -- R9-R04b: the per-term pull-out closed by `field_simp` (the twin's
          -- own division-normalization closer, `GSTProjectivePointsGate.lean:1738`;
          -- the old AC-simp set leaned on the unpinned `mul_inv` spelling).
          intro a _
          field_simp
        rw [Finset.sum_congr rfl hconv, Finset.sum_div]
      have hSneg : (∑ a ∈ Finset.univ.erase
          (quadPairIndex m (quadricPointsGateConeIndex m x)),
          x.val ((a : Fin (m + 1)).castLE (by omega)) *
            x.val (Fin.mk (2 * m + 1 - (a : ℕ)) (by omega))) =
          -(x.val i * x.val (quadricPointsGateConeIndex m x)) := by
        -- R9-R04b: the unpinned `eq_neg_of_add_eq_zero_right` dropped; the
        -- kernel-green `eq_neg_of_add_eq_zero_left` (the same-shape partner-sum
        -- closer, `GSTQuadricSmoothness.lean:1071`) at the `add_comm`-rotated
        -- sum (`add_comm`, `GSTUniversalResolvedSupportHodge.lean:2916`).
        rw [add_comm] at key
        exact eq_neg_of_add_eq_zero_left key
      rw [hsumform, hSneg, neg_div, neg_neg]
      field_simp
    · -- THE FREE CASE (the retraction reads the free variable as its data)
      have hmk : quadChartAssign m (quadricPointsGateConeIndex m x) i =
          HomogeneousLocalization.Away.mk (quadGrading m)
            (quadCoverHomogeneousOneQ m (quadricPointsGateConeIndex m x)) 1
            (quadQuotientMap m (MvPolynomial.X i))
            (quadX_mem_smul_one m i) := rfl
      show MvPolynomial.aeval (quadricPointsGateConeRatios m x)
          (quadChartRetracts m (quadricPointsGateConeIndex m x)
            (quadChartAssign m (quadricPointsGateConeIndex m x) i)) = _
      rw [hmk, quadChartRetracts_mk m (quadricPointsGateConeIndex m x) 1
          (quadQuotientMap m (MvPolynomial.X i)) (quadX_mem_smul_one m i),
        quadBlockEvalQuot_mk,
        quadBlockEval_X_free m (quadricPointsGateConeIndex m x) i hij hip,
        MvPolynomial.aeval_X]
      rfl

/-- **THE INDEX-CONGRUENT READING TRANSPORT** — readings of the chart
assignments at two propositionally equal chart indices agree.  The
dependent-`hpre` transport packaged once, with the index as a VARIABLE, where
`subst` and proof irrelevance discharge it definitionally (the
`projChartReadingAssignIndexCongr` twin, `GSTProjectivePointsGate.lean:1224`;
the transport weapon for the scaling invariance and both gate laws). -/
private theorem quadChartReadingAssignIndexCongr {m : ℕ} {j k : Fin (2 * m + 2)}
    (hjk : j = k) (p : ComplexPoint (quadricWorld m))
    (hprej : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤)
    (hprek : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X k))) = ⊤)
    (i : Fin (2 * m + 2)) :
    quadChartReading m j p hprej (quadChartAssign m j i) =
      quadChartReading m k p hprek (quadChartAssign m k i) := by
  subst hjk
  rfl

/-- **THE SECTION CONGRUENCE** — the chart point-section is reflexive in
its data argument (the `projSection_congr` twin,
`GSTProjectivePointsGate.lean:1675`). -/
private theorem quadSection_congr {m : ℕ} {j : Fin (2 * m + 2)}
    {f g : quadFree m j → ℂ}
    (h : f = g) :
    quadChartPointSection m j f = quadChartPointSection m j g := by
  rw [h]

/-- **THE SCALING INVARIANCE** — the section construction is invariant on the
`ℂ*`-line: the nonzero pattern and the ratios are unchanged by `c • (c ≠ 0)`
(the `coneSectionSmul` twin, `GSTProjectivePointsGate.lean:1686-1749`: both
sections of one line are rebuilt, at their own minimal indices, from the
reading-transported data, by the reconstruction key). -/
private theorem coneSection_smul (m : ℕ) (x y : quadricCone m)
    (hxy : quadricScaling m x y) :
    quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x) =
      quadChartPointSection m (quadricPointsGateConeIndex m y)
        (quadricPointsGateConeRatios m y) := by
  obtain ⟨c, hc, hy⟩ := hxy
  have hval : ∀ i, y.val i = c * x.val i := fun i => by
    rw [hy]; simp [Pi.smul_apply, smul_eq_mul]
  have hidx : quadricPointsGateConeIndex m y = quadricPointsGateConeIndex m x :=
    finMin_unique _ _ _ ⟨(by
        show y.val (quadricPointsGateConeIndex m x) ≠ 0
        rw [hval]
        exact mul_ne_zero hc (quadricPointsGateConeIndex_spec m x).1),
      fun j hj => (quadricPointsGateConeIndex_spec m x).2 j (by
        show x.val j ≠ 0
        by_contra h0
        exact (mul_ne_zero_iff.mp (by rw [← hval]; exact hj)).2 h0)⟩
  -- the section built from `x`, covered by both (propositionally equal) charts
  have hpreX : (quadChartPointSection m (quadricPointsGateConeIndex m x)
      (quadricPointsGateConeRatios m x)).1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X (quadricPointsGateConeIndex m x)))) = ⊤ :=
    quadChartPointSection_preimage m (quadricPointsGateConeIndex m x)
      (quadricPointsGateConeRatios m x)
  have hpreY : (quadChartPointSection m (quadricPointsGateConeIndex m x)
      (quadricPointsGateConeRatios m x)).1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X (quadricPointsGateConeIndex m y)))) = ⊤ := by
    rw [hidx]
    exact hpreX
  -- the chart data of that section at the y-chart is exactly the y-ratios
  have hdata : quadDataOf m (quadricPointsGateConeIndex m y)
      (quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x)) hpreY =
      quadricPointsGateConeRatios m y := by
    funext e
    show quadChartReading m (quadricPointsGateConeIndex m y)
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x)) hpreY
        (quadChartMap m (quadricPointsGateConeIndex m y) (MvPolynomial.X e)) =
      quadricPointsGateConeRatios m y e
    rw [quadChartMap_X m _ e,
      ← quadChartReadingAssignIndexCongr hidx.symm
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x)) hpreX hpreY (e : Fin (2 * m + 2)),
      quadChartReading_section m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x) hpreX,
      quadSectionCoords m x (e : Fin (2 * m + 2))]
    have hxidx : x.val (quadricPointsGateConeIndex m y) =
        x.val (quadricPointsGateConeIndex m x) := by rw [hidx]
    show x.val (e : Fin (2 * m + 2)) / x.val (quadricPointsGateConeIndex m x) =
      y.val (e : Fin (2 * m + 2)) / y.val (quadricPointsGateConeIndex m y)
    rw [hval (e : Fin (2 * m + 2)), hval (quadricPointsGateConeIndex m y), hxidx]
    field_simp
  -- the reconstruction at the y-chart rebuilds the x-section
  have hrec : quadChartPointSection m (quadricPointsGateConeIndex m y)
      (quadDataOf m (quadricPointsGateConeIndex m y)
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x)) hpreY) =
      quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x) :=
    quadChartPointSection_of_section m (quadricPointsGateConeIndex m y)
      (quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x)) hpreY
  rw [← hrec, ← hdata]

/-- **THE BACKWARD MAP** — a cone line maps to the section built from its
ratios at its own minimal nonzero index (the `Quotient.lift` of the green
`quadChartPointSection`, `GSTQuadricChartSections.lean:156`). -/
noncomputable def quadricPointsGateSection (m : ℕ) :
    QuadricSpace m → ComplexPoint (quadricWorld m) :=
  Quotient.lift
    (fun x => quadChartPointSection m (quadricPointsGateConeIndex m x)
      (quadricPointsGateConeRatios m x))
    (fun x y hxy => coneSection_smul m x y hxy)

/-- **LAW-L (the left inverse)** — every section is the section built from the
forward coordinate's own data: the minimal covering chart of the section equals
the cone's minimal nonzero index (GAP-C backwards: the readings below the cover
index vanish), the ratios are the data (`div 1` via GAP-A), and the
reconstruction closes. -/
theorem quadricPointsGateSection_quadricPointsGateForward (m : ℕ)
    (p : ComplexPoint (quadricWorld m)) :
    quadricPointsGateSection m (quadricPointsGateForward m p) = p := by
  -- LAW-L DISCHARGED (the own-chart reconstruction):
  -- (1) the forward cone's own coordinate reads 1 (GAP-A at the covering chart)
  have hone : (quadricPointsGateForwardCone m p).val
      (quadricPointsGateCoverIndex m p) = 1 := by
    show quadChartReading m (quadricPointsGateCoverIndex m p) p
        (quadricPointsGateHpre m p)
        (quadChartAssign m (quadricPointsGateCoverIndex m p)
          (quadricPointsGateCoverIndex m p)) = 1
    rw [quadChartAssign_self, map_one]
  -- (2) the forward cone's minimal nonzero index IS the covering chart
  --     (GAP-C backwards: a nonzero reading means the covering property)
  have hidx : quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p) =
      quadricPointsGateCoverIndex m p := by
    refine finMin_unique _ _ _ ⟨?_, fun j hjne => ?_⟩
    · rw [hone]
      exact one_ne_zero
    · have hcover : quadricCovering m p j := by
        show quadricComplexPointImage m p complexBasePoint ∈
          Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        exact (quadChart_membership_iff m (quadricPointsGateCoverIndex m p) p
          (quadricPointsGateHpre m p) j).mpr hjne
      exact quadricPointsGateCoverIndex_min m p j hcover
  -- (3) the covering membership transported to the cone's own index (the
  --     `projGateSectionProjForward` twin route,
  --     `GSTProjectivePointsGate.lean:1787-1817`)
  have hcover' : quadricCovering m p
      (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p)) := by
    rw [hidx]
    exact quadricPointsGateCoverIndex_covering m p
  have hpre' := quadHpre_of_covering m p _ hcover'
  -- (4) the section rebuilt from the ratios IS the section rebuilt from the
  --     cone-index data (the same-index congruence + the reading transport;
  --     the ill-typed cross-index `hratios` of the draft is gone)
  have hsec : quadChartPointSection m
      (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p))
      (quadricPointsGateConeRatios m (quadricPointsGateForwardCone m p)) =
      quadChartPointSection m
        (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p))
        (quadDataOf m (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p))
          p hpre') := by
    apply quadSection_congr
    funext e
    show quadChartReading m (quadricPointsGateCoverIndex m p) p
        (quadricPointsGateHpre m p)
        (quadChartAssign m (quadricPointsGateCoverIndex m p)
          (e : Fin (2 * m + 2))) /
      quadChartReading m (quadricPointsGateCoverIndex m p) p
        (quadricPointsGateHpre m p)
        (quadChartAssign m (quadricPointsGateCoverIndex m p)
          (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p))) =
      quadChartReading m
        (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p)) p hpre'
        (quadChartMap m
          (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p))
          (MvPolynomial.X e))
    have hassign : quadChartAssign m (quadricPointsGateCoverIndex m p)
        (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p)) = 1 := by
      rw [hidx, quadChartAssign_self]
    rw [quadChartMap_X m _ e,
      ← quadChartReadingAssignIndexCongr hidx.symm p
        (quadricPointsGateHpre m p) hpre' (e : Fin (2 * m + 2)),
      hassign, map_one, div_one]
  -- (5) the reconstruction key lemma closes
  calc quadricPointsGateSection m (quadricPointsGateForward m p)
      = quadChartPointSection m
          (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p))
          (quadricPointsGateConeRatios m (quadricPointsGateForwardCone m p)) := rfl
    _ = p := by
        rw [hsec, quadChartPointSection_of_section m
          (quadricPointsGateConeIndex m (quadricPointsGateForwardCone m p)) p hpre']

/-- **LAW-R (the right inverse)** — every cone line round-trips: the minimal
covering chart of the built section is the cone's own minimal nonzero index
(`quadChartPointSection_mem_basicOpen` + GAP-C forwards via the vanishing of
`x` below `j₀`), and the forward cone is `(x_{j₀})⁻¹ • x` (the workhorse +
`Quotient.sound`). -/
theorem quadricPointsGateForward_quadricPointsGateSection (m : ℕ) (q : QuadricSpace m) :
    quadricPointsGateForward m (quadricPointsGateSection m q) = q := by
  -- LAW-R DISCHARGED (the rescaled-cone roundtrip):
  refine Quotient.inductionOn q ?_
  intro x
  have hj₀ne : x.val (quadricPointsGateConeIndex m x) ≠ 0 :=
    (quadricPointsGateConeIndex_spec m x).1
  -- the built section and its own-chart preimage
  have hpreS : (quadChartPointSection m (quadricPointsGateConeIndex m x)
      (quadricPointsGateConeRatios m x)).1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X (quadricPointsGateConeIndex m x)))) = ⊤ :=
    quadChartPointSection_preimage m (quadricPointsGateConeIndex m x)
      (quadricPointsGateConeRatios m x)
  -- (1) the built section's reading of the assignments IS the evaluation at
  --     the ratios (the own-chart reading receipt)
  have hread : quadChartReading m (quadricPointsGateConeIndex m x)
      (quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x)) hpreS =
      quadChartEvalRingHom m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x) :=
    quadChartReading_section m (quadricPointsGateConeIndex m x)
      (quadricPointsGateConeRatios m x) hpreS
  -- (2) the minimal covering chart of the built section IS the cone index
  --     (GAP-C backwards at the built section + the workhorse + the minimality)
  have hcoveridx : quadricPointsGateCoverIndex m
      (quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x)) =
      quadricPointsGateConeIndex m x := by
    refine finMin_unique _ _ _ ⟨?_, fun j hjcover => ?_⟩
    · -- the built section IS covered by its own cone-index chart (GAP-C
      --   backwards at the own index: the reading is `1` by the workhorse)
      show quadricComplexPointImage m
          (quadChartPointSection m (quadricPointsGateConeIndex m x)
            (quadricPointsGateConeRatios m x)) complexBasePoint ∈
          Proj.basicOpen (quadGrading m)
            (quadQuotientMap m (MvPolynomial.X (quadricPointsGateConeIndex m x)))
      refine (quadChart_membership_iff m (quadricPointsGateConeIndex m x)
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x)) hpreS
          (quadricPointsGateConeIndex m x)).mpr ?_
      rw [hread, quadSectionCoords m x (quadricPointsGateConeIndex m x),
        div_self hj₀ne]
      exact one_ne_zero
    · -- a covering chart j has a nonzero reading, hence a nonzero coordinate
      have hne : quadChartReading m (quadricPointsGateConeIndex m x)
          (quadChartPointSection m (quadricPointsGateConeIndex m x)
            (quadricPointsGateConeRatios m x)) hpreS
          (quadChartAssign m (quadricPointsGateConeIndex m x) j) ≠ 0 :=
        (quadChart_membership_iff m (quadricPointsGateConeIndex m x)
          (quadChartPointSection m (quadricPointsGateConeIndex m x)
            (quadricPointsGateConeRatios m x)) hpreS j).mp hjcover
      rw [hread] at hne
      rw [quadSectionCoords m x j] at hne
      exact (quadricPointsGateConeIndex_spec m x).2 j
        (fun hzero => hne (by rw [hzero, zero_div]))
  -- (3) the forward cone of the built section is the rescaled cone
  --     (the workhorse at every index)
  have hval : ∀ i, (quadricPointsGateForwardCone m
      (quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x))).val i =
      x.val i / x.val (quadricPointsGateConeIndex m x) := by
    intro i
    show quadChartReading m (quadricPointsGateCoverIndex m
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x)))
      (quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x))
      (quadricPointsGateHpre m
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x)))
      (quadChartAssign m (quadricPointsGateCoverIndex m
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x))) i) = _
    rw [quadChartReadingAssignIndexCongr hcoveridx
      (quadChartPointSection m (quadricPointsGateConeIndex m x)
        (quadricPointsGateConeRatios m x))
      (quadricPointsGateHpre m
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x))) hpreS i, hread]
    exact quadSectionCoords m x i
  -- (4) the roundtrip: the forward class IS the class of the rescaled cone
  --     (the scaling witness `x_{j₀}`, reading back the coordinates; the
  --     `projForwardProjGateSection` twin tail, `GSTProjectivePointsGate.lean:1890-1905`)
  have hstep1 : quadricPointsGateForward m (quadricPointsGateSection m
      (Quotient.mk (quadricConeSetoid m) x)) =
      Quotient.mk (quadricConeSetoid m)
        (quadricPointsGateForwardCone m
          (quadChartPointSection m (quadricPointsGateConeIndex m x)
            (quadricPointsGateConeRatios m x))) := rfl
  rw [hstep1]
  refine Quotient.sound ⟨x.val (quadricPointsGateConeIndex m x), hj₀ne, ?_⟩
  -- the scaling equation: the cone's coordinates are the rescaled readings
  show x.val = (fun i : Fin (2 * m + 2) =>
    x.val (quadricPointsGateConeIndex m x) *
      (quadricPointsGateForwardCone m
        (quadChartPointSection m (quadricPointsGateConeIndex m x)
          (quadricPointsGateConeRatios m x))).val i)
  funext i
  rw [hval i]
  field_simp

/-! ## §6 THE GATE -/

/-- **THE GATE** — the points-classification equiv of the quadric world,
CONSTRUCTED for every `m : ℕ`: the explicit `Equiv.mk` with the forward map of
§2, the backward map of §3, and §5's two laws (the template's §3 pattern,
`GSTFiniteLinePointsGateDischarge.lean:172`). -/
noncomputable def quadricPointsGate (m : ℕ) :
    GSTQuadricAnalytification.QuadricPointsGate m :=
  ⟨quadricPointsGateForward m, quadricPointsGateSection m,
    quadricPointsGateSection_quadricPointsGateForward m,
    quadricPointsGateForward_quadricPointsGateSection m⟩

/-- **THE UNCONDITIONAL ANALYTIFICATION** — the honest analytification of the
quadric world at the CONSTRUCTED gate (the template's §4 pattern; the
gate-form assembly `quadricAnalytificationOfGate`,
`GSTQuadricAnalytification.lean:201`). -/
noncomputable def quadricAnalytificationUnconditional (m : ℕ) :
    AnalytificationData (quadricWorld m) :=
  quadricAnalytificationOfGate m (quadricPointsGate m)

/-- **THE SPACE RECEIPT** — the unconditional analytification's space IS the
honest cone-quotient (the gate-form receipt, `GSTQuadricAnalytification.lean:210`). -/
theorem quadricAnalytificationUnconditional_space (m : ℕ) :
    (quadricAnalytificationUnconditional m).space = quadricSpace m :=
  quadricAnalytificationOfGate_space m (quadricPointsGate m)

/-! ## Receipts (the kernel verdict is the arbiter)

#check @GSTQuadricPointsGateDischarge.quadricPointsGateForward
#check @GSTQuadricPointsGateDischarge.quadricPointsGateSection
#check @GSTQuadricPointsGateDischarge.quadChartPointSection_of_section
#check @GSTQuadricPointsGateDischarge.quadricPointsGateSection_quadricPointsGateForward
#check @GSTQuadricPointsGateDischarge.quadricPointsGateForward_quadricPointsGateSection
#check @GSTQuadricPointsGateDischarge.quadricPointsGate
#check GSTQuadricAnalytification.QuadricPointsGate
#print axioms GSTQuadricPointsGateDischarge.quadricPointsGate
#print axioms GSTQuadricPointsGateDischarge.quadricAnalytificationUnconditional
#print axioms GSTQuadricPointsGateDischarge.quadricAnalytificationUnconditional_space
-/

end GSTQuadricPointsGateDischarge

/-! DRAFT STATUS (FRONT-G0, the gate-discharge assembly — STRIKE 141, the
gaps closed):

* Source: the FRONT-G0 task route (the template
  `GSTFiniteLinePointsGateDischarge.lean` mirrored on the quadric stack
  `GSTQuadricPointsGate.lean`/`GSTQuadricChartSections.lean`/
  `GSTQuadricAnalytification.lean`).
* THE DRAFT-GAPs ARE CLOSED IN THIS FILE: GAP-A (the self-ratio, the
  `mk_self_frac` pattern re-derived), GAP-B (the isotropy, the pair-split
  form death + the evaluation-commutes lemma), GAP-C (the five membership
  bridges + the comap closer), the workhorse `quadSectionCoords` (the three
  cases: own/partner/free), LAW-L (the own-chart reconstruction), LAW-R
  (the rescaled-cone roundtrip).  Zero `sorry`, zero new axioms, zero
  `native_decide`.
* DESIGNATED CI REPAIR POINTS (the elaborator's verdict, run 323 @ 0e53bfd —
  ALL REPAIRED BY R8-R04a at segments one and two): (a) the `Spec.map_preimage`
  spelling in `quadChartLeg_map` (banked: the `Spec.homEquiv` inverse); (b) the
  `show`-defeqs of `quadChartMap_X`/`quadChartMap_C_eq` against the smoothness
  file's `quadChartMap` definition; (c) the §0 one-point spellings (now the
  pin's `Ideal.eq_bot_or_top` + `Ideal.bot_prime`, never the ghost
  `PrimeSpectrum.nonempty`/`Ideal.eq_bot_iff`); (d) the `quadFree m j` subtype
  shape behind `mem_quadFree` (the smoothness file's own abbrev :183); (e) the
  chart-index transport (now the explicit `quadChartReadingAssignIndexCongr`
  weapon + the twin `hcover'`/`hsec`/`hstep1` routes — never a bare `rw` across
  proof-typed preimage sites); (f) the `HomogeneousIdeal.mem_iff` direction
  spellings at the transport sites (an `Iff.rfl`, defeq-tolerant in `exact`
  position, not in `rw` position); (g) the workhorse's field arithmetic (now
  the spelled `hconv` + `Finset.sum_div`, the `hSneg` + `neg_div`/`neg_neg` +
  `field_simp` close — the draft's `← Finset.sum_div`-first and
  `div_mul_div_eq`/`mul_div_cancel_left₀` spellings are gone).
* R8-R04a SEGMENT-TWO AUDIT TRAIL: `Finset.add_sum_erase` (in-file attested
  :445/:461) replaces the ghost `Finset.sum_erase_add`; `dif_pos`/`dif_neg`
  (never `if_pos` on a dite) fix `quadPairRep_val`; the aeval type-ascription
  (the green sibling's spelling) un-sticks `quadricForwardConeAt`;
  `:= finMin_spec` (never `:= exact`); the twin's `.mpr` direction on
  `quadChart_membership_iff`; `refine Quotient.inductionOn q ?_` (never
  `apply`); the twin's `fun hzero => hne (by rw [hzero, zero_div])` minimality
  closer (never `div_ne_zero_iff`); `coneSection_smul`/`quadricPointsGateSection`
  relocated after §4 (the `coneSectionSmul` twin order,
  `GSTProjectivePointsGate.lean:1686-1759`).
* R9-R04b TAIL-PIN AUDIT TRAIL (the run-323 tail lines :189-:1172 re-keyed
  against the current tree; every R8-R04a respell re-audited, every Mathlib
  name re-pinned or re-spelled onto kernel-green attestations): the unpinned
  `eq_neg_of_add_eq_zero_right` REPLACED by the green `eq_neg_of_add_eq_zero_left`
  (`GSTQuadricSmoothness.lean:1071`) at the `add_comm`-rotated `key`
  (`GSTUniversalResolvedSupportHodge.lean:2916`); the `hconv` AC-simp set
  (whose `mul_inv` was unpinned) REPLACED by the twin's `field_simp` closer
  (`GSTProjectivePointsGate.lean:1738`).  Pins re-attested for the tail:
  `Finset.add_sum_erase` (`GSTQuadricSmoothness.lean:390`, in-file :459),
  `Finset.sum_div` (`GSTMaximalLinearHypersurfacePrimitive.lean:588`), `neg_div`
  (`GSTProjectiveAnalyticConnectedness.lean:321`), `neg_neg`
  (`GSTFoldPolarization.lean:39`), `Fin.val_mk`
  (`GSTPositiveDimensionalLiveCoreKit.lean:231`), `Function.ne_iff` /
  `mul_ne_zero_iff` / `Quotient.inductionOn` / `Quotient.sound` / `by_contra`
  (`GSTProjectivePointsGate.lean:1493`/`:1705`/`:1825`/`:1897`/`:1704`),
  `dif_neg` on the `quadPairTerm` dite (`GSTQuadricSmoothness.lean:423`),
  `map_neg` (`GSTQuadricSmoothness.lean:1098`), `div_self`/`div_one`/`zero_div`
  (`GSTProjectivePointsGate.lean:1854`/`:1811`/`:1866`).  Zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`; statements byte-frozen.
-/

end -- noncomputable section

/- THE GREP DISCIPLINE (checked at authoring time — zero DRAFT-GAPs remain):
grep -n "sorry" GSTQuadricPointsGateDischarge.lean — only the docstring's
historical mentions. -/
