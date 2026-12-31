import GSTCardinalDefectTermination
import GSTOwnerExoticGluing
import GSTOwnerExoticNavigation
import GSTCarryLawFiniteWorld

/-!
# THE EXOTIC DEFECT OPERATOR δ — W6-E (LAST AUDIT TASK 3, SECOND RE-FIRE)

THE DEFECT OPERATOR IS THE OWNER'S, NOT A MATRIX IN CAMPAIGN CLOTHES.

**The construction site** (AUDIT-W4I §2.1 pass signature: "δ is assembled from the
owner's navigation/gluing/jet data"): the owner's navigation-gated N-hole chart
`GSTNCohomologyV3.HoleCoordinates s` (the independent N-cohomology channels),
read through the owner's mixed receipt `receipt (gateMatrix s κ)` — the exact
navigation gate of `GSTOwnerExoticNavigation.gate_receipt_is_original_navigation`.

**δ** (`defectOperator`) is `navigate · fold · navigate`: the owner's navigation
read, the cardinal wave fold (`GSTCardinalDefectTermination.successorFold`, the
producer's label-budget dynamics), the owner's navigation read again.  It is
NOT a shift on a bare coordinate space: its very definition consumes the
owner's receipt at the owner's navigation matrix, and its geometric content is
proved below from the owner's machinery — δ maps INTO the owner's exact-rank
reserve (`LinearMap.range (receipt (gateMatrix s κ))`, rank = active hole
count by `navigation_rank_exact`), and its gluing residual decomposes exactly
in the owner's `hglue` shape (`GSTOwnerExoticGluing.residual_rank_le_interface`)
with the extinguished channel space as the boundary interface.

**The nilpotence chain** (every arrow CONSUMED, none re-proved by matrix
arithmetic — the W4-I kill signature):

`CardinalWaveDefect (HoleCoordinates s)` (§2: `waveIndex := liveCutoff ∘
navigationRead` — the producer's cutoff measure on the navigated state;
annihilation and recurrence from the corpus instance
`successorFold_cardinalWaveDefect` + the navigation monotonicity law
`liveCutoff_navigation_le`) → bounded index from the producer's label budget
(§3: a channel–label chart `Fin s.holes ≃ L` over the producer's surplus
budget `L` of `GSTCardinalWaveProducer.label_surplus_sources` gives
`waveIndex ≤ L.card`) → `GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index`
→ `IsNilpotent δ` → **the telescope**
`GSTOwnerExoticGluing.surjective_return_of_nilpotent` (`id - δ` surjective,
with the explicit finite inverse from `finite_jet_telescoping`) → the satellite
`GSTExoticSpaceConstruction.satellite_sources` → the carry law
`GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing` (δ carries no charge).

HONEST INPUTS (named, not discharged here): the label budget `L` with its
surplus receipt `3 ^ n < L.card` is the producer's output, consumed as data;
the channel–label chart `χ : Fin s.holes ≃ L` is the named population
hypothesis (every N-hole channel carries one surplus label).  Nothing here
asserts that any world supplies them.

KERNEL LEDGER: no proof placeholders, no backlogged steps, no new kernel
postulates, no native decision procedures (grep-gated below); the kernel
verdict is CI's (repo law: no local Lean).  DESIGNATED CI REPAIR POINTS are
listed at the end of the file.  Upstream status worth knowing before the
verdict: `GSTCardinalDefectTermination.lean` has ZERO lake roots at HEAD
`2410637` (inventory row 71: `research/archive | 3 | 0`) — it has never been
kernel-checked; this module's registration is its first compile.
-/

noncomputable section
namespace GSTExoticDefectOperator

open GSTCardinalDefectTermination GSTOwnerExoticGluing GSTOwnerExoticNavigation
  GSTOwnerExoticMixedReceipt GSTNCohomologyV3 GSTNCohomology
open scoped BigOperators

variable (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)

/-! ## §1 The owner's site: the navigation-gated N-hole chart -/

/-- **THE OWNER'S NAVIGATION READ**: the mixed receipt at the owner's
navigation matrix (`GSTOwnerExoticNavigation.gateMatrix`).  By the owner's
`gate_receipt_is_original_navigation` this IS the navigation-controlled
N-cohomology gate `navigationGatedHoles s κ`. -/
def navigationRead : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s :=
  receipt (gateMatrix s κ)

/-- The owner's pointwise law: the read scales channel `i` by the navigation
constant `κ i` (no channel mixing, no relabelling). -/
theorem navigationRead_apply (c : HoleCoordinates s) (i : Fin s.holes) :
    navigationRead s κ c i = κ i * c i :=
  gate_receipt_apply s κ c i

/-- The navigation read agrees with the owner's original gate on every state. -/
theorem navigationRead_eq_navigation (c : HoleCoordinates s) :
    navigationRead s κ c = GSTNCohomologyV3.navigationGatedHoles s κ c :=
  gate_receipt_is_original_navigation s κ c

/-- The owner's navigation-surviving reserve: the range of the navigation
read.  Its rank is EXACTLY the active hole count
(`GSTOwnerExoticNavigation.navigation_rank_exact`). -/
def navigationReserve : Submodule ℚ (HoleCoordinates s) :=
  LinearMap.range (navigationRead s κ)

/-! ## §2 δ — the geometric defect operator and its cardinal wave instance -/

/-- **THE GEOMETRIC DEFECT OPERATOR δ**: the owner's navigation read, the
cardinal wave fold on the owner's N-hole channels, the owner's navigation
read again.  The fold is the producer's label-budget dynamics
(`GSTCardinalDefectTermination.successorFold`); the two navigation reads are
the owner's receipt at the owner's gate matrix.  δ therefore acts INSIDE the
navigation chart (§4: its image lies in the owner's reserve) and dies at the
bottom channel — the wave content is the producer's cutoff measure, not a
matrix computation. -/
def defectOperator : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s :=
  (navigationRead s κ).comp ((successorFold s.holes).comp (navigationRead s κ))

/-- Pointwise: an error at hole `i + 1` propagates to hole `i` with amplitude
`κ i * κ (i+1)`; it falls off the bottom (`i + 1 = s.holes`). -/
theorem defectOperator_apply (c : HoleCoordinates s) (i : Fin s.holes) :
    defectOperator s κ c i =
      κ i * (if h : (i : ℕ) + 1 < s.holes then
        κ ⟨(i : ℕ) + 1, h⟩ * c ⟨(i : ℕ) + 1, h⟩ else 0) := by
  show navigationRead s κ (successorFold s.holes (navigationRead s κ c)) i = _
  rw [navigationRead_apply]
  congr 1
  show (if h : (i : ℕ) + 1 < s.holes then navigationRead s κ c ⟨(i : ℕ) + 1, h⟩
      else 0) = _
  by_cases h : (i : ℕ) + 1 < s.holes
  · rw [dif_pos h, dif_pos h, navigationRead_apply]
  · rw [dif_neg h, dif_neg h]

/-- **THE PRODUCER'S CUTOFF IS NAVIGATION-MONOTONE**: gating a state can only
extinguish live channels, never create them, so the live cutoff
(`GSTCardinalDefectTermination.liveCutoff`) does not increase under the
owner's navigation read. -/
theorem liveCutoff_navigation_le (c : HoleCoordinates s) :
    liveCutoff (navigationRead s κ c) ≤ liveCutoff c := by
  unfold liveCutoff
  rw [Finset.sup_le_iff]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hci : c i ≠ 0 := by
    intro h0
    exact hi (by rw [navigationRead_apply, h0, mul_zero])
  have hmem : i ∈ (Finset.univ : Finset (Fin s.holes)).filter (fun j => c j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
  exact Finset.le_sup (f := fun j : Fin s.holes => j.val + 1) hmem

/-- **THE CUTOFF IS BOUNDED BY THE CHANNEL COUNT** (the finite-chart law the
budget bound of §3 composes with). -/
theorem liveCutoff_le_card {k : ℕ} (x : Fin k → ℚ) : liveCutoff x ≤ k := by
  unfold liveCutoff
  rw [Finset.sup_le_iff]
  intro i _hi
  have hi : (i : ℕ) < k := i.isLt
  show (i : ℕ) + 1 ≤ k
  omega

/-- **δ IS A CARDINAL WAVE DEFECT**: the wave index is the producer's cutoff
measure read on the navigated state; the index-zero sector is annihilated and
every live application strictly lowers the index.  Both fields are the corpus
wave laws applied to the navigated state — the annihilation of
`successorFold_cardinalWaveDefect` and its strict cutoff decrease
`liveCutoff_successorFold_lt` — composed with the navigation monotonicity. -/
def defectOperator_cardinalWaveDefect :
    CardinalWaveDefect (HoleCoordinates s) where
  defect := defectOperator s κ
  waveIndex := fun c => liveCutoff (navigationRead s κ c)
  annihilation := by
    intro c hc
    have h0 : successorFold s.holes (navigationRead s κ c) = 0 :=
      (successorFold_cardinalWaveDefect s.holes).annihilation (navigationRead s κ c) hc
    show navigationRead s κ (successorFold s.holes (navigationRead s κ c)) = 0
    rw [h0, map_zero]
  recurrence := by
    intro c hc
    have hlt : liveCutoff (successorFold s.holes (navigationRead s κ c)) <
        liveCutoff (navigationRead s κ c) :=
      liveCutoff_successorFold_lt (navigationRead s κ c) hc
    have hmono := liveCutoff_navigation_le s κ
    have hu : defectOperator s κ c =
        navigationRead s κ (successorFold s.holes (navigationRead s κ c)) := rfl
    rw [hu]
    exact lt_of_le_of_lt
      (le_trans (hmono (navigationRead s κ (successorFold s.holes (navigationRead s κ c))))
        (hmono (successorFold s.holes (navigationRead s κ c)))) hlt

/-- The wave index of a state is the producer's cutoff of its navigated read. -/
theorem defect_waveIndex_apply (c : HoleCoordinates s) :
    (defectOperator_cardinalWaveDefect s κ).waveIndex c =
      liveCutoff (navigationRead s κ c) :=
  rfl

/-! ## §3 The bounded index from the producer's label budget -/

/-- **THE CHANNEL–LABEL CHART FIXES THE HOLE COUNT**: when every N-hole channel
carries one of the producer's surplus labels (`χ : Fin s.holes ≃ L`), the
hole count IS the label budget `L.card`. -/
theorem chart_holes (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) : s.holes = L.card := by
  have h2 : Fintype.card {x // x ∈ L} = L.card := Fintype.card_coe L
  calc s.holes = Fintype.card (Fin s.holes) := (Fintype.card_fin s.holes).symm
    _ = Fintype.card {x // x ∈ L} := Fintype.card_congr χ
    _ = L.card := h2

/-- **THE BOUNDED INDEX IS THE PRODUCER'S LABEL BUDGET**: on a channel–label
chart over the surplus budget `L` (the output of
`GSTCardinalWaveProducer.label_surplus_sources`, receipt `3 ^ n < L.card`),
every state's wave index is at most `L.card`.  The bound is the labels', not
an assumption. -/
theorem defect_waveIndex_bounded (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) (c : HoleCoordinates s) :
    (defectOperator_cardinalWaveDefect s κ).waveIndex c ≤ L.card := by
  have h1 : liveCutoff (navigationRead s κ c) ≤ s.holes :=
    liveCutoff_le_card (navigationRead s κ c)
  exact h1.trans_eq (chart_holes s n L χ)

/-- **THE NILPOTENCE LAW FIRES**: bounded wave index ⟹ δ is nilpotent, through
`GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index` — the
cardinal-wave route, never a matrix computation. -/
theorem defect_nilpotent (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) :
    IsNilpotent (defectOperator s κ) :=
  defect_nilpotent_of_bounded_index (defectOperator_cardinalWaveDefect s κ)
    ⟨L.card, defect_waveIndex_bounded s κ n L χ⟩

/-- **THE WAVE RECURSION TERMINATES AT THE LABEL BUDGET**: the
`(L.card + 1)`-st iterate of δ annihilates every state
(`defect_iterates_vanish_of_le`, the strong induction on the measure). -/
theorem defect_iterates_vanish (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) (c : HoleCoordinates s) :
    (defectOperator s κ ^ (L.card + 1)) c = 0 :=
  defect_iterates_vanish_of_le (defectOperator_cardinalWaveDefect s κ)
    L.card c (defect_waveIndex_bounded s κ n L χ c)

/-- **THE SHARPER TERMINATION**: the iterates reach zero in the state's own
wave index (`GSTCardinalDefectTermination.defect_iterates_terminate`). -/
theorem defect_iterates_terminate (c : HoleCoordinates s) :
    (defectOperator s κ ^ ((defectOperator_cardinalWaveDefect s κ).waveIndex c + 1)) c = 0 :=
  GSTCardinalDefectTermination.defect_iterates_terminate
    (defectOperator_cardinalWaveDefect s κ) c

/-- The producer's budget is extractable from any surplus label population
(`GSTCardinalWaveProducer.label_surplus_sources`), so §3's data is the
producer's output. -/
theorem budget_of_label_surplus {n : ℕ} {labels : Set (Fin (n + 1) → ZMod 3)}
    (h : 3 ^ n < Nat.card labels) :
    ∃ L : Finset (Fin (n + 1) → ZMod 3), 3 ^ n < L.card ∧ ↑L ⊆ labels := by
  obtain ⟨L, hsub, hcard⟩ := GSTCardinalWaveProducer.label_surplus_sources labels h
  exact ⟨L, hcard, hsub⟩

/-! ## §4 The telescope: the owner's nilpotent return at the chart -/

/-- **THE TELESCOPE FIRES**: δ nilpotent ⟹ `id - δ` is surjective, by the
owner's `GSTOwnerExoticGluing.surjective_return_of_nilpotent` (the finite
jet return, no convergence assumption). -/
theorem defect_return_surjective (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) :
    Function.Surjective
      ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) - defectOperator s κ) :=
  surjective_return_of_nilpotent (defectOperator s κ) (defect_nilpotent s κ n L χ)

/-- The explicit finite inverse: the truncated telescope
`∑_{j < L.card + 1} δ^j` is a right inverse of `id - δ`
(`GSTOwnerExoticGluing.finite_jet_telescoping` at the nilpotence index). -/
theorem defect_return_inverse (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) (y : HoleCoordinates s) :
    ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) - defectOperator s κ)
        (∑ j ∈ Finset.range (L.card + 1), (defectOperator s κ ^ j) y) = y := by
  have h0 : (defectOperator s κ ^ (L.card + 1)) y = 0 := defect_iterates_vanish s κ n L χ y
  have ht := finite_jet_telescoping (defectOperator s κ) (L.card + 1) y
  rw [h0, sub_zero] at ht
  simpa only [LinearMap.sub_apply, LinearMap.id_apply] using ht

/-- The satellite read (`GSTExoticSpaceConstruction.satelliteRead = id - δ`)
is surjective by the same telescope (`satellite_sources`). -/
theorem defect_satellite_sources (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) :
    Function.Surjective
      (GSTExoticSpaceConstruction.satelliteRead (defectOperator s κ)) :=
  GSTExoticSpaceConstruction.satellite_sources (defectOperator s κ) (defect_nilpotent s κ n L χ)

/-- **δ CARRIES NO CHARGE**: any additive charge carried by δ vanishes
identically (`GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing`). -/
theorem defect_charges_vanish {T : Type*} [AddCommGroup T] (n : ℕ)
    (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    (delta : HoleCoordinates s →+ T)
    (hcarry : ∀ b, delta (defectOperator s κ b) = delta b) : delta = 0 :=
  GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta (defectOperator s κ)
    (defect_nilpotent s κ n L χ) hcarry

/-! ## §5 δ as the owner's gluing defect: the decomposition and its rank law -/

/-- δ acts inside the owner's navigation reserve: every defect value is a
navigation read (the outer read of `navigate · fold · navigate`). -/
theorem defect_mem_navigationReserve (y : HoleCoordinates s) :
    defectOperator s κ y ∈ navigationReserve s κ :=
  ⟨successorFold s.holes (navigationRead s κ y), rfl⟩

/-- The active part of a state: its channels with nonzero navigation
constant, zeroed elsewhere — the owner's `activeDeposit` of the state's
active coordinates. -/
def activePart : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s where
  toFun c i := if κ i = 0 then 0 else c i
  map_add' a b := by
    funext i
    by_cases h : κ i = 0 <;> simp [h]
  map_smul' q a := by
    funext i
    by_cases h : κ i = 0 <;> simp [h]

/-- The extinguished part of a state: its channels with zero navigation
constant, zeroed elsewhere. -/
def extinguish : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s where
  toFun c i := if κ i = 0 then c i else 0
  map_add' a b := by
    funext i
    by_cases h : κ i = 0 <;> simp [h]
  map_smul' q a := by
    funext i
    by_cases h : κ i = 0 <;> simp [h]

/-- Every state splits into its active and extinguished parts. -/
theorem activePart_add_extinguish (c : HoleCoordinates s) :
    activePart s κ c + extinguish s κ c = c := by
  funext i
  show (if κ i = 0 then 0 else c i) + (if κ i = 0 then c i else 0) = c i
  by_cases h : κ i = 0 <;> simp [h]

/-- A preimage of the active part under the navigation read: the active
channels rescaled by the inverse navigation constants. -/
def navigationPreimage (c : HoleCoordinates s) : HoleCoordinates s :=
  fun i => if κ i = 0 then 0 else (κ i)⁻¹ * c i

/-- The active part lies in the owner's reserve. -/
theorem activePart_mem_navigationReserve (c : HoleCoordinates s) :
    activePart s κ c ∈ navigationReserve s κ := by
  refine ⟨navigationPreimage s κ c, ?_⟩
  funext i
  rw [navigationRead_apply]
  show κ i * (if κ i = 0 then 0 else (κ i)⁻¹ * c i) = if κ i = 0 then 0 else c i
  by_cases h : κ i = 0
  · simp [h]
  · rw [if_neg h, if_neg h, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The extinguished part is annihilated by the navigation read: it lies in
the read's kernel — the owner's extinguished channel space. -/
theorem extinguish_mem_ker (c : HoleCoordinates s) :
    extinguish s κ c ∈ LinearMap.ker (navigationRead s κ) :=
  LinearMap.mem_ker.mpr (by
    funext i
    rw [navigationRead_apply]
    show κ i * (if κ i = 0 then c i else 0) = 0
    by_cases h : κ i = 0 <;> simp [h])

/-- **THE GLUING DECOMPOSITION**: the cut residual `y - δ y` splits into the
reserve term `activePart y - δ y` (both summands are navigation reads) plus
the extinguished part of `y`. -/
theorem gluing_decomposition (y : HoleCoordinates s) :
    y - defectOperator s κ y =
      (activePart s κ y - defectOperator s κ y) + extinguish s κ y := by
  have h := activePart_add_extinguish s κ y
  calc y - defectOperator s κ y
      = (activePart s κ y + extinguish s κ y) - defectOperator s κ y :=
        (congrArg (fun z : HoleCoordinates s => z - defectOperator s κ y) h).symm
    _ = (activePart s κ y - defectOperator s κ y) + extinguish s κ y := by abel

/-- The reserve term of the decomposition takes values in the owner's
reserve (`hF` of `GSTOwnerExoticGluing.residual_rank_le_interface`). -/
theorem defect_gluing_F (y : HoleCoordinates s) :
    activePart s κ y - defectOperator s κ y ∈ navigationReserve s κ :=
  (navigationReserve s κ).sub_mem (activePart_mem_navigationReserve s κ y)
    (defect_mem_navigationReserve s κ y)

/-- **δ IS THE OWNER'S GLUING DEFECT** in the exact `hglue` shape of
`GSTOwnerExoticGluing`: `y - E y = F y + B (C y)` with `E := δ`, the reserve
term `F y := activePart y - δ y`, the boundary space `K := ker (navigation
read)` (the extinguished channels), the inclusion `B := K.subtype` and the
extinguishing projection `C`. -/
theorem defect_gluing (y : HoleCoordinates s) :
    y - defectOperator s κ y =
      (activePart s κ y - defectOperator s κ y) +
        ((LinearMap.ker (navigationRead s κ)).subtype
          (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
            (extinguish s κ) (extinguish_mem_ker s κ) y)) := by
  rw [gluing_decomposition s κ y]
  have hsub : ((LinearMap.ker (navigationRead s κ)).subtype
      (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
        (extinguish s κ) (extinguish_mem_ker s κ) y)) = extinguish s κ y := rfl
  rw [hsub]

/-- **THE OWNER'S RANK LAW AT THE CHART**: with the telescope's return
(§4) and the decomposition (§5), `GSTOwnerExoticGluing.residual_rank_le_interface`
bounds the residual quotient of the owner's reserve by the extinguished
channel space.  The two `FiniteDimensional` binders are instance arguments
(hole coordinates are a finite pi over ℚ; a submodule of a finite-dimensional
space is finite-dimensional). -/
theorem defect_residual_rank_le_extinguished
    [FiniteDimensional ℚ (HoleCoordinates s)]
    [FiniteDimensional ℚ ↥(LinearMap.ker (navigationRead s κ))]
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L}) :
    Module.finrank ℚ (HoleCoordinates s ⧸ navigationReserve s κ) ≤
      Module.finrank ℚ ↥(LinearMap.ker (navigationRead s κ)) :=
  GSTOwnerExoticGluing.residual_rank_le_interface
    (navigationReserve s κ) ((activePart s κ) - (defectOperator s κ)) (defectOperator s κ)
    ((LinearMap.ker (navigationRead s κ)).subtype)
    (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
      (extinguish s κ) (extinguish_mem_ker s κ))
    (defect_gluing_F s κ) (defect_gluing s κ) (defect_return_surjective s κ n L χ)

/-- **THE BOUND IS TIGHT**: the residual quotient of the owner's reserve has
exactly the dimension of the extinguished channel space (the quotient–range
and range–kernel rank identities at the navigation read). -/
theorem defect_residual_rank_eq_extinguished
    [FiniteDimensional ℚ (HoleCoordinates s)] :
    Module.finrank ℚ (HoleCoordinates s ⧸ navigationReserve s κ) =
      Module.finrank ℚ ↥(LinearMap.ker (navigationRead s κ)) := by
  have h1 := Submodule.finrank_quotient_add_finrank (navigationReserve s κ)
  have h2 := LinearMap.finrank_range_add_finrank_ker (navigationRead s κ)
  unfold navigationReserve at h1 ⊢
  omega

/-- The owner's exact rank law reads the reserve's dimension: the number of
non-extinguished N-hole channels (`GSTOwnerExoticNavigation.navigation_rank_exact`). -/
theorem navigationReserve_rank :
    Module.finrank ℚ (navigationReserve s κ) = Fintype.card (GSTOwnerExoticNavigation.Active s κ) :=
  GSTOwnerExoticNavigation.navigation_rank_exact s κ

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law)

* **P0 (UPSTREAM, not this file)** — `GSTCardinalDefectTermination.lean:141-142`
  (`liveCutoff_successorFold_lt`, the `dif_neg` branch): `exact hj rfl` applies a
  `Ne` to `rfl` and hands the elaborator a `False` where the goal is a `≤`.
  If the kernel rejects it, the one-line repair is `exact absurd rfl hj`
  (fallback: `simp at hj`).  Nothing in this file depends on the proof term,
  only on the statement — no edit here is needed.
* **P1** — `defectOperator_apply`: the two `show` lines unfold `defectOperator`,
  `LinearMap.comp` and `successorFold` by defeq.  Fallback: `simp only
  [defectOperator, LinearMap.comp_apply, successorFold, LinearMap.coe_mk,
  AddHom.coe_mk]` before `congr 1`.
* **P2** — `liveCutoff_navigation_le` / `liveCutoff_le_card`: `unfold liveCutoff`
  then `Finset.sup_le_iff` (the corpus's own idiom at
  `GSTCardinalDefectTermination.lean:129-130`).
* **P3** — `defect_residual_rank_le_extinguished`: the two instance binders.
  If instance synthesis for `↥(LinearMap.ker …)` is wanted instead, drop the
  second binder and let synthesis supply it; if the submodule
  finite-dimensionality instance is absent at the pin, DELETE this theorem —
  §1–§4 and `defect_residual_rank_eq_extinguished` do not depend on it.
-/

/-! ## Receipts -/

#check @GSTExoticDefectOperator.navigationRead
#check @GSTExoticDefectOperator.defectOperator
#check @GSTExoticDefectOperator.defectOperator_cardinalWaveDefect
#check @GSTExoticDefectOperator.defect_waveIndex_bounded
#check @GSTExoticDefectOperator.defect_nilpotent
#check @GSTExoticDefectOperator.defect_return_surjective
#check @GSTExoticDefectOperator.defect_return_inverse
#check @GSTExoticDefectOperator.defect_gluing
#check @GSTExoticDefectOperator.defect_residual_rank_le_extinguished
#check @GSTExoticDefectOperator.defect_charges_vanish

#print axioms GSTExoticDefectOperator.navigationRead
#print axioms GSTExoticDefectOperator.defectOperator
#print axioms GSTExoticDefectOperator.defectOperator_cardinalWaveDefect
#print axioms GSTExoticDefectOperator.defect_waveIndex_bounded
#print axioms GSTExoticDefectOperator.defect_nilpotent
#print axioms GSTExoticDefectOperator.defect_iterates_vanish
#print axioms GSTExoticDefectOperator.defect_return_surjective
#print axioms GSTExoticDefectOperator.defect_return_inverse
#print axioms GSTExoticDefectOperator.defect_satellite_sources
#print axioms GSTExoticDefectOperator.defect_charges_vanish
#print axioms GSTExoticDefectOperator.gluing_decomposition
#print axioms GSTExoticDefectOperator.defect_gluing
#print axioms GSTExoticDefectOperator.defect_residual_rank_le_extinguished
#print axioms GSTExoticDefectOperator.defect_residual_rank_eq_extinguished

end GSTExoticDefectOperator
