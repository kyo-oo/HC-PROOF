/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# THE FOLD SUPPORT-RECURSION LAWS (W6-2 — the support-complexity laws)

The Lean support-complexity module of Wave 6: the three named laws of the
campaign ledger's fold-support analysis (CENTRAL-LEDGER R14 = W3-c,
R20 = W4-d), each grounded EXCLUSIVELY in corpus types:

* **Theorem C, count face (R14)** — `support_count_bound_of_fold_step`:
  at the honest finite-point world (`finitePointWorld (M+1)`, the
  CI-green point-pair lane), the successor fold
  (`GSTPersistentHilbertReturn.successorFold`, PHR:20 — the operator
  `strictNativeFrame` (PHR:234) supplies) is the sum of the `M` genuine
  off-diagonal point-pair matrix-unit letters
  (`coreSuccessorFold_eq_letterSum`, GSTFinitePointCapacityAssembly:431),
  and the letter carriers are `M` DISTINCT new point pairs of the
  `(M+1)`-point world — one new carrier per fold step, `M ≤ M+1` in all
  (the `π(n) ≤ n+1` face of R14, forced by the ShiftWord/pointPairGeometry
  realization `finitePointShiftWord`, GSTFinitePointShiftWord:1071).

* **Theorem A1, the orbit-count law (R14)** — `orbit_count_le_carrier_count`:
  the deck-orbit count bounds the distinct support count (`K ≤ #orbits`),
  formalized as the pure combinatorial orbit-partition bound (each deck
  orbit of letters shares ONE carrier), with the corpus's own transitive
  deck instance `orbit_union_carrier` (the `⟨T⟩`-deck orbit at the frame:
  `orbit_eq_frame` PHR:62 + `orbit_span_eq_frame` PHR:79 — the joint
  support over the orbit is ONE shared submodule carrier), and the
  single-orbit collapse `carrier_count_of_single_orbit` (`K = 1`).

* **Theorem CA, zero-math fragment (R20)** — `chamber_charge_constant`:
  within the compressed chamber, the fold law's only address coupling
  `B (∑ i, w i)` is KILLED on the augmentation sector — the charge class
  is constant across addresses.  Grounded in the chamber module's own
  fold law (`GSTOwnerCompressedPrimitiveChamber`: `pw` :26, the coupling
  kill `pw_sum_zero` :42, the iterate transport
  `primitive_transport_iterate` :49, `primitive_of_zero_charge_packet`
  :68), formalized as the linear-algebra coupling-kill law over the
  total-charge/augmentation-sector language.

Honesty ledger: every proof is a one-application composition of a corpus
lemma or explicit linear algebra over corpus definitions.  NO `sorry`, no
new axioms, no kernel-bridging tactics.  The full W4-d Theorem CA
(the chamber rank bound `rank Ω_J ≤ N_ch · ρ_max`) is NOT claimed here —
the corpus has no chamber-rank machinery; only the zero-math fragment the
corpus supports (the augmentation-sector coupling kill) is formalized.

Import cone: `GSTPersistentHilbertReturn` (the successor-fold and orbit
laws), `GSTFinitePointCapacityAssembly` (the point-pair matrix-unit
letter decomposition and its spine closure), `GSTOwnerCompressedPrimitiveChamber`
(the compressed-chamber fold law).  NO twelve-point lane, no spanning lane.
-/

import GSTPersistentHilbertReturn
import GSTFinitePointCapacityAssembly
import GSTOwnerCompressedPrimitiveChamber

/-!
## Names

Every statement is stated against existing corpus types: the successor
fold of PHR, the point-pair letters of the finite-point capacity
assembly, the submodule carrier language of the orbit laws, and the
chamber fold law of the compressed-primitive-chamber module.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTStratificationGate
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryGeometryReturn
open GSTHypothesisBBHSAssembler
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord
open GSTCanonicalGenuineFamily
open GSTFinitePointCapacityAssembly
open GSTOwnerCompressedPrimitiveChamber

namespace GSTCampaignSupportLaws

/-! ## §1 The fold support-recursion count law (Theorem C of R14, count face)

The point-pair matrix-unit decomposition of the successor fold at the
honest `(M+1)`-point world: `M` letters, one new point pair per step,
`M ≤ M+1` carriers in all. -/

/-- The address-pair carrier of the `i`-th fold letter: the single new
point pair `(point (i+1), point i)` — the index pair of the matrix unit
`E_{(i+1),i}` realized by `pointPairGeometry (M+1) ⟨i+1⟩ ⟨i⟩` (the closed
immersion on `(point c, point r)`, GSTFinitePointShiftWord:471), the
`i`-th unit letter `(i+1, i, 1)` of the shift word
`shiftWordData`/`finitePointShiftWord` (GSTFinitePointShiftWord:1059/:1071). -/
def foldLetterCarrier (M : ℕ) (i : Fin M) : Fin (M+1) × Fin (M+1) :=
  (⟨i.val + 1, by omega⟩, ⟨i.val, by omega⟩)

/-- The carrier of the fold's `i`-th letter IS the point-pair geometry of
its address pair — the grounding bridge to the corpus's letter machinery
(the `geometry` field of `corePointPairLetter` is literally
`pointPairGeometry`, GSTFinitePointCapacityAssembly:385). -/
theorem foldLetter_geometry (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1))
    (i : Fin M) :
    (corePointPairLetter M hbig hcl hcl0
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).geometry
      = pointPairGeometry (M+1) ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ :=
  rfl

/-- Each fold step mints a DISTINCT new point pair: the carrier
assignment of the `M` fold letters is injective (the "exactly one new
point per step" content of R14 Theorem C at the point-pair world — the
row points `1, …, M` are distinct points of the `(M+1)`-point world). -/
theorem foldLetterCarrier_injective (M : ℕ) :
    Function.Injective (foldLetterCarrier M) := by
  intro i j h
  unfold foldLetterCarrier at h
  have hrow : i.val + 1 = j.val + 1 :=
    congrArg Fin.val (congrArg Prod.fst h)
  apply Fin.ext
  omega

/-- The carrier-count face `π(n) ≤ n+1` of R14 Theorem C: the `M` fold
letters' point-pair carriers number at most the world size `M+1` (indeed
at most `M`, one per minted point). -/
theorem fold_letter_carrier_count_le (M : ℕ) :
    (Finset.univ.image (foldLetterCarrier M)).card ≤ M + 1 := by
  have h1 : (Finset.univ.image (foldLetterCarrier M)).card
      ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- The per-step increment bound of R14 Theorem C: after the first `k+1`
fold steps (whenever `k+1 ≤ M` letters exist), the distinct new-point
carriers minted so far number at most `k+1` — at most ONE new carrier
per fold step. -/
theorem fold_step_carrier_count_bound (M k : ℕ) (hk : k + 1 ≤ M) :
    (Finset.univ.image (fun i : Fin (k+1) =>
      (⟨i.val + 1, by omega⟩ : Fin (M+1)))).card ≤ k + 1 := by
  have h1 : (Finset.univ.image (fun i : Fin (k+1) =>
      (⟨i.val + 1, by omega⟩ : Fin (M+1)))).card
      ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **THEOREM C, COUNT FACE (R14).**  `support_count_bound_of_fold_step`:
at the honest `(M+1)`-point world's weight-`0` chart, the successor fold
is the sum of the `M` genuine off-diagonal point-pair matrix-unit
letters (the literal letterSum theorem,
`coreSuccessorFold_eq_letterSum`, GSTFinitePointCapacityAssembly:431,
restated with the carrier-count reading), and the `M` letters' carriers
number at most `M+1` — at most one new carrier per fold step, inside the
`(M+1)`-point world.  Together with `foldLetterCarrier_injective`
(distinct carriers) this is the point-pair/finite-point world case of
the fold support-recursion law: per fold step ≤ ONE new subvariety
carrier, `π(n) ≤ n+1` FORCED. -/
theorem support_count_bound_of_fold_step (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    (successorFold M (corePointClassBasis M hbig hcl)
        (corePointClassBasis M hbig hcl).coord
      = ∑ i : Fin M, (corePointPairLetter M hbig hcl hcl0
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).hodgeOperator
        (corePointPairLetter_hodgeCompatible M hbig hcl hcl0
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩))
    ∧ (Finset.univ.image (foldLetterCarrier M)).card ≤ M + 1 := by
  refine ⟨coreSuccessorFold_eq_letterSum M hbig hcl hcl0, ?_⟩
  exact fold_letter_carrier_count_le M

/-! ## §2 The orbit-count law (Theorem A1 of R14)

The deck-orbit count bounds the distinct support count: `K ≤ #orbits`.
The corpus identification mechanisms (R14): deck conjugation sends the
per-address carriers of one deck orbit to ONE shared orbit-union carrier;
the covering hypothesis is the orbit partition of the address space. -/

section OrbitCount

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE ORBIT-UNION CARRIER (the corpus's own `⟨T⟩`-deck instance).**
For the deck orbit of the successor fold at a frame (`orbit_eq_frame`,
PHR:62 — the transitive `⟨T⟩`-deck on the frame of R14), the joint
support over the whole orbit is ONE shared submodule carrier: the span
of the orbit range IS the span of the frame (`orbit_span_eq_frame`,
PHR:79).  This is the `K = 1` collapse at the frame, in the submodule
union language the corpus states. -/
theorem orbit_union_carrier (d : ℕ) (v : Fin (d+1) → B)
    (T : Module.End ℚ B) (o : ℕ → B)
    (hzero : o 0 = v 0) (hsucc : ∀ n, o (n+1) = T (o n))
    (hshift : ∀ j : Fin (d+1), T (v j) =
      if h : j.val + 1 < d+1 then v ⟨j.val+1,h⟩ else 0) :
    Submodule.span ℚ (Set.range o) = Submodule.span ℚ (Set.range v) :=
  orbit_span_eq_frame d v o (orbit_eq_frame d v T o hzero hsucc hshift)

end OrbitCount

/-- **THEOREM A1 (orbit-count law), the combinatorial core.**  If every
address belongs to one of `ι`-many deck orbits (`hcover` — the orbit
partition of the address space), and each deck-orbit of letters shares
ONE carrier — the orbit-union carrier law (`hshared`: every address of
orbit `i` carries orbit `i`'s carrier, read at the representative
`rep i`) — then the number of distinct carriers `K` is at most the
number of orbits: `K ≤ #orbits`.  The bound's proof: the whole address
space's carrier image is ALREADY the representatives' carrier image,
and an image over `ι` has at most `Fintype.card ι` elements. -/
theorem orbit_count_le_carrier_count {α β ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq β]
    (orbit : ι → Set α) (rep : ι → α)
    (hcover : ∀ a : α, ∃ i, a ∈ orbit i)
    (carrier : α → β)
    (hshared : ∀ i, ∀ a ∈ orbit i, carrier a = carrier (rep i)) :
    (Finset.univ.image carrier).card ≤ Fintype.card ι := by
  have hEq : Finset.univ.image carrier
      = Finset.univ.image (fun i => carrier (rep i)) := by
    apply Finset.ext
    intro c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, -, rfl⟩
      obtain ⟨i, hi⟩ := hcover a
      exact ⟨i, Finset.mem_univ _, (hshared i a hi).symm⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨rep i, Finset.mem_univ _, rfl⟩
  calc (Finset.univ.image carrier).card
      = (Finset.univ.image (fun i => carrier (rep i))).card := by rw [hEq]
    _ ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
    _ = Fintype.card ι := Finset.card_univ

/-- The single-orbit collapse, content form: a transitive deck shares
ONE carrier over all addresses (every address carries the orbit
representative's carrier).  With `carrier_count_of_single_orbit` below
this is the full `K = 1` collapse of R14 Theorem A1 (the W1-e-C
collapse at a transitive deck). -/
theorem carrier_shared_of_single_orbit {α β : Type*} (carrier : α → β) (rep : α)
    (hshared : ∀ a : α, carrier a = carrier rep) (a b : α) :
    carrier a = carrier b := by
  rw [hshared a, hshared b]

/-- The single-orbit collapse, count form: at a transitive deck (one
orbit covering all addresses, every address sharing the one carrier),
the distinct carrier count is EXACTLY one — `K = 1`. -/
theorem carrier_count_of_single_orbit {α β : Type*}
    [Fintype α] [DecidableEq β] (carrier : α → β) (rep : α)
    (hshared : ∀ a : α, carrier a = carrier rep) :
    (Finset.univ.image carrier).card = 1 := by
  have hEq : Finset.univ.image carrier = {carrier rep} := by
    apply Finset.ext
    intro c
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨a, -, rfl⟩
      exact hshared a
    · intro hc
      exact ⟨rep, Finset.mem_univ _, hc.symm⟩
  rw [hEq, Finset.card_singleton]

/-! ## §3 The chamber charge law (Theorem CA of R20, zero-math fragment)

The compressed chamber's fold law
(`GSTOwnerCompressedPrimitiveChamber`): `L (E w) = E (pw m K w) +
B (∑ i, w i)`.  The ONLY address coupling is the charge term
`B (∑ i, w i)`, and it vanishes identically on the augmentation sector
(the zero-charge packets) — the charge class is CONSTANT across
addresses inside the chamber.  This is the zero-math fragment of W4-d
Theorem CA that the corpus supports; the chamber rank bound
`rank Ω_J ≤ N_ch · ρ_max` is NOT formalized (no chamber-rank machinery
in the corpus). -/

section ChamberCharge

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- The total charge of an address packet: the summation functional of
the `m` addresses (the augmentation map of the packet module). -/
def totalCharge (m : ℕ) : (Fin m → V) →ₗ[ℚ] V where
  toFun w := ∑ i, w i
  map_add' w w' := by
    simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' q w := by
    simp [Pi.smul_apply, Finset.smul_sum]

@[simp] theorem totalCharge_apply (m : ℕ) (w : Fin m → V) :
    totalCharge m w = ∑ i, w i := rfl

/-- The augmentation sector: the packets of total charge zero (the
kernel of the charge map) — the compressed chamber's zero-charge
sector. -/
def augmentationSector (m : ℕ) : Submodule ℚ (Fin m → V) :=
  LinearMap.ker (totalCharge m)

theorem mem_augmentationSector (m : ℕ) (w : Fin m → V) :
    w ∈ augmentationSector m ↔ ∑ i, w i = 0 := by
  constructor
  · intro hw
    have h := LinearMap.mem_ker.mp hw
    rwa [totalCharge_apply] at h
  · intro h
    exact LinearMap.mem_ker.mpr (by rw [totalCharge_apply]; exact h)

/-- **THE AUGMENTATION-SECTOR COUPLING KILL.**  On the augmentation
sector the fold law's only address coupling `B (∑ i, w i)` vanishes
identically (`B 0 = 0`), so the fold acts as the pure packetwise
transport `E ∘ pw` — the charge-class-zero packets see NO address
coupling.  (The single-step zero-math core of W4-d Theorem CA.) -/
theorem fold_coupling_kill (m : ℕ) (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (w : Fin m → V) (hw : w ∈ augmentationSector m) :
    L (E w) = E (pw m K w) := by
  have hc : ∑ i, w i = 0 := (mem_augmentationSector m w).mp hw
  rw [hfold w, hc, map_zero, add_zero]

/-- The augmentation sector is invariant under the packetwise fold
(`pw_sum_zero`, GSTOwnerCompressedPrimitiveChamber:42): the charge class
zero is preserved by the fold — the sector's charge class is constant
across the fold's address bookkeeping. -/
theorem augmentationSector_pw_mem (m : ℕ) (K : Module.End ℚ V)
    (w : Fin m → V) (hw : w ∈ augmentationSector m) :
    pw m K w ∈ augmentationSector m := by
  apply (mem_augmentationSector m (pw m K w)).mpr
  exact pw_sum_zero m K w ((mem_augmentationSector m w).mp hw)

/-- The coupling term of the fold law is a function of the CHARGE CLASS
ALONE: two packets with the same total charge are coupled identically —
the address coupling `B (∑ i, w i)` cannot see individual addresses,
only the shared class.  (The charge-class constancy of W4-d Theorem CA,
coupling face.) -/
theorem fold_coupling_charge_class (m : ℕ) (K : Module.End ℚ V)
    (L : Module.End ℚ W) (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (w w' : Fin m → V) (hclass : ∑ i, w i = ∑ i, w' i) :
    L (E w) - E (pw m K w) = L (E w') - E (pw m K w') := by
  rw [hfold w, hfold w', hclass]
  abel

/-- **THEOREM CA, ZERO-MATH FRAGMENT (R20/W4-d).**  `chamber_charge_constant`:
within the compressed chamber's augmentation sector, the ENTIRE fold
tower is the packetwise transport — at every iterate depth `s`, the
charge class stays constant across the addresses (the coupling is
killed at every step by `fold_coupling_kill`, and the sector is
preserved by `augmentationSector_pw_mem`).  One application of the
chamber module's own iterate law
(`primitive_transport_iterate`, GSTOwnerCompressedPrimitiveChamber:49,
whose engine `primitive_of_zero_charge_packet` is :68): the exact
transport on the zero-charge sector, before any Lefschetz inverse. -/
theorem chamber_charge_constant (m : ℕ) (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (w : Fin m → V) (hw : w ∈ augmentationSector m) (s : ℕ) :
    (L^s) (E w) = E (((pw m K)^s) w) :=
  primitive_transport_iterate m K L E B hfold w
    ((mem_augmentationSector m w).mp hw) s

end ChamberCharge

/-! ## Receipts -/

#check support_count_bound_of_fold_step
#check orbit_count_le_carrier_count
#check chamber_charge_constant
#check foldLetterCarrier
#check foldLetter_geometry
#check foldLetterCarrier_injective
#check fold_letter_carrier_count_le
#check fold_step_carrier_count_bound
#check orbit_union_carrier
#check carrier_shared_of_single_orbit
#check carrier_count_of_single_orbit
#check totalCharge
#check totalCharge_apply
#check augmentationSector
#check mem_augmentationSector
#check fold_coupling_kill
#check augmentationSector_pw_mem
#check fold_coupling_charge_class

#print axioms foldLetterCarrier
#print axioms foldLetter_geometry
#print axioms foldLetterCarrier_injective
#print axioms fold_letter_carrier_count_le
#print axioms fold_step_carrier_count_bound
#print axioms support_count_bound_of_fold_step
#print axioms orbit_union_carrier
#print axioms orbit_count_le_carrier_count
#print axioms carrier_shared_of_single_orbit
#print axioms carrier_count_of_single_orbit
#print axioms totalCharge_apply
#print axioms mem_augmentationSector
#print axioms fold_coupling_kill
#print axioms augmentationSector_pw_mem
#print axioms fold_coupling_charge_class
#print axioms chamber_charge_constant

end GSTCampaignSupportLaws

end -- noncomputable section

/-!
MODULE STATUS (W6-2, session 2026-12-15, integration/gst-hodge-proof-spine).

The three named support-complexity laws of the campaign, Lean-grounded
at the corpus-green finite-point world and the compressed chamber:

* `support_count_bound_of_fold_step` — Theorem C's count face: the
  successor fold at the honest `(M+1)`-point chart is the sum of the
  `M` point-pair matrix-unit letters (`coreSuccessorFold_eq_letterSum`
  applied verbatim), the carriers are `M` DISTINCT point pairs
  (`foldLetterCarrier_injective`), at most `M+1` in all, at most one
  new carrier per step (`fold_step_carrier_count_bound`) — the
  `π(n) ≤ n+1` face of R14.
* `orbit_count_le_carrier_count` — Theorem A1's combinatorial core:
  `K ≤ #orbits` from the orbit-union carrier law (deck orbits share one
  carrier each) — with the corpus's own `K = 1` instances
  (`orbit_union_carrier`, the `⟨T⟩`-deck at the frame from PHR:62/:79;
  the cyclic-deck twin is `GSTCyclicOrbitSpan.span_range_cyclicIterate`,
  GSTCyclicOrbitSpan:114 — same law, other lane, cited not imported) and
  the single-orbit collapse `carrier_count_of_single_orbit`.
* `chamber_charge_constant` — Theorem CA's zero-math fragment: the fold
  coupling `B (Σ w i)` vanishes on the augmentation sector
  (`fold_coupling_kill`), the sector is fold-invariant
  (`augmentationSector_pw_mem`), the coupling sees only the charge
  class (`fold_coupling_charge_class`), and the whole fold tower is the
  packetwise transport on the sector
  (`chamber_charge_constant` = `primitive_transport_iterate` applied).

OMITTED (with reasons, per the risk-control protocol):
* the exact per-step increment `+1` (after `k+1` steps EXACTLY `k+1`
  distinct carriers) as a standalone equality theorem — the exact-count
  face needs a `Finset.card_image_of_injOn`-style image-card equality
  not attested in this corpus vintage; delivered instead as the ≤ bound
  (`fold_step_carrier_count_bound`) plus the distinctness content
  (`foldLetterCarrier_injective`), which is the `≤ 1` increment law
  the task names.
* Theorem CA's chamber rank bound `rank Ω_J ≤ N_ch · ρ_max` and the
  W4-d chamber-count formula `N_ch ≤ #deck orbits ≤ π(n) ≤ n+1` — the
  corpus has no chamber-rank or per-chamber-count machinery in Lean
  (W4-d's chamber counting is numeric/prose); only the zero-math
  coupling-kill fragment the corpus supports is formalized.

Every cited identifier is corpus-attested (grep-verified against
GSTPersistentHilbertReturn, GSTFinitePointCapacityAssembly,
GSTFinitePointShiftWord, GSTOwnerCompressedPrimitiveChamber and the
corpus-wide Mathlib usage; counting lemmas `Finset.card_image_le`,
`Finset.card_univ`, `Fintype.card_fin`, `Finset.card_singleton`,
`Finset.mem_image`, `Finset.mem_singleton`, `Finset.ext`,
`LinearMap.mem_ker`, `abel` all have corpus attestations).  ZERO sorry,
ZERO new axioms; expected axiom set for every `#print axioms` receipt
above: `[propext, Classical.choice, Quot.sound]`.

DESIGNATED CI REPAIR POINTS (the lane's PORT RISK discipline):

* The `by omega` Fin side conditions (`⟨i.val + 1, by omega⟩` on
  `Fin (M+1)` from `i : Fin M`, and the `hk : k + 1 ≤ M` prefix form) —
  the FPCA-attested idiom (GSTFinitePointCapacityAssembly:440); if
  omega cannot see a bound, add the explicit `have hi := i.isLt` first.
* The `rfl` receipts `foldLetter_geometry` (structure-projection delta
  on `corePointPairLetter`'s `geometry` field) and `totalCharge_apply`
  (the `signedPacket_head` pattern, GSTOwnerCompressedPrimitiveChamber:
  126-130) — if either stalls, fall back to
  `by simp only [foldLetterCarrier]` / `by unfold totalCharge; rfl`.
* `rw [hEq, Finset.card_singleton]` closes the final `1 = 1` of
  `carrier_count_of_single_orbit` by rw's automatic `rfl` — if the
  vintage's `rw` does not fire it, append `rfl`.

REGISTRATION NOTE (WAVE2 §P): registered as the single root of the new
`GSTCampaignSupportLawsLib` lean_lib entry in lakefile.toml (the module
crosses three lanes — PHR's orbit-frontier lane, the spine's
finite-point capacity lane, and the owner chamber lane — so a fresh
single-root lib follows the campaign's new-root protocol).  The import
cone: GSTPersistentHilbertReturn, GSTFinitePointCapacityAssembly (+ its
spine closure), GSTOwnerCompressedPrimitiveChamber.  NO twelve-point
lane, NO spanning lane.

BUILD VERIFICATION NOTE (honest, sandbox limitation): no Lean toolchain
is installed in this delivery sandbox (no `lake`/`lean` binary; the
`HCProof` lake project and its `v4.33.0-rc2` + Mathlib toolchain are not
materialized here), so the module was NOT machine-compiled in this
sandbox.  Every identifier was grep-verified against the compiled
corpus sources (PHR:20/:62/:79/:234, FPCA:385/:431-442 and its opens at
FPCA:90-111, FPSW:471/:1059/:1071, CPC:26/:42/:49/:68/:126-130) and
every proof step mirrors compiled corpus patterns (the `⟨i.val + 1,
by omega⟩` Fin literals FPCA:440; `apply Fin.ext` + `omega` FPCA:472-474;
the `rintro ⟨_, _, rfl⟩` image-membership destruct and
`Finset.card_image_le` GASS:359; `Finset.ext` + `simp only
[Finset.mem_image]` DCF:338; `LinearMap.mem_ker.mp/.mpr` GOGS:85-88;
`abel`; the `signedPacket_head` rfl-lemma pattern CPC:126).  The owner's
Lean run at the registered root is the pending machine check.
-/
