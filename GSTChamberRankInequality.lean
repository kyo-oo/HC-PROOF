/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# THE CHAMBER RANK INEQUALITY (W4-d Theorem CA — the omitted inequality, repaired)

Audit DEFECT 3, part 2.  The prior campaign's `GSTCampaignSupportLaws.lean`
header admitted: "The full W4-d Theorem CA (the chamber rank bound
`rank Ω_J ≤ N_ch · ρ_max`) is NOT claimed here — the corpus has no
chamber-rank machinery".  This module BUILDS that machinery, entirely in the
chamber module's own language (`GSTOwnerCompressedPrimitiveChamber`: the
packetwise fold `pw` :26, the coupling kill `pw_sum_zero` :42, the iterate
transport `primitive_transport_iterate` :49), and proves the bound.

The chamber datum (chamber:49-52): ℚ-vector spaces `V W`, a fold law

  `hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i)`

with coupling map `B : V →ₗ[ℚ] W`.  The ONLY address coupling of the fold is
the charge term `B (∑ i, w i)`: a function of the total packet charge alone.
The chamber charge (obstruction) map is therefore

  `Omega m B := B.comp (sumMap m) : (Fin m → V) →ₗ[ℚ] W`,
  `sumMap m w = ∑ i, w i`.

What is proven:

* **One chamber (`rho_max` face).**  `Omega` annihilates the augmentation
  (zero-charge) sector `augmentation m = ker (sumMap m)` and factors through
  the quotient by it (`Omega_factorization`, `range_liftQ`); consequently
  `finrank (range Omega) ≤ finrank (range B)` (`Omega_rank_le`), with the exact
  rank accounting `rank Ω + rank ker Ω̄ = rank (domain ⧸ augmentation)`
  (`chamber_charge_rank_accounting`) — the chamber analogue of the rational
  prototype `canonical_charge_rank` (GSTOwnerBottSupportLanding:533).  For a
  nonempty chamber the bound is SHARP: `range (Omega (n+1) B) = range B`
  (`Omega_range_eq`).

* **The `N_ch` face (multi-chamber).**  For a chamber decomposition — a finite
  family of chamber sectors `J : ι → Submodule ℚ (Fin m → V)` covering the
  packet domain (`⨆ i, J i = ⊤`) — the general lemma
  `rank_le_sum_of_spanning_family` gives
  `finrank (range f) ≤ ∑ i, finrank (range (f ∘ J i))`, hence the packaged
  chamber rank bound (`chamber_rank_bound`)

    `finrank (range (Omega m B)) ≤ Fintype.card ι * rho_max`,

  i.e. `rank Ω_J ≤ N_ch · ρ_max` with `N_ch = card ι` and `ρ_max` any uniform
  bound on the per-chamber restricted charge ranks.  The coupling rank is
  always an admissible `ρ_max` (`chamber_rank_bound_of_coupling`).

* **The K3-square face (`N_ch = 1`).**  For a singleton index
  (`Subsingleton ι` + `Nonempty ι`) the bound reads
  `finrank (range Omega) ≤ rho_max` (`chamber_rank_bound_of_singleton`).

* **Transport consistency (route A).**  The exact one-step law
  `Omega (pw m K w) = B (K (∑ i, w i))` (`charge_transport_law`); invariance of
  the charge under every coupling-preserving root operation
  (`charge_transport_invariant_of_fixed`, iterated in
  `charge_transport_iterate_invariant_of_fixed`); and on the zero-charge
  sector — the sector the chamber's own transport law preserves — the charge
  of every transported packet is zero, at every orbit depth
  (`charge_transport_invariant`, `zero_charge_orbit_charge_zero`,
  `Omega_augmentation_range_eq_bot`, `Omega_augmentation_rank_zero`).  So the
  per-chamber charge rank is the rank of the coupling's restriction and does
  NOT grow with the orbit size.

Honesty ledger: every proof is elementary linear algebra over corpus
definitions plus verified Mathlib v4.33.0-rc2 lemmas.  NO `sorry`, no new
axioms, no kernel-bridging tactics.

Import cone: `GSTOwnerCompressedPrimitiveChamber` (the fold law) and Mathlib.
-/

import GSTOwnerCompressedPrimitiveChamber
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators

namespace GSTChamberRankInequality

open GSTOwnerCompressedPrimitiveChamber

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-! ## The chamber charge datum -/

/-- The packet charge-sum (augmentation) map of the `m`-address chamber:
the total charge `∑ i, w i` of an address packet. -/
def sumMap (m : ℕ) : (Fin m → V) →ₗ[ℚ] V where
  toFun w := ∑ i, w i
  map_add' w w' := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' q w := by
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem sumMap_apply (m : ℕ) (w : Fin m → V) :
    sumMap m w = ∑ i, w i := rfl

/-- The augmentation sector of the chamber: the packets of total charge
zero (the kernel of the charge-sum map) — the compressed chamber's
zero-charge sector on which the fold law's coupling term dies. -/
def augmentation (m : ℕ) : Submodule ℚ (Fin m → V) :=
  LinearMap.ker (sumMap m)

theorem mem_augmentation (m : ℕ) (w : Fin m → V) :
    w ∈ augmentation m ↔ ∑ i, w i = 0 := by
  constructor
  · intro hw
    have h := LinearMap.mem_ker.mp hw
    rwa [sumMap_apply] at h
  · intro h
    exact LinearMap.mem_ker.mpr (by rw [sumMap_apply]; exact h)

/-- **The chamber charge (obstruction) map.**  The natural charge readout of a
packet through the fold law's coupling `B : V →ₗ[ℚ] W`:
`Omega m B w = B (∑ i, w i)`.  This is the only address coupling of the
chamber fold (`hfold : L (E w) = E (pw m K w) + B (∑ i, w i)`). -/
def Omega (m : ℕ) (B : V →ₗ[ℚ] W) : (Fin m → V) →ₗ[ℚ] W :=
  B.comp (sumMap m)

@[simp] theorem Omega_apply (m : ℕ) (B : V →ₗ[ℚ] W) (w : Fin m → V) :
    Omega m B w = B (∑ i, w i) := rfl

/-- The coupling kills the zero-charge sector: the charge of a packet of
total charge zero is zero (`B 0 = 0`). -/
theorem Omega_of_zero_charge (m : ℕ) (B : V →ₗ[ℚ] W) (w : Fin m → V)
    (h : ∑ i, w i = 0) : Omega m B w = 0 := by
  rw [Omega_apply, h, map_zero]

/-- The augmentation sector lies in the kernel of the charge map: the
charge map is constant on augmentation cosets, i.e. it is determined by ONE
representative packet of each zero-charge class. -/
theorem augmentation_le_ker_Omega (m : ℕ) (B : V →ₗ[ℚ] W) :
    augmentation m ≤ LinearMap.ker (Omega m B) := by
  intro w hw
  exact LinearMap.mem_ker.mpr (Omega_of_zero_charge m B w ((mem_augmentation m w).mp hw))

/-- **Factorization through the augmentation quotient.**  The chamber charge
map is the quotient map followed by the induced charge map on
`(Fin m → V) ⧸ augmentation m`: `Ω = Ω̄ ∘ mkQ`. -/
theorem Omega_factorization (m : ℕ) (B : V →ₗ[ℚ] W) :
    ((augmentation m).liftQ (Omega m B) (augmentation_le_ker_Omega m B)).comp
      (augmentation m).mkQ = Omega m B :=
  Submodule.liftQ_mkQ (augmentation m) (Omega m B) (augmentation_le_ker_Omega m B)

/-- The induced charge map on the augmentation quotient has exactly the
range of the chamber charge map. -/
theorem Omega_liftQ_range (m : ℕ) (B : V →ₗ[ℚ] W) :
    LinearMap.range ((augmentation m).liftQ (Omega m B) (augmentation_le_ker_Omega m B)) =
      LinearMap.range (Omega m B) :=
  Submodule.range_liftQ (augmentation m) (Omega m B) (augmentation_le_ker_Omega m B)

/-- **Exact chamber rank accounting.**  The rank of the chamber charge plus
the rank of the kernel of its induced quotient map equals the rank of the
packet domain modulo the zero-charge sector — the chamber form of the
rational prototype `canonical_charge_rank` (GSTOwnerBottSupportLanding:533):
the charge rank counts only the classes NOT already killed by the coupling. -/
theorem chamber_charge_rank_accounting [FiniteDimensional ℚ V] (m : ℕ)
    (B : V →ₗ[ℚ] W) :
    Module.finrank ℚ (LinearMap.range (Omega m B)) +
      Module.finrank ℚ (LinearMap.ker
        ((augmentation m).liftQ (Omega m B) (augmentation_le_ker_Omega m B))) =
    Module.finrank ℚ ((Fin m → V) ⧸ augmentation m) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((augmentation m).liftQ (Omega m B) (augmentation_le_ker_Omega m B))
  rw [Omega_liftQ_range m B] at h
  exact h

/-- Two packets of equal total charge have equal chamber charge: the charge
map sees only the charge class, never the individual addresses. -/
theorem Omega_constant_of_same_charge (m : ℕ) (B : V →ₗ[ℚ] W)
    (w w' : Fin m → V) (h : ∑ i, w i = ∑ i, w' i) :
    Omega m B w = Omega m B w' := by
  rw [Omega_apply, Omega_apply, h]

/-! ## The one-chamber rank bound (`rho_max` face) -/

/-- The range of the chamber charge map is contained in the range of the
coupling: `Omega = B ∘ sumMap`. -/
theorem Omega_range_le (m : ℕ) (B : V →ₗ[ℚ] W) :
    LinearMap.range (Omega m B) ≤ LinearMap.range B := by
  intro x hx
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hx
  exact LinearMap.mem_range.mpr ⟨sumMap m w, rfl⟩

/-- **The honest one-chamber core of `rank Ω_J ≤ ρ_max`.**  The charge rank
of a chamber is at most the rank of the coupling `B`. -/
theorem Omega_rank_le [FiniteDimensional ℚ V] (m : ℕ) (B : V →ₗ[ℚ] W) :
    Module.finrank ℚ (LinearMap.range (Omega m B)) ≤
      Module.finrank ℚ (LinearMap.range B) :=
  Submodule.finrank_mono (Omega_range_le m B)

/-- A packet carrying its whole charge at the head address. -/
def headPacket (n : ℕ) (v : V) : Fin (n+1) → V :=
  Fin.cases v (fun _ => (0 : V))

@[simp] theorem headPacket_zero (n : ℕ) (v : V) : headPacket n v 0 = v := rfl

@[simp] theorem headPacket_succ (n : ℕ) (v : V) (i : Fin n) :
    headPacket n v i.succ = (0 : V) := rfl

theorem headPacket_charge (n : ℕ) (v : V) : ∑ i, headPacket n v i = v := by
  rw [Fin.sum_univ_succ]
  simp

/-- In a nonempty chamber the charge-sum map is surjective. -/
theorem sumMap_surjective (n : ℕ) : Function.Surjective (sumMap (n+1)) :=
  fun v => ⟨headPacket n v, by rw [sumMap_apply]; exact headPacket_charge n v⟩

/-- **Sharpness for a nonempty chamber.**  The chamber charge map has EXACTLY
the range of the coupling: `rank Ω_J = rank B`.  So `ρ_max = rank B` is the
optimal per-chamber charge rank, and the bound `Omega_rank_le` is an
equality whenever the chamber has an address. -/
theorem Omega_range_eq (n : ℕ) (B : V →ₗ[ℚ] W) :
    LinearMap.range (Omega (n+1) B) = LinearMap.range B := by
  apply le_antisymm (Omega_range_le _ _)
  intro x hx
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
  refine LinearMap.mem_range.mpr ⟨headPacket n v, ?_⟩
  rw [Omega_apply, headPacket_charge]

/-- Rank form of the sharpness theorem. -/
theorem Omega_rank_eq [FiniteDimensional ℚ V] (n : ℕ) (B : V →ₗ[ℚ] W) :
    Module.finrank ℚ (LinearMap.range (Omega (n+1) B)) =
      Module.finrank ℚ (LinearMap.range B) := by
  rw [Omega_range_eq n B]

/-! ## The `N_ch` face: rank bounds by a spanning family of chambers -/

section SpanningFamily

variable {D : Type*} [AddCommGroup D] [Module ℚ D]

/-- The image of a submodule is the range of the restricted map. -/
theorem map_eq_range_comp_subtype (f : D →ₗ[ℚ] W) (p : Submodule ℚ D) :
    Submodule.map f p = LinearMap.range (f.comp p.subtype) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact LinearMap.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩
  · intro hx
    obtain ⟨⟨y, hy⟩, rfl⟩ := LinearMap.mem_range.mp hx
    exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩

/-- The range of a map on a domain covered by a family of submodules is the
supremum of the ranges of its restrictions to the members. -/
theorem range_eq_iSup_restricted_range {ι : Type*} (f : D →ₗ[ℚ] W)
    (J : ι → Submodule ℚ D) (hspan : ⨆ i, J i = ⊤) :
    LinearMap.range f = ⨆ i, LinearMap.range (f.comp (J i).subtype) := by
  rw [← Submodule.map_top f, ← hspan, Submodule.map_iSup]
  simp only [map_eq_range_comp_subtype]

/-- The rank of a finite supremum of submodules is at most the sum of the
ranks (induction over the index finset with the two-term bound
`Submodule.finrank_add_le_finrank_add_finrank`). -/
theorem finrank_iSup_le_sum [FiniteDimensional ℚ D] {ι : Type*} [Fintype ι]
    (S : ι → Submodule ℚ D) :
    Module.finrank ℚ (⨆ i, S i) ≤ ∑ i, Module.finrank ℚ (S i) := by
  classical
  have key : ∀ s : Finset ι,
      Module.finrank ℚ (s.sup S) ≤ ∑ i ∈ s, Module.finrank ℚ (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank (S a) (s.sup S)).trans
        (Nat.add_le_add le_rfl ih)
  have hsup : (Finset.univ : Finset ι).sup S = ⨆ i, S i := by
    rw [Finset.sup_eq_iSup]
    exact le_antisymm
      (iSup_le fun i => iSup_le fun _ => le_iSup_of_le i le_rfl)
      (iSup_le fun i => le_iSup_of_le i (le_iSup_of_le (Finset.mem_univ i) le_rfl))
  rw [← hsup]
  exact key Finset.univ

/-- **Rank bound by a spanning family.**  If the chamber sectors `J i` cover
the domain (`⨆ i, J i = ⊤`), the rank of `f` is at most the sum of the ranks
of its restrictions to the sectors. -/
theorem rank_le_sum_of_spanning_family [FiniteDimensional ℚ D] {ι : Type*} [Fintype ι]
    (f : D →ₗ[ℚ] W) (J : ι → Submodule ℚ D) (hspan : ⨆ i, J i = ⊤) :
    Module.finrank ℚ (LinearMap.range f) ≤
      ∑ i, Module.finrank ℚ (LinearMap.range (f.comp (J i).subtype)) := by
  rw [range_eq_iSup_restricted_range f J hspan]
  exact finrank_iSup_le_sum _

/-- The range of a restriction is contained in the range of the map. -/
theorem range_comp_subtype_le (f : D →ₗ[ℚ] W) (p : Submodule ℚ D) :
    LinearMap.range (f.comp p.subtype) ≤ LinearMap.range f :=
  LinearMap.range_comp_le_range p.subtype f

end SpanningFamily

/-! ## The W4-d Theorem CA chamber rank bound -/

/-- **THE CHAMBER RANK INEQUALITY (W4-d Theorem CA).**  For a chamber
decomposition `J : ι → Submodule ℚ (Fin m → V)` of the packet domain
(`⨆ i, J i = ⊤`, `ι` finite, `N_ch = Fintype.card ι`) and any uniform bound
`rho_max` on the per-chamber restricted charge ranks, the charge rank of the
compressed chamber obeys

  `rank Ω_J ≤ N_ch · ρ_max`,

formally `finrank (range (Omega m B)) ≤ Fintype.card ι * rho_max`. -/
theorem chamber_rank_bound [FiniteDimensional ℚ V] {ι : Type*} [Fintype ι]
    (m : ℕ) (B : V →ₗ[ℚ] W) (J : ι → Submodule ℚ (Fin m → V))
    (hspan : ⨆ i, J i = ⊤) (rho_max : ℕ)
    (hrho : ∀ i, Module.finrank ℚ (LinearMap.range ((Omega m B).comp (J i).subtype)) ≤
      rho_max) :
    Module.finrank ℚ (LinearMap.range (Omega m B)) ≤ Fintype.card ι * rho_max :=
  calc Module.finrank ℚ (LinearMap.range (Omega m B)) ≤
        ∑ i, Module.finrank ℚ (LinearMap.range ((Omega m B).comp (J i).subtype)) :=
      rank_le_sum_of_spanning_family (Omega m B) J hspan
    _ ≤ ∑ i, rho_max := Finset.sum_le_sum fun i _ => hrho i
    _ = Fintype.card ι * rho_max := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]

/-- The coupling rank is always an admissible `rho_max`: unconditionally,
`rank Ω_J ≤ N_ch · rank B` for every chamber decomposition. -/
theorem chamber_rank_bound_of_coupling [FiniteDimensional ℚ V] {ι : Type*} [Fintype ι]
    (m : ℕ) (B : V →ₗ[ℚ] W) (J : ι → Submodule ℚ (Fin m → V))
    (hspan : ⨆ i, J i = ⊤) :
    Module.finrank ℚ (LinearMap.range (Omega m B)) ≤
      Fintype.card ι * Module.finrank ℚ (LinearMap.range B) :=
  chamber_rank_bound m B J hspan (Module.finrank ℚ (LinearMap.range B)) fun i =>
    (Submodule.finrank_mono (range_comp_subtype_le (Omega m B) (J i))).trans
      (Submodule.finrank_mono (Omega_range_le m B))

/-- **THE K3-SQUARE FACE OF THEOREM CA (`N_ch = 1`).**  When the chamber
index is a singleton — the single compressed chamber of the 8:1 gate slack
world — the bound `rank Ω_J ≤ N_ch · ρ_max` reads
`finrank (range Omega) ≤ rho_max`. -/
theorem chamber_rank_bound_of_singleton [FiniteDimensional ℚ V] {ι : Type*}
    [Subsingleton ι] [Nonempty ι]
    (m : ℕ) (B : V →ₗ[ℚ] W) (J : ι → Submodule ℚ (Fin m → V))
    (hspan : ⨆ i, J i = ⊤) (rho_max : ℕ)
    (hrho : ∀ i, Module.finrank ℚ (LinearMap.range ((Omega m B).comp (J i).subtype)) ≤
      rho_max) :
    Module.finrank ℚ (LinearMap.range (Omega m B)) ≤ rho_max := by
  haveI : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = 1 := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have huniv : (Finset.univ : Finset ι) = {i₀} := by
      ext i
      constructor
      · intro _
        exact Finset.mem_singleton.mpr (Subsingleton.elim i i₀)
      · intro _
        exact Finset.mem_univ i
    rw [← Finset.card_univ, huniv, Finset.card_singleton]
  have h := chamber_rank_bound m B J hspan rho_max hrho
  rw [hcard, one_mul] at h
  exact h

/-! ## Transport consistency (route A): the charge is chamber-sharp -/

/-- The total charge of an iterated packetwise fold is the iterated root
operation applied to the total charge (the inner induction of
`primitive_transport_iterate`, chamber:55-58, ported). -/
theorem pw_pow_sum (m : ℕ) (K : Module.End ℚ V) (w : Fin m → V) (s : ℕ) :
    ∑ i, ((pw m K)^s) w i = (K^s) (∑ i, w i) := by
  simp_rw [pw_pow_apply, ← map_sum]

/-- Iteration preserves the exact zero-charge sector. -/
theorem pw_pow_sum_zero (m : ℕ) (K : Module.End ℚ V) (w : Fin m → V)
    (hz : ∑ i, w i = 0) (s : ℕ) : ∑ i, ((pw m K)^s) w i = 0 := by
  rw [pw_pow_sum m K w s, hz, map_zero]

/-- **The exact one-step transport law.**  The charge of a folded packet is
the coupling of the folded charge: `Omega (pw m K w) = B (K (∑ i, w i))`.
Invariance of the charge under the fold holds exactly when the coupling is
invariant under the root operation `K` on that charge. -/
theorem charge_transport_law (m : ℕ) (K : Module.End ℚ V) (B : V →ₗ[ℚ] W)
    (w : Fin m → V) : Omega m B (pw m K w) = B (K (∑ i, w i)) := by
  rw [Omega_apply]
  simp_rw [pw_apply, ← map_sum]

/-- Invariance of the chamber charge under every coupling-preserving root
operation (`B ∘ K = B`). -/
theorem charge_transport_invariant_of_fixed (m : ℕ) (K : Module.End ℚ V)
    (B : V →ₗ[ℚ] W) (hfix : ∀ x, B (K x) = B x) (w : Fin m → V) :
    Omega m B (pw m K w) = Omega m B w := by
  rw [charge_transport_law m K B w, hfix, Omega_apply]

/-- Iterated form of the invariance under a coupling-preserving root. -/
theorem charge_transport_iterate_invariant_of_fixed (m : ℕ) (K : Module.End ℚ V)
    (B : V →ₗ[ℚ] W) (hfix : ∀ x, B (K x) = B x) (w : Fin m → V) (s : ℕ) :
    Omega m B (((pw m K)^s) w) = Omega m B w := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply,
      charge_transport_invariant_of_fixed m K B hfix, ih]

/-- The augmentation sector is invariant under every iterated fold. -/
theorem augmentation_pw_pow_mem (m : ℕ) (K : Module.End ℚ V) {w : Fin m → V}
    (hw : w ∈ augmentation m) (s : ℕ) : ((pw m K)^s) w ∈ augmentation m :=
  (mem_augmentation m _).mpr (pw_pow_sum_zero m K w ((mem_augmentation m w).mp hw) s)

/-- **CHARGE TRANSPORT INVARIANCE (zero-charge sector).**  On the zero-charge
sector — the sector the chamber's own transport law preserves — the charge
of a packet and of every one of its folds coincide (both are zero). -/
theorem charge_transport_invariant (m : ℕ) (K : Module.End ℚ V) (B : V →ₗ[ℚ] W)
    (w : Fin m → V) (hz : ∑ i, w i = 0) (s : ℕ) :
    Omega m B (((pw m K)^s) w) = Omega m B w := by
  rw [Omega_apply, pw_pow_sum_zero m K w hz s, map_zero, Omega_apply, hz, map_zero]

/-- Every packet of a zero-charge orbit has zero charge, at every depth:
the per-chamber charge rank is the rank of the coupling's restriction and
does not grow with the orbit size. -/
theorem zero_charge_orbit_charge_zero (m : ℕ) (K : Module.End ℚ V) (B : V →ₗ[ℚ] W)
    (w : Fin m → V) (hz : ∑ i, w i = 0) (s : ℕ) :
    Omega m B (((pw m K)^s) w) = 0 := by
  rw [charge_transport_invariant m K B w hz s, Omega_apply, hz, map_zero]

/-- The charge map restricted to the zero-charge sector is identically zero. -/
theorem Omega_augmentation_range_eq_bot (m : ℕ) (B : V →ₗ[ℚ] W) :
    LinearMap.range ((Omega m B).comp (augmentation m).subtype) = ⊥ := by
  apply Submodule.eq_bot_iff.mpr
  intro x hx
  obtain ⟨⟨w, hw⟩, rfl⟩ := LinearMap.mem_range.mp hx
  exact Omega_of_zero_charge m B w ((mem_augmentation m w).mp hw)

/-- Hence the charge rank of the zero-charge sector is zero. -/
theorem Omega_augmentation_rank_zero [FiniteDimensional ℚ V] (m : ℕ)
    (B : V →ₗ[ℚ] W) :
    Module.finrank ℚ (LinearMap.range ((Omega m B).comp (augmentation m).subtype)) = 0 := by
  rw [Omega_augmentation_range_eq_bot, finrank_bot]

/-! ## Receipts -/

#check sumMap
#check sumMap_apply
#check augmentation
#check mem_augmentation
#check Omega
#check Omega_apply
#check Omega_of_zero_charge
#check augmentation_le_ker_Omega
#check Omega_factorization
#check Omega_liftQ_range
#check chamber_charge_rank_accounting
#check Omega_constant_of_same_charge
#check Omega_range_le
#check Omega_rank_le
#check headPacket
#check headPacket_charge
#check sumMap_surjective
#check Omega_range_eq
#check Omega_rank_eq
#check map_eq_range_comp_subtype
#check range_eq_iSup_restricted_range
#check finrank_iSup_le_sum
#check rank_le_sum_of_spanning_family
#check range_comp_subtype_le
#check chamber_rank_bound
#check chamber_rank_bound_of_coupling
#check chamber_rank_bound_of_singleton
#check pw_pow_sum
#check pw_pow_sum_zero
#check charge_transport_law
#check charge_transport_invariant_of_fixed
#check charge_transport_iterate_invariant_of_fixed
#check augmentation_pw_pow_mem
#check charge_transport_invariant
#check zero_charge_orbit_charge_zero
#check Omega_augmentation_range_eq_bot
#check Omega_augmentation_rank_zero

#print axioms sumMap
#print axioms augmentation
#print axioms Omega
#print axioms mem_augmentation
#print axioms Omega_of_zero_charge
#print axioms augmentation_le_ker_Omega
#print axioms Omega_factorization
#print axioms Omega_liftQ_range
#print axioms chamber_charge_rank_accounting
#print axioms Omega_constant_of_same_charge
#print axioms Omega_range_le
#print axioms Omega_rank_le
#print axioms headPacket_charge
#print axioms sumMap_surjective
#print axioms Omega_range_eq
#print axioms Omega_rank_eq
#print axioms map_eq_range_comp_subtype
#print axioms range_eq_iSup_restricted_range
#print axioms finrank_iSup_le_sum
#print axioms rank_le_sum_of_spanning_family
#print axioms range_comp_subtype_le
#print axioms chamber_rank_bound
#print axioms chamber_rank_bound_of_coupling
#print axioms chamber_rank_bound_of_singleton
#print axioms pw_pow_sum
#print axioms pw_pow_sum_zero
#print axioms charge_transport_law
#print axioms charge_transport_invariant_of_fixed
#print axioms charge_transport_iterate_invariant_of_fixed
#print axioms augmentation_pw_pow_mem
#print axioms charge_transport_invariant
#print axioms zero_charge_orbit_charge_zero
#print axioms Omega_augmentation_range_eq_bot
#print axioms Omega_augmentation_rank_zero

end GSTChamberRankInequality
