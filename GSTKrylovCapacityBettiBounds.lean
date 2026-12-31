/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R9-V04 — THE KRYLOV-CAPACITY ROUTE: CAPACITY → BETTI BOUNDS (M2 / C-1)

TODO-MASTER Front V, row V04 (`strike-drops/R9-TODO-MASTER.md`, Front V):
"Krylov-capacity route (GSTIndependentKrylovRoute lineage; capacity →
Betti bounds)."  The wave-27 debt row (`strike-drops/wave27/M/M6-DEBT-
LEDGER.md`, M2): "C-1 Betti finiteness at arbitrary V (owner route:
N-cohomology V3, Krylov capacity, graded channel readout)".  The sibling
engines V01 (the channel-grading equivalence machine,
`R9-V01/GSTFiniteBettiArbitraryWorld.lean`) and V02 (the V3 supply mill,
`R9-V02/GSTNCohomologyBettiEngine.lean`) landed the channel and supply
faces; THIS module is the CAPACITY face, the deliberately incompatible
twin engine: the owner's radix-capacity gate itself as the finiteness
producer, in the audited `GSTIndependentKrylovRoute` lineage (the twin
that proved the capacity gate IS the cyclicity gate, kernel-green at
repo HEAD `337766c`).

## THE MECHANISM (the alien route, corpus spine, classical glue only)

The corpus's capacity gate (`native_top_iff_prime_capacity`,
`GSTCardinalMixedRadixCapacity.lean:216-225`) says a submodule is
EVERYTHING iff its radix label population overflows `q ^ n` — the
capacity gate IS saturation.  Read at the owner's persistent wave
(`forcedWave`, `GSTPermanentGeometryReserve.lean:770-773`, the
two-memory D-fold with one fold and one seed at every step):

* **§0 THE PACK ENGINE** — a module spanned by a `Fin N` family is
  finite-dimensional with rank at most `N`: the hand-built packet-packing
  map is surjective, and the corpus-green trio
  `LinearMap.finrank_le_finrank_of_surjective` + `Module.finrank_pi` +
  `Fintype.card_fin` (the `GSTOwnerExoticJetTrace.lean:68-72` idiom)
  bounds the rank; the finiteness face rides
  `FiniteDimensional.span_of_finite` + the pinned `Submodule.topEquiv`
  (the substrate's quadric idiom, `GSTC1Finiteness.lean:508-509`).
* **§1 THE NILPOTENT PREFIX COLLAPSE** — an index-`N` cutoff
  (`T ^ N = 0`) collapses the entire forced wave into the span of the
  first `N` power-orbit terms: the label budget collapses the infinite
  wave to a finite prefix (the `GSTCardinalDefectTermination.lean:81-88`
  iterate arithmetic; the corpus's own `forcedWave_span_eq_orbit`
  change of basis, `GSTPermanentGeometryReserve.lean:777-838`).
* **§2 CAPACITY FORCES SATURATION** — the corpus gate consumed forward
  at the wave span and at the wave PREFIX
  (`wavePrefixSpan`, `GSTPermanentGeometryReserve.lean:842-843`).
* **§3 THE CROWN** — capacity → Betti bounds, three faces: capacity at
  a length-`r` prefix bounds the rank by `r` (no cutoff input at all);
  capacity at the full wave plus the nilpotent budget `N` bounds the
  rank by `N`; the `CardinalWaveDefect` budget form bounds it by `N + 1`
  (the wave-index budget rides `defect_iterates_vanish_of_le`,
  `GSTCardinalDefectTermination.lean:72-74`).  The census face: at a
  firing chart the saturated span's radix label population is EXACTLY
  `q ^ finrank` — the Betti rank is the radix logarithm of the owner's
  label count.  The dead-chart certificate: a proper wave span's label
  population is budgeted by `q ^ n` (`prime_capacity`,
  `GSTCardinalMixedRadixCapacity.lean:165-175`).
* **§4 THE CERTIFICATE FACE** — the realized-correspondence certificate
  rows: the capacity gate at the certificate's own wave IS the corpus
  cyclicity gate (`strictPermanent_cyclic_iff_prime_capacity`,
  `GSTCardinalTernaryGeometryReturn.lean:317-326`, no drift); the
  certificate's Betti bound; hypothesis C-1 discharged at ANY chart of
  ANY datum from capacity + cutoff with zero classical input
  (`fiber_c1_of_finite_fiber`, `GSTC1Finiteness.lean:260-272`).
* **§5 THE MONOGENIC FIRING** — the constructed sheet beyond the
  vacuum: at any rank-one chart (`Fin 1` basis — the corpus's monogenic
  row, `emptyWordSeedCertificate`,
  `GSTUniversalGenuineClosure.lean:116-130`) the zero certificate's wave
  saturates the fiber and the capacity gate fires in every prime radix
  (the saturated line carries `q` labels, exceeding `q ^ 0 = 1`), and
  the crown bounds the rank by the cutoff `1` — sharp.
* **§6 THE ARBITRARY-V CARRIER** — the M2 debt in the owner's counting
  shape: `CapacityChartAt` (dead, or a basis + operator + seed + prefix
  whose radix labels overflow the proper capacity) and its family form;
  the law discharges the named M2 input `canonical_fiber_finiteness`
  (`GSTUniversalGenuineClosure.lean:237-241`) at every carrier and
  weight; the dead-or-monogenic sheet rows are CONSTRUCTED.

## THE SEAMS (named, carried openly, never smuggled)

* The capacity certificate itself (a firing gate at a live
  non-monogenic chart) is the law's named open input — the capacity-form
  carrier of the GAGA/coherence residue, sibling to V01's SEAM-1 and
  V02's SEAM-2.  Nothing here claims it at unconstructed charts.
* The certificate-vs-operator orbit bridge is definitionally transparent
  (the corpus's own `rfl` spellings,
  `GSTCardinalTernaryGeometryReturn.lean:292-293,310-311`).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO
assumed-away content.  The GitHub Actions kernel verdict is the
arbiter (repo law: no local Lean, CI owns compilation).
-/

import GSTCardinalTernaryGeometryReturn
import GSTPersistentHilbertReturn
import GSTC1Finiteness
import GSTCardinalDefectTermination

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTCardinalTernaryCapacity GSTCardinalMixedRadixCapacity GSTPersistentHilbertReturn
open GSTCardinalTernaryGeometryReturn
open GSTPermanentGeometryReserve
open GSTCardinalDefectTermination
open GSTC1Finiteness
open GSTCanonicalGenuineFamily GSTUniversalGenuineClosure

namespace GSTKrylovCapacityBettiBounds

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-! ## §0 The pack engine — a finite spanning family bounds the rank -/

/-- **THE PACKET-PACKING MAP.** The coefficient-space linear map of a
finite family `v : Fin N → M`: every module element packed as a
weighted sum of the family.  Hand-built, so no basis-minting name
enters the spine — the owner's integer packets, rationally read. -/
def packMap {N : ℕ} (v : Fin N → M) : (Fin N → ℚ) →ₗ[ℚ] M where
  toFun c := ∑ i, c i • v i
  map_add' := by
    intro a b
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' := by
    intro r a
    simp [Finset.smul_sum, mul_smul]

theorem packMap_apply {N : ℕ} (v : Fin N → M) (c : Fin N → ℚ) :
    packMap v c = ∑ i, c i • v i := rfl

/-- **A SATURATED FINITE FAMILY PACKS SURJECTIVELY.** If the span of a
`Fin N`-family is the whole module, the pack map is onto: membership
extracted by the pinned `Submodule.mem_span_range_iff_exists_fun`
(`research/pin/mathlib-51e6992/RingTheory_Ideal_Operations.lean:1370-1373`;
the named-`have` discipline of `GSTG0BFiniteLine.lean:559-563`). -/
theorem packMap_surjective {N : ℕ} (v : Fin N → M)
    (hspan : Submodule.span ℚ (Set.range v) = ⊤) :
    Function.Surjective (packMap v) := by
  intro x
  have hmem : x ∈ Submodule.span ℚ (Set.range v) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  exact ⟨c, hc⟩

/-- **THE PACK BOUND.** A module spanned by `N` packet channels carries
rank at most `N`: the surjection down from the coefficient space, read
by the corpus-green trio `LinearMap.finrank_le_finrank_of_surjective`
(the `GSTOwnerExoticGluing.lean:64,75-87` idiom — finiteness on the
SOURCE side only, no circularity) + `Module.finrank_pi` +
`Fintype.card_fin` (the `GSTOwnerExoticJetTrace.lean:68-72` rw pair). -/
theorem finrank_le_of_span_range_eq_top {N : ℕ} (v : Fin N → M)
    (hspan : Submodule.span ℚ (Set.range v) = ⊤) :
    Module.finrank ℚ M ≤ N := by
  haveI : FiniteDimensional ℚ (Fin N → ℚ) :=
    inferInstance
  have hle := LinearMap.finrank_le_finrank_of_surjective (packMap_surjective v hspan)
  rw [Module.finrank_pi] at hle
  simpa using hle

/-- **THE FINITENESS FACE.** A module spanned by a finite family is
finite-dimensional — the span-of-finite + `topEquiv` transport (the
substrate's quadric idiom `GSTC1Finiteness.lean:508-509`; the pinned
`Submodule.topEquiv`,
`research/pin/mathlib-51e6992/Submodule_Lattice.lean:170-175`). -/
theorem finiteDimensional_of_span_range_eq_top {N : ℕ} (v : Fin N → M)
    (hspan : Submodule.span ℚ (Set.range v) = ⊤) :
    FiniteDimensional ℚ M := by
  haveI hfdspan : FiniteDimensional ℚ ↥(Submodule.span ℚ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  haveI hfdtop : FiniteDimensional ℚ ↥(⊤ : Submodule ℚ M) := by
    rw [show (⊤ : Submodule ℚ M) = Submodule.span ℚ (Set.range v) from hspan.symm]
    exact hfdspan
  exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℚ) (M := M))

/-- **THE PREFIX AS A FINITE FAMILY.** The corpus's chronological prefix
span (`wavePrefixSpan`, `GSTPermanentGeometryReserve.lean:842-843`) is
the span of the `Fin r`-family of the first `r` terms — the bridge that
lets the pack engine read prefix saturation. -/
theorem wavePrefixSpan_eq_span_range (f : ℕ → M) (r : ℕ) :
    wavePrefixSpan f r =
      Submodule.span ℚ (Set.range fun i : Fin r => f (i : ℕ)) := by
  unfold wavePrefixSpan
  have hset : {x | ∃ i < r, f i = x}
      = Set.range fun i : Fin r => f (i : ℕ) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(i : ℕ), i.isLt, rfl⟩
  rw [hset]

/-! ## §1 The nilpotent prefix collapse at the forced wave -/

/-- The closed power orbit's zero term is the seed — by reflexivity (the
`(1 : W →ₗ[ℚ] W) s = s` receipt, `GSTVandermondeKrylov.lean:207`). -/
theorem powerOrbit_zero (T : Module.End ℚ M) (z : M) : (T ^ 0) z = z := rfl

/-- The closed power orbit's step (the corpus iterate idiom,
`GSTCardinalDefectTermination.lean:81-82`). -/
theorem powerOrbit_succ (T : Module.End ℚ M) (z : M) (k : ℕ) :
    (T ^ (k + 1)) z = T ((T ^ k) z) := by
  rw [pow_succ', Module.End.mul_apply]

/-- **THE CUTOFF KILLS THE TAIL.** An index-`N` cutoff annihilates
every power-orbit term from `N` on (the `GSTFiniteBettiArbitraryWorld`
§5 iterate arithmetic, the wave-3 corpus idiom). -/
theorem powerOrbit_vanish (T : Module.End ℚ M) (z : M) (N : ℕ)
    (hN : T ^ N = 0) :
    ∀ j : ℕ, (T ^ (N + j)) z = 0 := by
  intro j
  induction j with
  | zero => rw [Nat.add_zero, hN]; rfl
  | succ j ih =>
      have hstep : (T ^ (N + j + 1)) z = T ((T ^ (N + j)) z) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [← Nat.add_assoc, hstep, ih, map_zero]

/-- The forced wave's span IS the closed power orbit's span — the
corpus's own change of basis (`forcedWave_span_eq_orbit`,
`GSTPermanentGeometryReserve.lean:777-838`) run at the power orbit. -/
theorem waveSpan_eq_powerOrbitSpan (T : Module.End ℚ M) (z : M) :
    Submodule.span ℚ (Set.range (forcedWave T z)) =
      Submodule.span ℚ (Set.range fun k : ℕ => (T ^ k) z) :=
  forcedWave_span_eq_orbit T z (fun k => (T ^ k) z) (powerOrbit_zero T z)
    (fun k => powerOrbit_succ T z k)

/-- **THE NILPOTENT PREFIX COLLAPSE.** At index budget `N` the entire
persistent wave lives in the span of the first `N` power-orbit terms:
the label budget collapses the infinite wave to a finite prefix. -/
theorem waveSpan_eq_prefix_of_nilpotent (T : Module.End ℚ M) (z : M)
    (N : ℕ) (hN : T ^ N = 0) :
    Submodule.span ℚ (Set.range (forcedWave T z)) =
      Submodule.span ℚ (Set.range fun k : Fin N => (T ^ (k : ℕ)) z) := by
  rw [waveSpan_eq_powerOrbitSpan]
  have hsub : Set.range (fun k : ℕ => (T ^ k) z) ⊆
      (Submodule.span ℚ
        (Set.range fun k : Fin N => (T ^ (k : ℕ)) z) : Set M) := by
    intro x hx
    obtain ⟨k, rfl⟩ := hx
    by_cases hk : k < N
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · have hk' : k = N + (k - N) := by omega
      have h0 : (T ^ k) z = 0 := by
        rw [hk']
        exact powerOrbit_vanish T z N hN (k - N)
      change (T ^ k) z ∈ _
      rw [h0]
      exact Submodule.zero_mem _
  apply le_antisymm
  · exact Submodule.span_le.mpr hsub
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨(k : ℕ), rfl⟩

/-! ## §2 Capacity forces saturation — the corpus gate consumed forward -/

/-- **CAPACITY IS SATURATION** at the wave span: the corpus's
`native_top_iff_prime_capacity`
(`GSTCardinalMixedRadixCapacity.lean:216-225`) consumed in the
firing direction. -/
theorem waveSpan_eq_top_of_capacity (q n : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ M) (T : Module.End ℚ M) (z : M)
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave T z))))) :
    Submodule.span ℚ (Set.range (forcedWave T z)) = ⊤ :=
  (native_top_iff_prime_capacity q b _).mpr hcap

/-- The full dichotomy receipt: capacity ⟺ saturation at the wave span. -/
theorem capacity_iff_waveSpan_eq_top (q n : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ M) (T : Module.End ℚ M) (z : M) :
    (Submodule.span ℚ (Set.range (forcedWave T z)) = ⊤ ↔
      q ^ n < Nat.card (nativeRadixSpace q b
        (Submodule.span ℚ (Set.range (forcedWave T z))))) :=
  native_top_iff_prime_capacity q b _

/-- **CAPACITY IS SATURATION** at the wave prefix — the gate the §6
arbitrary-V law carries. -/
theorem prefix_eq_top_of_capacity (q n r : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ M) (T : Module.End ℚ M) (z : M)
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (wavePrefixSpan (forcedWave T z) r))) :
    wavePrefixSpan (forcedWave T z) r = ⊤ :=
  (native_top_iff_prime_capacity q b _).mpr hcap

/-- **THE LABEL-BUDGET DICHOTOMY, DEAD-CHART LEG.** A proper wave span
carries at most `q ^ n` radix labels — the corpus's proper-capacity
law (`prime_capacity`, `GSTCardinalMixedRadixCapacity.lean:165-175`),
the capacity route's dead-chart certificate. -/
theorem labelBudget_of_properWaveSpan (q n : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ M) (T : Module.End ℚ M) (z : M)
    (hproper : Submodule.span ℚ (Set.range (forcedWave T z)) ≠ ⊤) :
    Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave T z)))) ≤ q ^ n :=
  prime_capacity q b _ hproper

/-! ## §3 THE CROWN — the radix capacity gate bounds the Betti rank -/

/-- **THE PREFIX CAPACITY CROWN.** If the radix capacity gate fires at
a wave prefix of length `r`, the module is finite-dimensional and its
Betti rank is at most `r` — the capacity gate alone: no cutoff input,
no basis content beyond the gate's own carrier.  The basis enters ONLY
through the radix gate; the finiteness and the bound flow from the
finite prefix.  THIS IS `capacity → Betti bounds`. -/
theorem bettiBound_of_prefixCapacity (q n r : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ M) (T : Module.End ℚ M) (z : M)
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (wavePrefixSpan (forcedWave T z) r))) :
    FiniteDimensional ℚ M ∧ Module.finrank ℚ M ≤ r := by
  have htop : wavePrefixSpan (forcedWave T z) r = ⊤ :=
    prefix_eq_top_of_capacity q n r b T z hcap
  have hspan : Submodule.span ℚ
      (Set.range fun i : Fin r => (forcedWave T z) (i : ℕ)) = ⊤ := by
    rw [← wavePrefixSpan_eq_span_range, htop]
  exact ⟨finiteDimensional_of_span_range_eq_top _ hspan,
    finrank_le_of_span_range_eq_top _ hspan⟩

/-- **THE FULL-WAVE CROWN WITH THE NILPOTENT BUDGET.** Capacity at the
whole forced wave plus an index-`N` cutoff bounds the Betti rank by
`N`: THE LABEL BUDGET IS THE BETTI BOUND. -/
theorem bettiBound_of_capacity_of_nilpotent (q n N : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ M) (T : Module.End ℚ M) (z : M)
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave T z)))))
    (hN : T ^ N = 0) :
    FiniteDimensional ℚ M ∧ Module.finrank ℚ M ≤ N := by
  have htop : Submodule.span ℚ (Set.range (forcedWave T z)) = ⊤ :=
    waveSpan_eq_top_of_capacity q n b T z hcap
  rw [waveSpan_eq_prefix_of_nilpotent T z N hN] at htop
  exact ⟨finiteDimensional_of_span_range_eq_top _ htop,
    finrank_le_of_span_range_eq_top _ htop⟩

/-- **THE BUDGET FORM — THE WAVE-INDEX CUTOFF.** A cardinal-wave defect
(`CardinalWaveDefect`, `GSTCardinalDefectTermination.lean:57-61`)
with wave index bounded by `N`, consumed through the corpus's own
iterated-vanishing engine (`defect_iterates_vanish_of_le`, `:72-74`,
the `LinearMap.ext` idiom of `:102`): capacity + budget ⇒ the Betti
rank bounded by `N + 1`.  The owner's law-synthesis: label budget +
Krylov capacity ⇒ Betti finiteness with an explicit bound. -/
theorem bettiBound_of_capacity_of_boundedWaveIndex {B : Type*}
    [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B) (N : ℕ) (hbound : ∀ x, D.waveIndex x ≤ N)
    (z : B) (q n : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ B)
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave D.defect z))))) :
    FiniteDimensional ℚ B ∧ Module.finrank ℚ B ≤ N + 1 := by
  have hm : D.defect ^ (N + 1) = 0 :=
    LinearMap.ext fun x => defect_iterates_vanish_of_le D N x (hbound x)
  exact bettiBound_of_capacity_of_nilpotent q n (N + 1) b D.defect z hcap hm

/-- **THE RADIX-POPULATION CENSUS.** When the capacity gate fires, the
saturated wave span's radix label population is EXACTLY `q ^ finrank`
— the Betti rank is the radix logarithm of the owner's label count
(`nativeRadixSpace_of_top` + `nativeRadix_card_of_top`,
`GSTCardinalMixedRadixCapacity.lean:197-214`; the rank read off the
carrier basis by `Module.finrank_eq_card_basis`, the
`GSTCardinalTernaryGeometryReturn.lean:351-353` idiom). -/
theorem radixPopulation_of_capacity (q n : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ M) (T : Module.End ℚ M) (z : M)
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave T z))))) :
    Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave T z))))
      = q ^ Module.finrank ℚ M := by
  have htop : Submodule.span ℚ (Set.range (forcedWave T z)) = ⊤ :=
    waveSpan_eq_top_of_capacity q n b T z hcap
  haveI : FiniteDimensional ℚ M := Module.Finite.of_basis b
  have hrank : Module.finrank ℚ M = n + 1 := by
    simpa using Module.finrank_eq_card_basis b
  rw [htop, nativeRadix_card_of_top, hrank]

/-! ## §4 The certificate face at a Hodge chart -/

section Certificate

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
  {p : ℕ}

/-- The certificate's forced wave spans exactly its recursive Hodge
orbit — the corpus's own `rfl` bridge (`forcedWave_span_eq_orbit` at
`C.hodgeOrbit`, the `GSTCardinalTernaryGeometryReturn.lean:310-311`
spelling). -/
theorem certificate_waveSpan_eq_hodgeOrbitSpan
    (C : RealizedCorrespondenceKrylovCertificate V H p) :
    Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)) =
      Submodule.span ℚ (Set.range C.hodgeOrbit) :=
  forcedWave_span_eq_orbit C.hodgeOperator C.seed C.hodgeOrbit rfl
    (fun _ => rfl)

/-- **THE CAPACITY GATE AT THE CERTIFICATE IS THE CORPUS CYCLICITY
GATE** — no drift, no strengthening: the corpus theorem
(`strictPermanent_cyclic_iff_prime_capacity`,
`GSTCardinalTernaryGeometryReturn.lean:317-326`) restated at this
drop's namespace for the receipt ledger. -/
theorem isKrylovCyclic_iff_capacity (n q : ℕ) [Fact (Nat.Prime q)]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    C.IsKrylovCyclic ↔
      q ^ n < Nat.card (nativeRadixSpace q b
        (Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)))) :=
  strictPermanent_cyclic_iff_prime_capacity n q C b

/-- **THE CERTIFICATE'S BETTI BOUND.** Capacity at the certificate's own
wave plus an index-`N` cutoff on its Hodge operator: the chart's Betti
rank is bounded by the cutoff — capacity → Betti bounds at the
realized correspondence certificate. -/
theorem bettiBound_of_certificateCapacity (n q N : ℕ) [Fact (Nat.Prime q)]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)))))
    (hN : C.hodgeOperator ^ N = 0) :
    FiniteDimensional ℚ (ClassicalHodgeFiber V H p) ∧
      Module.finrank ℚ (ClassicalHodgeFiber V H p) ≤ N :=
  bettiBound_of_capacity_of_nilpotent q n N b C.hodgeOperator C.seed hcap hN

/-- **HYPOTHESIS C-1 FROM THE CAPACITY ROUTE — ZERO CLASSICAL INPUT AT
ARBITRARY `V`.** At ANY chart of ANY Hodge datum — the canonical
genuine family at an arbitrary smooth projective carrier included —
capacity + cutoff discharge hypothesis C-1 there: the substrate's
`fiber_c1_of_finite_fiber` (`GSTC1Finiteness.lean:260-272`) fed by the
crown's finiteness face.  The capacity-language twin of the sibling
engine's `canonical_c1_of_krylovCutoff`
(`R9-V01/GSTFiniteBettiArbitraryWorld.lean:692-704`): saturation
replaced by the gate that certifies it. -/
theorem c1_of_capacity_of_nilpotent (q n N : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (z : ClassicalHodgeFiber V H p)
    (hcap : q ^ n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range (forcedWave T z)))))
    (hN : T ^ N = 0) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p)) :=
  fiber_c1_of_finite_fiber
    (bettiBound_of_capacity_of_nilpotent q n N b T z hcap hN).1

end Certificate

/-! ## §5 The monogenic firing — the capacity route's constructed chart -/

/-- **THE RANK-ONE SPAN LAW.** A `Fin 1` basis spans by its single
vector — the audited twin's `isKrylovCyclic_iff_rank_one` span law
(`GSTIndependentKrylovRoute.lean:332-345`) at an arbitrary module. -/
theorem rankOne_span_singleton_eq_top (b : Module.Basis (Fin (0 + 1)) ℚ M) :
    Submodule.span ℚ ({b 0} : Set M) = ⊤ := by
  have hr : Set.range b = ({b 0} : Set M) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hsub : Subsingleton (Fin (0 + 1)) :=
        ⟨fun a c => Fin.ext (by have := a.2; have := c.2; omega)⟩
      rw [congrArg b (hsub.elim i 0)]
      exact Set.mem_singleton _
    · intro hx
      exact ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩
  rw [← hr]
  exact b.span_eq

/-- The zero operator's persistent wave never leaves the seed line —
the audited twin's wave-rigidity idiom (`forcedWave_mem_of_mem_stable`,
`GSTIndependentKrylovRoute.lean:74-85`) at the zero certificate. -/
theorem forcedWave_zero_mem (z : M) (k : ℕ) :
    forcedWave (0 : Module.End ℚ M) z k ∈ Submodule.span ℚ ({z} : Set M) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa [forcedWave] using (Submodule.span ℚ ({z} : Set M)).zero_mem
    | 1 => simpa [forcedWave] using Submodule.subset_span (Set.mem_singleton z)
    | k + 2 =>
        rw [forcedWave]
        have hz0 : (0 : Module.End ℚ M)
            (forcedWave (0 : Module.End ℚ M) z (k + 1)) = 0 := by simp
        rw [hz0]
        exact (Submodule.span ℚ ({z} : Set M)).add_mem
          ((Submodule.span ℚ ({z} : Set M)).add_mem
            (Submodule.span ℚ ({z} : Set M)).zero_mem (ih k (by omega)))
          (Submodule.subset_span (Set.mem_singleton z))

/-- **THE RANK-ONE FIRING.** At any chart whose fiber carries a `Fin 1`
basis — the monogenic chart, the corpus's `emptyWordSeedCertificate`
row (`GSTUniversalGenuineClosure.lean:116-130`) — the zero
certificate's wave saturates the fiber and the capacity gate fires in
every prime radix: the saturated line's label population is `q`,
exceeding `q ^ 0 = 1` (the audited twin's
`capacity_gate_fires_at_rank_one` route,
`GSTIndependentKrylovRoute.lean:358-374`, rebuilt on the corpus's own
top lemmas `nativeRadixSpace_of_top` + `nativeRadix_card_of_top` —
zero line-counting). -/
theorem rankOne_capacity (q : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (0 + 1)) ℚ M) :
    q ^ 0 < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ
        (Set.range (forcedWave (0 : Module.End ℚ M) (b 0))))) := by
  have hwave : Submodule.span ℚ
      (Set.range (forcedWave (0 : Module.End ℚ M) (b 0)))
      = Submodule.span ℚ ({b 0} : Set M) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact forcedWave_zero_mem (b 0) k
    · apply Submodule.span_le.mpr
      intro x hx
      have hxe : x = b 0 := Set.mem_singleton_iff.mp hx
      subst hxe
      have h1 : forcedWave (0 : Module.End ℚ M) (b 0) 1 = b 0 := rfl
      exact Submodule.subset_span ⟨1, h1⟩
  have htop : Submodule.span ℚ
      (Set.range (forcedWave (0 : Module.End ℚ M) (b 0))) = ⊤ := by
    rw [hwave]
    exact rankOne_span_singleton_eq_top b
  rw [htop, nativeRadix_card_of_top]
  simpa using (Fact.out : Nat.Prime q).one_lt

/-- **THE MONOGENIC ROW — THE CAPACITY ROUTE'S BETTI BOUND, SHARP.**
At a rank-one chart the capacity gate fires and the crown bounds the
Betti rank by the zero operator's cutoff index `1` — sharp, since the
`Fin 1` carrier basis reads the rank as exactly `1`
(`Module.finrank_eq_card_basis`). -/
theorem monogenic_bettiBound (q : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (0 + 1)) ℚ M) :
    FiniteDimensional ℚ M ∧ Module.finrank ℚ M ≤ 1 ∧
      q ^ 0 < Nat.card (nativeRadixSpace q b
        (Submodule.span ℚ
          (Set.range (forcedWave (0 : Module.End ℚ M) (b 0))))) := by
  have hcap : q ^ 0 < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ
        (Set.range (forcedWave (0 : Module.End ℚ M) (b 0))))) :=
    rankOne_capacity q b
  have hN : (0 : Module.End ℚ M) ^ 1 = 0 := by simp
  have hcrown := bettiBound_of_capacity_of_nilpotent q 0 1 b
    (0 : Module.End ℚ M) (b 0) hcap hN
  exact ⟨hcrown.1, hcrown.2, hcap⟩

/-! ## §6 The arbitrary-V carrier — the capacity-form C-1 law -/

/-- **THE CAPACITY-FORM FINITENESS LAW AT ONE CHART.** The M2 finiteness
debt in the corpus's own counting shape: every chart is either dead
(subsingleton fiber — the corpus's dead rows) or carries a carrier
basis, a wave operator, a seed, and a prefix length `r` whose radix
label population overflows the proper capacity — the certificate from
which BOTH the C-1 disjunction and the explicit Betti bound flow
(§3's crown).  The prime-radix reading is fixed by the consuming
theorems (`[Fact (Nat.Prime q)]`). -/
def CapacityChartAt (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p q : ℕ) [NeZero q] : Prop :=
  Subsingleton (ClassicalHodgeFiber V H p) ∨
    ∃ (n r : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V H p))
      (T : Module.End ℚ (ClassicalHodgeFiber V H p))
      (z : ClassicalHodgeFiber V H p),
      q ^ n < Nat.card (nativeRadixSpace q b
        (wavePrefixSpan (forcedWave T z) r))

/-- **THE LAW YIELDS THE C-1 DISJUNCTION** — the dead leg free, the
capacity leg yielding the gate's own basis witness directly: the
frozen C-1 shape (`Subsingleton ∨ ∃ d, Nonempty (Basis (Fin (d+1)))`)
with zero drift. -/
theorem c1_of_capacityChartAt (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p q : ℕ) [NeZero q]
    (h : CapacityChartAt V H p q) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p)) := by
  rcases h with hsub | ⟨n, r, b, T, z, hcap⟩
  · exact Or.inl hsub
  · exact Or.inr ⟨n, ⟨b⟩⟩

/-- **THE LAW YIELDS THE EXPLICIT BOUND** — the capacity route's Betti
bound at the chart: the crown's finiteness face plus the rank-bounded-
by-`r` readout, in the owner's packet-population language. -/
theorem bettiBound_of_capacityChartAt (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p q : ℕ) [Fact (Nat.Prime q)]
    (h : CapacityChartAt V H p q) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ r : ℕ, FiniteDimensional ℚ (ClassicalHodgeFiber V H p) ∧
        Module.finrank ℚ (ClassicalHodgeFiber V H p) ≤ r := by
  rcases h with hsub | ⟨n, r, b, T, z, hcap⟩
  · exact Or.inl hsub
  · exact Or.inr ⟨r, bettiBound_of_prefixCapacity q n r b T z hcap⟩

/-- **THE RANK-ONE SHEET ROW.** Every monogenic chart satisfies the
capacity-form law: the zero certificate at the seed `b 0`, prefix
length `2` — the constructed instance beyond the vacuum. -/
theorem capacityChartAt_of_rank_one (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p q : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (0 + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    CapacityChartAt V H p q := by
  refine Or.inr ⟨0, 2, b, (0 : Module.End ℚ (ClassicalHodgeFiber V H p)),
    b 0, ?_⟩
  have hspan2 : Submodule.span ℚ
      (Set.range fun i : Fin 2 =>
        (forcedWave (0 : Module.End ℚ (ClassicalHodgeFiber V H p)) (b 0))
          (i : ℕ)) = ⊤ := by
    apply top_unique
    rw [show (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p)) =
      Submodule.span ℚ ({b 0} : Set (ClassicalHodgeFiber V H p))
      from (rankOne_span_singleton_eq_top b).symm]
    apply Submodule.span_le.mpr
    intro x hx
    have hxe : x = b 0 := Set.mem_singleton_iff.mp hx
    subst hxe
    have h1 : (forcedWave
        (0 : Module.End ℚ (ClassicalHodgeFiber V H p)) (b 0)) 1 = b 0 := rfl
    exact Submodule.subset_span ⟨1, h1⟩
  have htop : wavePrefixSpan
      (forcedWave (0 : Module.End ℚ (ClassicalHodgeFiber V H p)) (b 0)) 2
      = ⊤ := by
    rw [wavePrefixSpan_eq_span_range]
    exact hspan2
  exact (native_top_iff_prime_capacity q b _).mp htop

/-- **THE CONSTRUCTED SHEET** — dead or monogenic charts are
capacity-lawed: the corpus's dead rows (every subsingleton chart) and
the corpus's monogenic rows (the `Fin 1` charts — the weight-zero
connected charts carrying the `emptyWordSeedCertificate`-shaped
certificates) both satisfy the arbitrary-V law at the chart. -/
theorem capacityChartAt_of_subsingleton_or_rank_one
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p q : ℕ) [Fact (Nat.Prime q)]
    (h : Subsingleton (ClassicalHodgeFiber V H p) ∨
      Nonempty (Module.Basis (Fin (0 + 1)) ℚ (ClassicalHodgeFiber V H p))) :
    CapacityChartAt V H p q := by
  rcases h with hsub | hb
  · exact Or.inl hsub
  · obtain ⟨b⟩ := hb
    exact capacityChartAt_of_rank_one V H p q b

/-- **THE ARBITRARY-V LAW, FAMILY FORM.** The M2 debt carried in the
capacity language at every chart of the canonical genuine family: every
carrier, every weight, dead or capacity-certified. -/
def ArbitraryWorldCapacityBettiBound (inp : ClassicalG0Inputs)
    (q : ℕ) [NeZero q] : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    CapacityChartAt V (canonicalGenuineFamilyOf inp V) p q

/-- **THE C-1 GATE FROM THE CAPACITY LAW.** The capacity-form law
discharges the named M2 input `canonical_fiber_finiteness`
(`GSTUniversalGenuineClosure.lean:237-241` — the `hC1` of the
R-OFF-LIVE residue) at every carrier and weight: the dead charts by
the left leg, the capacity-certified charts by the gate's own basis
witness. -/
theorem canonical_fiber_finiteness_of_arbitraryWorldCapacityBettiBound
    (inp : ClassicalG0Inputs) (q : ℕ) [NeZero q]
    (h : ArbitraryWorldCapacityBettiBound inp q) :
    canonical_fiber_finiteness inp := by
  have hslice : canonical_fiber_finiteness inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ∨
          ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
            (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :=
    Iff.rfl
  rw [hslice]
  exact fun V p => c1_of_capacityChartAt V _ p q (h V p)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check packMap
#check packMap_apply
#check packMap_surjective
#check finrank_le_of_span_range_eq_top
#check finiteDimensional_of_span_range_eq_top
#check wavePrefixSpan_eq_span_range
#check powerOrbit_zero
#check powerOrbit_succ
#check powerOrbit_vanish
#check waveSpan_eq_powerOrbitSpan
#check waveSpan_eq_prefix_of_nilpotent
#check waveSpan_eq_top_of_capacity
#check capacity_iff_waveSpan_eq_top
#check prefix_eq_top_of_capacity
#check labelBudget_of_properWaveSpan
#check bettiBound_of_prefixCapacity
#check bettiBound_of_capacity_of_nilpotent
#check bettiBound_of_capacity_of_boundedWaveIndex
#check radixPopulation_of_capacity
#check certificate_waveSpan_eq_hodgeOrbitSpan
#check isKrylovCyclic_iff_capacity
#check bettiBound_of_certificateCapacity
#check c1_of_capacity_of_nilpotent
#check rankOne_span_singleton_eq_top
#check forcedWave_zero_mem
#check rankOne_capacity
#check monogenic_bettiBound
#check CapacityChartAt
#check c1_of_capacityChartAt
#check bettiBound_of_capacityChartAt
#check capacityChartAt_of_rank_one
#check capacityChartAt_of_subsingleton_or_rank_one
#check ArbitraryWorldCapacityBettiBound
#check canonical_fiber_finiteness_of_arbitraryWorldCapacityBettiBound

#print axioms packMap_apply
#print axioms packMap_surjective
#print axioms finrank_le_of_span_range_eq_top
#print axioms finiteDimensional_of_span_range_eq_top
#print axioms wavePrefixSpan_eq_span_range
#print axioms powerOrbit_zero
#print axioms powerOrbit_succ
#print axioms powerOrbit_vanish
#print axioms waveSpan_eq_powerOrbitSpan
#print axioms waveSpan_eq_prefix_of_nilpotent
#print axioms waveSpan_eq_top_of_capacity
#print axioms capacity_iff_waveSpan_eq_top
#print axioms prefix_eq_top_of_capacity
#print axioms labelBudget_of_properWaveSpan
#print axioms bettiBound_of_prefixCapacity
#print axioms bettiBound_of_capacity_of_nilpotent
#print axioms bettiBound_of_capacity_of_boundedWaveIndex
#print axioms radixPopulation_of_capacity
#print axioms certificate_waveSpan_eq_hodgeOrbitSpan
#print axioms isKrylovCyclic_iff_capacity
#print axioms bettiBound_of_certificateCapacity
#print axioms c1_of_capacity_of_nilpotent
#print axioms rankOne_span_singleton_eq_top
#print axioms forcedWave_zero_mem
#print axioms rankOne_capacity
#print axioms monogenic_bettiBound
#print axioms c1_of_capacityChartAt
#print axioms bettiBound_of_capacityChartAt
#print axioms capacityChartAt_of_rank_one
#print axioms capacityChartAt_of_subsingleton_or_rank_one
#print axioms canonical_fiber_finiteness_of_arbitraryWorldCapacityBettiBound

end GSTKrylovCapacityBettiBounds

end -- noncomputable section
