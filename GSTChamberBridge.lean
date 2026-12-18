/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/

/-!
# THE CHAMBER BRIDGE — obligation D, surgical (round 4, R4-D-1)

Audit defect: `GSTChamberIdentification` restates the carry law as "the
identification" but never states the actual claim — that the obstruction
charge (the Bockstein side) FACTORS THROUGH the compressed chamber map.

## Ledger

* `ChamberFactorization β compress charge` — THE FACTORIZATION CRITERION
  (`factor : ∀ a, β a = charge (compress a)`); `range_le_range_of_factorization`
  — THE RANK COROLLARY (strict gain) `AddMonoidHom.range β ≤ AddMonoidHom.range
  charge`, one application of the factor law (no surjectivity/finrank/coordinates);
  `chamberFactorization_iff` / `ChamberFactorization.comp_read` — THE ONE-STEP
  REDUCTION (criterion = its pointwise law) and stability under additive reads.
* `chamberFactorization` — the corpus chamber datum IS an instance
  (`Omega m B = B ∘ sumMap m`, RankInequality:121-126); `Omega_range_le'` is the
  additive-subgroup form of the corpus bound `Omega_range_le` (:187-191), now
  a corollary of the abstract gain.
* `GeometricChamberIdentification inp V p m` — THE IDENTIFICATION TYPE at the G0
  datum (`ClassicalG0Inputs`): `ChamberFactorization (actualBockstein inp V p m)
  (chamberCompression V p m) (compressedCharge inp V p)` — a THEOREM here
  (`geometricChamberIdentification`), equivalent to its pointwise law; gain:
  `geometric_packetCharge_mem_range_cycleClass`.
* `chargeLayer_factorization` — the corpus's genuine torsion Bockstein
  (`GSTArbitraryChargeLayer.ChargeLayer.delta`) factors through the mod-`ell`
  read; `hzero` is the vanishing of the factored composite.

## Honesty ledger

* `ClassicalG0Inputs` (GSTCanonicalGenuineFamily:124-213) carries NO Bockstein
  field; the corpus's only constructed Bockstein is the weight-zero zero charge
  (`weightZeroChargeLayer`, `GSTChartExactnessFiniteWorld.finiteWorldBockstein`
  :152), the positive-weight Bockstein is the named unproven input
  `PositiveWeightChargeCondition` (RESIDUAL-D1).  So `actualBockstein` is the
  CLOSEST CORPUS OBJECT, not a torsion Bockstein: the chamber obstruction map
  `Omega m (inp.cycleClass V p)` through which `GSTChamberIdentification` couples
  the carry (:21-24, :104-105).  The torsion Bockstein cannot be typed against
  the ℚ-chamber compression (coefficient doctrine); the torsion side is bridged
  separately (§4) and the two-layer identification remains RESIDUAL-D1.
* The address count `m` is an explicit parameter (the corpus compression
  `sumMap m` is indexed by it).
* Mathlib v4.33.0-rc2 names grep-verified in /tmp/mathlib-rc2/full:
  `AddMonoidHom.range`/`mem_range` (to_additive, Algebra/Group/Subgroup/Ker.lean:67,79),
  `AddMonoidHom.comp_apply` (Algebra/Group/Hom/Defs.lean:806),
  `LinearMap.toAddMonoidHom` (Algebra/Module/LinearMap/Defs.lean:404),
  `LinearMap.mem_range` (Algebra/Module/Submodule/Range.lean:68).
  No `sorry`, no new axioms, no `native_decide`.
-/

import GSTChamberIdentification
import GSTArbitraryChargeLayer
import GSTCanonicalGenuineFamily

noncomputable section

namespace GSTChamberBridge

open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTChamberRankInequality GSTCanonicalGenuineFamily

/-! ## §1 The abstract factorization criterion -/

/-- **THE FACTORIZATION CRITERION.** The obstruction charge `β : A →+ B` factors
through the compressed chamber map `compress : A →+ C` via `charge : C →+ B`. -/
structure ChamberFactorization {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (β : A →+ B) (compress : A →+ C) (charge : C →+ B) : Prop where
  /-- The per-cycle factor law. -/
  factor : ∀ a, β a = charge (compress a)

/-- **THE RANK COROLLARY (the strict gain).** `range β ≤ range charge` by one
application of the factor law through `AddMonoidHom.mem_range`. -/
theorem range_le_range_of_factorization {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {β : A →+ B} {compress : A →+ C} {charge : C →+ B}
    (h : ChamberFactorization β compress charge) :
    AddMonoidHom.range β ≤ AddMonoidHom.range charge := by
  intro b hb
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hb
  exact AddMonoidHom.mem_range.mpr ⟨compress a, (h.factor a).symm⟩

/-- **THE ONE-STEP REDUCTION.** The criterion is equivalent to its pointwise law. -/
theorem chamberFactorization_iff {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {β : A →+ B} {compress : A →+ C} {charge : C →+ B} :
    ChamberFactorization β compress charge ↔ ∀ a, β a = charge (compress a) :=
  ⟨fun h => h.factor, fun h => ⟨h⟩⟩

/-- **Stability under reads.** Any additive read `g : B →+ B'` of the obstruction
charge still factors through the compression, with charge `g ∘ charge`. -/
theorem ChamberFactorization.comp_read {A B B' C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup B'] [AddCommGroup C] {β : A →+ B} {compress : A →+ C} {charge : C →+ B}
    (g : B →+ B') (h : ChamberFactorization β compress charge) :
    ChamberFactorization (g.comp β) compress (g.comp charge) where
  factor a := by rw [AddMonoidHom.comp_apply, h.factor a, AddMonoidHom.comp_apply]

/-! ## §2 The corpus chamber datum is an instance -/

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- **THE CORPUS CHAMBER FACTORIZATION.** The chamber obstruction map `Omega m B`
(RankInequality:121-126) factors through the chamber compression `sumMap m` (:94-101)
via the coupling `B`: `Omega m B = B.comp (sumMap m)` as an instance of the criterion. -/
theorem chamberFactorization (m : ℕ) (B : V →ₗ[ℚ] W) :
    ChamberFactorization (Omega m B).toAddMonoidHom (sumMap m).toAddMonoidHom
      B.toAddMonoidHom where
  factor w := Omega_apply m B w

/-- **The strict gain at the corpus chamber**: additive-subgroup form of the corpus
bound `Omega_range_le` (RankInequality:187) via the abstract corollary. -/
theorem Omega_range_le' (m : ℕ) (B : V →ₗ[ℚ] W) :
    AddMonoidHom.range (Omega m B).toAddMonoidHom ≤ AddMonoidHom.range B.toAddMonoidHom :=
  range_le_range_of_factorization (chamberFactorization m B)

/-- Submodule form of the same gain (`LinearMap.range_toAddSubgroup` is `rfl`). -/
theorem Omega_linearMap_range_le (m : ℕ) (B : V →ₗ[ℚ] W) :
    LinearMap.range (Omega m B) ≤ LinearMap.range B := by
  intro x hx
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hx
  exact LinearMap.mem_range.mpr ⟨sumMap m w, (Omega_apply m B w).symm⟩

/-! ## §3 The identification type at the G0 datum -/

/-- **THE CHAMBER COMPRESSION at the G0 datum** (cited: the corpus packet charge-sum
map `GSTChamberRankInequality.sumMap`, RankInequality:94-101): an `m`-address packet
of codimension-`p` algebraic cycles (Stage2D:41) compressed to its total cycle. -/
def chamberCompression (V : SmoothProjectiveComplexScheme) (p m : ℕ) :
    (Fin m → codimensionCycles V.X p) →+ codimensionCycles V.X p :=
  (sumMap m).toAddMonoidHom

/-- **THE COMPRESSED CHARGE at the G0 datum** (cited: the G0-C cycle class
`ClassicalG0Inputs.cycleClass`, GSTCanonicalGenuineFamily:181-183). -/
def compressedCharge (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    codimensionCycles V.X p →+ RationalSingularCohomology (inp.analytification V) (2 * p) :=
  (inp.cycleClass V p).toAddMonoidHom

/-- **THE ACTUAL OBSTRUCTION CHARGE at the G0 datum** — closest corpus object to the
(absent) Bockstein: the chamber obstruction map `Omega m (inp.cycleClass V p)`. -/
def actualBockstein (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p m : ℕ) :
    (Fin m → codimensionCycles V.X p) →+
      RationalSingularCohomology (inp.analytification V) (2 * p) :=
  (Omega m (inp.cycleClass V p)).toAddMonoidHom

/-- **THE IDENTIFICATION TYPE.** The geometric chamber identification at the G0
datum is exactly the factorization criterion at the three corpus maps. -/
def GeometricChamberIdentification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p m : ℕ) : Prop :=
  ChamberFactorization (actualBockstein inp V p m) (chamberCompression V p m)
    (compressedCharge inp V p)

/-- **THE ONE-STEP REDUCTION (G0 form).** The identification is equivalent to the
per-cycle law `∀ w, actualBockstein inp V p m w = compressedCharge inp V p (chamberCompression V p m w)`. -/
theorem geometricChamberIdentification_iff (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p m : ℕ) :
    GeometricChamberIdentification inp V p m ↔
      ∀ w : Fin m → codimensionCycles V.X p,
        actualBockstein inp V p m w = compressedCharge inp V p (chamberCompression V p m w) :=
  chamberFactorization_iff

/-- **THE IDENTIFICATION IS A THEOREM at the corpus maps**: a packet's charge is the
class of its total cycle (`Omega_apply` at the G0-C coupling). -/
theorem geometricChamberIdentification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p m : ℕ) :
    GeometricChamberIdentification inp V p m where
  factor w := Omega_apply m (inp.cycleClass V p) w

/-- **The strict gain at the G0 datum**: the packet charge lands in the range of the
genuine G0-C map — the space of algebraic cycle classes. -/
theorem geometric_packetCharge_mem_range_cycleClass (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p m : ℕ) (w : Fin m → codimensionCycles V.X p) :
    Omega m (inp.cycleClass V p) w ∈ LinearMap.range (inp.cycleClass V p) :=
  LinearMap.mem_range.mpr ⟨sumMap m w, (Omega_apply m (inp.cycleClass V p) w).symm⟩

/-! ## §4 The genuine torsion Bockstein factors through the mod-`ell` read -/

/-- **The corpus's actual Bockstein** (`GSTArbitraryChargeLayer.ChargeLayer.delta`)
factors through the compression of the integral lattice to finite coefficients, the
mod-`ell` read `L.red` (constructed layer: `weightZeroChargeLayer`). -/
theorem chargeLayer_factorization {ell : ℕ} {Λ B T : Type*} [AddCommGroup Λ]
    [AddCommGroup B] [AddCommGroup T] (L : GSTArbitraryChargeLayer.ChargeLayer ell Λ B T) :
    ChamberFactorization (L.delta.comp L.red) L.red L.delta where
  factor a := AddMonoidHom.comp_apply L.delta L.red a

/-- The factored charge vanishes on the lattice: `hzero` in range form. -/
theorem chargeLayer_range_red_le_ker_delta {ell : ℕ} {Λ B T : Type*} [AddCommGroup Λ]
    [AddCommGroup B] [AddCommGroup T] (L : GSTArbitraryChargeLayer.ChargeLayer ell Λ B T) :
    AddMonoidHom.range L.red ≤ AddMonoidHom.ker L.delta := by
  intro b hb
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hb
  exact AddMonoidHom.mem_ker.mpr (L.hzero a)

#print axioms range_le_range_of_factorization
#print axioms geometricChamberIdentification

end GSTChamberBridge

end
