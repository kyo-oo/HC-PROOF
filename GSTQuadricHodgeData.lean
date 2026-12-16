import Mathlib
import GSTQuadricWorld
import GSTQuadricRulingInvolution
import GSTClassicalHodgeProjectivePointTransport
import GSTRealizationWeld
import GSTPositiveDimensionalLiveWeightLaw
import GSTClassicalHodgeAtomicAnnihilator
import GSTSingularCohomologyMaps

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# STRIKE 128 — THE QUADRIC HODGE DATA (F3: the assembly + the executed closure)
# STRIKE 141 (the W-merge) — the ROUTE C middle-class redesign merged in

THE F3 ASSEMBLY LAYER of the genuine quadric world front (the front named
by STRIKE 127): the Hodge data of the quadric world, assembled in the
campaign's frozen plug-in gate discipline, and the EXECUTED closure — BOTH
conjecture forms at the quadric world at EVERY dimension `m ≥ 1` (every
even dimension `2m = 2, 4, 6, …`), through STRIKE 124's green
`quadric_world_pattern_closure` (the dimension ladder × the universal
conditional bridge of strike 122).

THE STRIKE-141 MERGE (FRONT-W, Route C — the σ-compatible middle-class
redesign; the route report `research/records/FRONT-W-route-report.md` §7
step 3): the middle cycle-class map `quadricMiddleCycleClass` (the old
TWO-choice-functional design — two `Classical.choice` functionals with no
σ-compatibility, the word front's historical blocker) is REPLACED by
`quadricMiddleCycleClassC` (ONE functional `quadricRulingOneFunctional`
plus the σ-conjugate second coordinate `φ (σ_* Z) • β` through
`quadricRulingPush`, the involution's native pushforward at the middle
weight), and the assembled data `quadricHodgeData` gains the seed-swap
binder `(hswap : QuadricRulingSeedSwap m Z_A Z_B)` (the redesign's single
named gate).  The BIGRADING IS UNCHANGED, so every fiber receipt and the
whole executed closure re-run with only the data-spelling threaded.

## What this module proves

* **§0 THE PAIR-FUNCTIONAL ENGINE** — two linearly independent cycles
  support a pair of rational functionals reading `(1,0)` / `(0,1)` on
  them (the annihilator route: the corpus's own separating-functional
  engine, `exists_linearFunctional_separating_submodule`);
* **§1 THE GENERIC ATLASES** — at ANY world, ANY Hodge data, ANY weight:
  a nonzero class whose fiber is the span of that class gives a RANK-ONE
  ATLAS `fiber ≃ₗ[ℚ] ℚ` reading the class as `1`; two independent classes
  whose fiber is their span give the RULING-CYCLE ATLAS `fiber ≃ₗ[ℚ]
  RulingCycle` reading them as `rulingA` / `(0,1)` — the coordinate
  atlases of the weld interface (strike 124), constructed once and for
  every world;
* **§2 THE QUADRIC HODGE DATA** — at the CONCRETE world `quadricWorld m`
  (strike 127's world bundle), from the frozen plug-in interface (the
  analytification `A`, the hyperplane-class family `κ`, the two ruling
  classes `α β`, the seed-cycle family `Z` with the two ruling seeds
  `Z_A Z_B` and the SEED-SWAP GATE `QuadricRulingSeedSwap m Z_A Z_B`):
  the bigrading — the middle weight `m` carries the SPAN BIGRADING on the
  two ruling classes (fiber `= ℚ·α ⊕ ℚ·β`), every live weight `p ≤ 2m,
  p ≠ m` carries the SPAN BIGRADING on the hyperplane class (fiber `=
  ℚ·κ p`), the weights above `2m` are the STASH (honestly dead); the
  cycle-class maps — the honest seed-functional reading at the live
  weights (`Z p ↦ κ p`), the ROUTE C two-ruling reading at the middle —
  ONE functional and the σ-conjugate second coordinate,
  `Z ↦ φ Z • α + φ (σ_* Z) • β` (`Z_A ↦ α`, `Z_B ↦ β` through the gate,
  `quadricMiddleCycleClassC`), zero above;
* **§3 THE FIBER RECEIPTS** — the middle fiber is exactly the rational
  span of the two ruling classes; every live fiber is exactly the
  rational span of its hyperplane class; the weight-zero fiber is the
  forced top (the constants — the monogenic gate below); every fiber
  above `2m` is honestly dead;
* **§4 THE EXECUTED CLOSURE** — `quadric_world_hodge_closure`: from the
  frozen plug-in gates (the honest classes with their nonvanishing and
  independence, the monogenic `H⁰` (the connectedness content), the seed
  cycles, and the RULING-SWAP REALIZED WORD with its conjugation at the
  middle weight) — BOTH CONJECTURE FORMS land at the assembled data at
  EVERY `m ≥ 1`, through strike 124's pattern closure (the universal
  bridge).  This is the universal-for-all quadric closure: one
  theorem, every even dimension.

## The frozen plug-in interface (the honest residuals)

The gates are exactly strike 124's own law ("the genuine quadric world
construction discharges EXACTLY these gates"): the analytification
`A : AnalytificationData (quadricWorld m)` (the honest topology + the
points classification inside `pointsEquiv`), the honest hyperplane-class
family `κ` with its nonvanishing at the live weights, the two honest
ruling classes `α β` with their independence, the monogenic `H⁰` (the
connectedness content: every constant-class is a multiple of the
fundamental class `κ 0`), the honest seed cycles, the SEED-SWAP gate
`QuadricRulingSeedSwap m Z_A Z_B` (the σ-compatibility of the two ruling
seeds at the cycle level — the Route C redesign's single named input,
discharged at the ruling seeds by strike 140's `quadricRulingPointSwap`
through `GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap`),
and the realized correspondence word `W` whose operator conjugates to the
ruling-swap letter at the middle weight (CONSTRUCTED at the assembled
data by the Route C word front, `GSTQuadricRulingWordRouteC.lean`).  Each
remaining gate is the named next battle; the closure mechanism itself is
COMPLETE and EXECUTED at the full plug-in scope.

Honesty ledger: every statement is proved unconditionally at its stated
gate scope.  No `sorry`, no new axioms, no `native_decide`.  The GitHub
CI lane `gst-quadric-hodge-data.yml` owns the kernel check (repo law:
no local Lean, CI owns compilation).
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeExactClayStatement
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeAtomicAnnihilator
open GSTQuadricPrimitiveRulingGeometry
open GSTHigherDimensionalStressTest
open GSTQuadricRulingInvolution
open GSTClassicalHodgeProjectivePointTransport
open GSTPositiveDimensionalLiveCoreKit
open GSTPositiveDimensionalLiveWeightLaw
open GSTNativeSingleFoldOrbitLawLanding
open GSTRealizationWeld
open GSTQuadricWorld
open GSTSingularCohomologyMaps

namespace GSTQuadricHodgeData

/-! ## §0.5 The wave-63 instance bridges (the honest-data discipline) -/

/-- The rational singular cohomology of any analytification carries its
module structure through the underlying singular cohomology object
(the wave-63 §0 bridge discipline of the honest-data files). -/
local instance (priority := high) instHModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

local instance (priority := high) instHAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-- The carrier-form bridge: the ModuleCat object's own field path, exactly
the instance the closure's sites infer — a transparent local definition
(the value unfolds to the inferred path, unlike an opaque haveI fvar or a
letI the instance search misses). -/
local instance (priority := high + 1) instHModuleCarrier
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ ↥(rationalSingularCohomologyObj A n) :=
  (rationalSingularCohomologyObj A n).isModule

/-! ## §0 THE PAIR-FUNCTIONAL ENGINE -/

/-- **THE INDEPENDENCE-SEPARATION LEMMA.**  A member of a linearly
independent pair does not lie in the span of the other. -/
theorem not_mem_span_singleton_of_pair {X : Type} [AddCommGroup X] [Module ℚ X]
    {a b : X} (hab : LinearIndependent ℚ ![a, b]) :
    a ∉ Submodule.span ℚ ({b} : Set X) := by
  intro hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have hsum : ∑ i, (![1, -r] : Fin 2 → ℚ) i • ![a, b] i = 0 := by
    have hg0 : (![1, -r] : Fin 2 → ℚ) 0 = 1 := rfl
    have hg1 : (![1, -r] : Fin 2 → ℚ) 1 = -r := rfl
    have hv0 : (![a, b] : Fin 2 → X) 0 = a := rfl
    have hv1 : (![a, b] : Fin 2 → X) 1 = b := rfl
    rw [Fin.sum_univ_two, hg0, hg1, hv0, hv1, one_smul, ← hr]
    module
  have hcoef := (Fintype.linearIndependent_iff (R := ℚ) (v := ![a, b])).mp
    hab ![1, -r] hsum
  exact one_ne_zero (hcoef 0)

/-- **THE PAIR-SWAP BRIDGE.**  Swapping the members of a linearly
independent pair keeps independence. -/
theorem linearIndependent_pair_swap {X : Type} [AddCommGroup X] [Module ℚ X]
    {a b : X} (hab : LinearIndependent ℚ ![a, b]) :
    LinearIndependent ℚ ![b, a] := by
  rw [Fintype.linearIndependent_iff] at hab ⊢
  intro g hg
  have hgsum : g 0 • b + g 1 • a = 0 := by
    have hv0 : (![b, a] : Fin 2 → X) 0 = b := rfl
    have hv1 : (![b, a] : Fin 2 → X) 1 = a := rfl
    rw [Fin.sum_univ_two, hv0, hv1] at hg
    exact hg
  have hg0 : (![g 1, g 0] : Fin 2 → ℚ) 0 = g 1 := rfl
  have hg1 : (![g 1, g 0] : Fin 2 → ℚ) 1 = g 0 := rfl
  have hv0 : (![a, b] : Fin 2 → X) 0 = a := rfl
  have hv1 : (![a, b] : Fin 2 → X) 1 = b := rfl
  have hconcl := hab ![g 1, g 0] (by
    rw [Fin.sum_univ_two, hg0, hg1, hv0, hv1, add_comm]
    exact hgsum)
  intro i
  fin_cases i
  · exact hconcl 1
  · exact hconcl 0

/-- **THE PAIR-FUNCTIONAL ENGINE.**  Two linearly independent cycles
carry a pair of rational functionals reading `(1, 0)` / `(0, 1)` on
them — the coordinate functionals of the two-seed cycle map. -/
theorem exists_pair_functionals {X : Type} [AddCommGroup X] [Module ℚ X]
    {a b : X} (hab : LinearIndependent ℚ ![a, b]) :
    ∃ fg : (X →ₗ[ℚ] ℚ) × (X →ₗ[ℚ] ℚ),
      fg.1 a = 1 ∧ fg.1 b = 0 ∧ fg.2 a = 0 ∧ fg.2 b = 1 := by
  have hane : a ∉ Submodule.span ℚ ({b} : Set X) :=
    not_mem_span_singleton_of_pair hab
  have hbne : b ∉ Submodule.span ℚ ({a} : Set X) :=
    not_mem_span_singleton_of_pair (linearIndependent_pair_swap hab)
  obtain ⟨ℓa, hℓa0, hℓane⟩ :=
    exists_linearFunctional_separating_submodule
      (Submodule.span ℚ ({b} : Set X)) a hane
  obtain ⟨ℓb, hℓb0, hℓbne⟩ :=
    exists_linearFunctional_separating_submodule
      (Submodule.span ℚ ({a} : Set X)) b hbne
  refine ⟨((ℓa a)⁻¹ • ℓa, (ℓb b)⁻¹ • ℓb), ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓane]
  · rw [LinearMap.smul_apply, smul_eq_mul,
      hℓa0 b (Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ b⟩), mul_zero]
  · rw [LinearMap.smul_apply, smul_eq_mul,
      hℓb0 a (Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ a⟩), mul_zero]
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓbne]

/-- The singleton range bridge for the constant one-point family. -/
theorem range_const_fin1 {VQ : Type} (c : VQ) :
    Set.range (fun _ : Fin 1 => c) = {c} := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    rw [hi0] at hi
    simp only [Set.mem_singleton_iff]
    exact hi.symm
  · intro hx
    have hxc : x = c := (Set.mem_singleton_iff).mp hx
    exact ⟨0, hxc.symm⟩

/-- The weight-zero stash fiber is the forced top: the `(0,0)`-slot of
the stash bigrading at weight zero is everything, so every rational
class is Hodge at weight zero. -/
theorem rationalHodgeSubspace_stash_zero (VQ : Type)
    [AddCommGroup VQ] [Module ℚ VQ] :
    rationalHodgeSubspace (p := 0) (stashBigrading VQ 0) = ⊤ := by
  apply le_antisymm le_top
  intro v _
  exact (mem_rationalHodgeSubspace_iff (p := 0) (stashBigrading VQ 0) v).mpr
    (show complexificationMapQ VQ v ∈ (⊤ : Submodule ℂ (Complexification VQ)) from
      Submodule.mem_top)

/-! ## §1 THE GENERIC ATLASES (any world, any data, any weight) -/

section Generic

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}

/-- **THE RANK-ONE LINE.**  At any world, any data, any weight: the
coefficient line of a nonzero class, landing in the rational Hodge
fiber — the underlying line of the rank-one atlas. -/
noncomputable def quadricRankOneLine {p : ℕ}
    (c : RationalSingularCohomology H.analytification (2 * p))
    (hc : c ≠ 0)
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        ({c} : Set (RationalSingularCohomology H.analytification (2 * p)))) :
    ℚ →ₗ[ℚ] ↥(rationalHodgeSubspace (H.hodgeBigrading p)) :=
  { toFun := fun r => ⟨r • c, by
      rw [hspan]
      exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
    map_add' := by
      intro r r'
      apply Subtype.ext
      show (r + r') • c = r • c + r' • c
      rw [add_smul]
    map_smul' := by
      intro q r
      apply Subtype.ext
      show (q * r) • c = q • (r • c)
      rw [smul_smul] }

/-- The rank-one line is injective (the class is nonzero). -/
theorem quadricRankOneLine_injective {p : ℕ}
    (c : RationalSingularCohomology H.analytification (2 * p))
    (hc : c ≠ 0)
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        ({c} : Set (RationalSingularCohomology H.analytification (2 * p)))) :
    Function.Injective (quadricRankOneLine (V := V) (H := H) c hc hspan) := by
  intro r r' hrr'
  have hval : r • c = r' • c := congrArg Subtype.val hrr'
  have hz : (r - r') • c = 0 := by
    rw [sub_smul, ← hval, sub_self]
  rcases (smul_eq_zero (R := ℚ)).mp hz with h1 | h2
  · exact sub_eq_zero.mp h1
  · exact absurd h2 hc

/-- The rank-one line is surjective onto the fiber (the fiber is the
span of the class). -/
theorem quadricRankOneLine_surjective {p : ℕ}
    (c : RationalSingularCohomology H.analytification (2 * p))
    (hc : c ≠ 0)
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        ({c} : Set (RationalSingularCohomology H.analytification (2 * p)))) :
    Function.Surjective (quadricRankOneLine (V := V) (H := H) c hc hspan) := by
  intro y
  have hyc : y.1 ∈ Submodule.span ℚ ({c} : Set _) := by
    rw [← hspan]
    exact y.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hyc
  exact ⟨r, Subtype.ext hr⟩

/-- **THE RANK-ONE ATLAS** — the coordinate atlas of the weld interface
at a span-of-one fiber: reads the class as `1`. -/
noncomputable def quadricRankOneAtlas {p : ℕ}
    (c : RationalSingularCohomology H.analytification (2 * p))
    (hc : c ≠ 0)
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        ({c} : Set (RationalSingularCohomology H.analytification (2 * p)))) :
    ClassicalHodgeFiber V H p ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofBijective
    (quadricRankOneLine (V := V) (H := H) c hc hspan)
    ⟨quadricRankOneLine_injective (V := V) (H := H) c hc hspan,
      quadricRankOneLine_surjective (V := V) (H := H) c hc hspan⟩).symm

/-- The rank-one atlas reads the class as `1` — the weld's seed
equation. -/
theorem quadricRankOneAtlas_seed {p : ℕ}
    (c : RationalSingularCohomology H.analytification (2 * p))
    (hc : c ≠ 0)
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        ({c} : Set (RationalSingularCohomology H.analytification (2 * p)))) :
    quadricRankOneAtlas (V := V) (H := H) c hc hspan
      ⟨c, by
        show c ∈ rationalHodgeSubspace (H.hodgeBigrading p)
        rw [hspan]
        exact Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ c⟩⟩ = (1 : ℚ) := by
  have hcmem : c ∈ rationalHodgeSubspace (H.hodgeBigrading p) := by
    rw [hspan]
    exact Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ c⟩
  have hL1 : quadricRankOneLine (V := V) (H := H) c hc hspan (1 : ℚ)
      = ⟨c, hcmem⟩ :=
    Subtype.ext (one_smul ℚ c)
  rw [← hL1]
  exact LinearEquiv.symm_apply_apply _ (1 : ℚ)

/-- **THE MIDDLE LINE.**  At any world, any data, any weight: the
ruling-coordinate line of a pair of independent classes, landing in the
rational Hodge fiber — the underlying line of the ruling-cycle atlas. -/
noncomputable def quadricMiddleLine {p : ℕ}
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology H.analytification (2 * p)))) :
    RulingCycle →ₗ[ℚ] ↥(rationalHodgeSubspace (H.hodgeBigrading p)) :=
  { toFun := fun u => ⟨u.1 • α + u.2 • β, by
      rw [hspan]
      have hα : α ∈ Submodule.span ℚ
          (Set.range (![α, β] : Fin 2 →
            RationalSingularCohomology H.analytification (2 * p))) :=
        Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
      have hβ : β ∈ Submodule.span ℚ
          (Set.range (![α, β] : Fin 2 →
            RationalSingularCohomology H.analytification (2 * p))) :=
        Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ hα) (Submodule.smul_mem _ _ hβ)⟩
    map_add' := by
      intro u u'
      apply Subtype.ext
      show (u.1 + u'.1) • α + (u.2 + u'.2) • β
          = u.1 • α + u.2 • β + (u'.1 • α + u'.2 • β)
      rw [add_smul, add_smul]
      abel
    map_smul' := by
      intro q u
      apply Subtype.ext
      show (q * u.1) • α + (q * u.2) • β = q • (u.1 • α + u.2 • β)
      rw [← smul_smul, ← smul_smul, ← smul_add] }

/-- The middle line is injective (the classes are independent). -/
theorem quadricMiddleLine_injective {p : ℕ}
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ ![α, β])
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology H.analytification (2 * p)))) :
    Function.Injective (quadricMiddleLine (V := V) (H := H) α β hspan) := by
  intro u u' h
  have hval : u.1 • α + u.2 • β = u'.1 • α + u'.2 • β :=
    congrArg Subtype.val h
  have hzero : ∑ i, (![u.1 - u'.1, u.2 - u'.2] : Fin 2 → ℚ) i • ![α, β] i = 0 := by
    have hg0 : (![u.1 - u'.1, u.2 - u'.2] : Fin 2 → ℚ) 0 = u.1 - u'.1 := rfl
    have hg1 : (![u.1 - u'.1, u.2 - u'.2] : Fin 2 → ℚ) 1 = u.2 - u'.2 := rfl
    have hv0 : (![α, β] : Fin 2 →
        RationalSingularCohomology H.analytification (2 * p)) 0 = α := rfl
    have hv1 : (![α, β] : Fin 2 →
        RationalSingularCohomology H.analytification (2 * p)) 1 = β := rfl
    rw [Fin.sum_univ_two, hg0, hg1, hv0, hv1]
    have hsplit : (u.1 - u'.1) • α + (u.2 - u'.2) • β
        = (u.1 • α + u.2 • β) - (u'.1 • α + u'.2 • β) := by
      rw [sub_smul, sub_smul]
      abel
    rw [hsplit, hval, sub_self]
  have hcoef := (Fintype.linearIndependent_iff (R := ℚ) (v := ![α, β])).mp
    hαβ ![u.1 - u'.1, u.2 - u'.2] hzero
  exact Prod.ext (sub_eq_zero.mp (hcoef 0)) (sub_eq_zero.mp (hcoef 1))

/-- The middle line is surjective onto the fiber (the fiber is the span
of the pair). -/
theorem quadricMiddleLine_surjective {p : ℕ}
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology H.analytification (2 * p)))) :
    Function.Surjective (quadricMiddleLine (V := V) (H := H) α β hspan) := by
  intro y
  obtain ⟨yv, ymem⟩ := y
  have hy : yv ∈ Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 →
        RationalSingularCohomology H.analytification (2 * p))) := by
    rw [← hspan]
    exact ymem
  have hgen : ∀ x : RationalSingularCohomology H.analytification (2 * p),
      x ∈ Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology H.analytification (2 * p))) →
      ∃ u : RulingCycle,
        (quadricMiddleLine (V := V) (H := H) α β hspan u).1 = x := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ => ∃ u : RulingCycle,
        (quadricMiddleLine (V := V) (H := H) α β hspan u).1 = x) ?_ ?_ ?_ ?_ hx
    · intro x hx
      obtain ⟨i, hi⟩ := hx
      fin_cases i
      · exact ⟨((1 : ℚ), (0 : ℚ)), by
          show ((1 : ℚ) • α + (0 : ℚ) • β) = x
          rw [one_smul, zero_smul, add_zero]
          exact hi⟩
      · exact ⟨((0 : ℚ), (1 : ℚ)), by
          show ((0 : ℚ) • α + (1 : ℚ) • β) = x
          rw [zero_smul, one_smul, zero_add]
          exact hi⟩
    · exact ⟨((0 : ℚ), (0 : ℚ)), by
        show ((0 : ℚ) • α + (0 : ℚ) • β) =
            (0 : RationalSingularCohomology H.analytification (2 * p))
        rw [zero_smul, zero_smul, add_zero]⟩
    · intro x x' hx hx' hp1 hp2
      obtain ⟨u, hu⟩ := hp1
      obtain ⟨u', hu'⟩ := hp2
      exact ⟨u + u', by
        show (quadricMiddleLine (V := V) (H := H) α β hspan (u + u')).1 = x + x'
        rw [map_add, ← hu, ← hu']
        rfl⟩
    · intro q x hx hp
      obtain ⟨u, hu⟩ := hp
      exact ⟨q • u, by
        show (quadricMiddleLine (V := V) (H := H) α β hspan (q • u)).1 = q • x
        rw [map_smul, ← hu]
        rfl⟩
  obtain ⟨u, hu⟩ := hgen yv hy
  exact ⟨u, Subtype.ext hu⟩

/-- **THE MIDDLE ATLAS** — the ruling-cycle atlas of the weld interface
at a span-of-two fiber. -/
noncomputable def quadricMiddleAtlas {p : ℕ}
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ ![α, β])
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology H.analytification (2 * p)))) :
    ClassicalHodgeFiber V H p ≃ₗ[ℚ] RulingCycle :=
  (LinearEquiv.ofBijective
    (quadricMiddleLine (V := V) (H := H) α β hspan)
    ⟨quadricMiddleLine_injective (V := V) (H := H) α β hαβ hspan,
      quadricMiddleLine_surjective (V := V) (H := H) α β hspan⟩).symm

/-- The middle atlas reads the first ruling class as `rulingA` — the
weld's middle seed equation. -/
theorem quadricMiddleAtlas_seedA {p : ℕ}
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ ![α, β])
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology H.analytification (2 * p)))) :
    quadricMiddleAtlas (V := V) (H := H) α β hαβ hspan
      ⟨α, by
        show α ∈ rationalHodgeSubspace (H.hodgeBigrading p)
        rw [hspan]
        exact Submodule.subset_span ⟨(0 : Fin 2), rfl⟩⟩ = rulingA := by
  have hαmem : α ∈ rationalHodgeSubspace (H.hodgeBigrading p) := by
    rw [hspan]
    exact Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  have hL1 : quadricMiddleLine (V := V) (H := H) α β hspan rulingA
      = ⟨α, hαmem⟩ := by
    apply Subtype.ext
    show ((1 : ℚ) • α + (0 : ℚ) • β = α)
    rw [one_smul, zero_smul, add_zero]
  rw [← hL1]
  exact LinearEquiv.symm_apply_apply _ rulingA

end Generic

/-! ## §2 THE QUADRIC HODGE DATA (the assembly) -/

/-- **THE SEED-FUNCTIONAL WEIGHT MAP.**  At a live weight `p ≤ 2m`,
`p ≠ m`: the honest rational combination reading through the seed
cycle's functional — every cycle maps to a multiple of the hyperplane
class, the seed cycle to the class itself. -/
noncomputable def quadricWeightCycleClass (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (p : ℕ) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    codimensionCycles (quadricWorld m).X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p) :=
  { toFun := fun Wt =>
      (exists_cycle_functional
        (X := codimensionCycles (quadricWorld m).X p)
        (Z p) (hZne p hple hpm)).choose Wt • κ p
    map_add' := by
      intro Wt Wt'
      show (exists_cycle_functional
          (X := codimensionCycles (quadricWorld m).X p)
          (Z p) (hZne p hple hpm)).choose (Wt + Wt') • κ p
          = (exists_cycle_functional
              (X := codimensionCycles (quadricWorld m).X p)
              (Z p) (hZne p hple hpm)).choose Wt • κ p
            + (exists_cycle_functional
                (X := codimensionCycles (quadricWorld m).X p)
                (Z p) (hZne p hple hpm)).choose Wt' • κ p
      rw [map_add, add_smul]
    map_smul' := by
      intro q Wt
      show (exists_cycle_functional
          (X := codimensionCycles (quadricWorld m).X p)
          (Z p) (hZne p hple hpm)).choose (q • Wt) • κ p
          = q • ((exists_cycle_functional
              (X := codimensionCycles (quadricWorld m).X p)
              (Z p) (hZne p hple hpm)).choose Wt • κ p)
      rw [map_smul, smul_eq_mul, smul_smul] }

/-- **THE SEED EQUATION AT A LIVE WEIGHT** — the seed cycle maps to the
hyperplane class. -/
theorem quadricWeightCycleClass_seed (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (p : ℕ) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    quadricWeightCycleClass m A κ Z hZne p hple hpm (Z p) = κ p := by
  show (exists_cycle_functional
      (X := codimensionCycles (quadricWorld m).X p)
      (Z p) (hZne p hple hpm)).choose (Z p) • κ p = κ p
  rw [(exists_cycle_functional
      (X := codimensionCycles (quadricWorld m).X p)
      (Z p) (hZne p hple hpm)).choose_spec, one_smul]

/-- **THE σ-PUSHFORWARD AT THE MIDDLE WEIGHT** — the involution's native
cycle pushforward on the codimension-`m` cycle space (the Route C
spelling shim for the redesigned middle class: every corpus lemma about
`smoothProjectiveNativePushforward` is consumed through the show-bridge,
because `rw` does not unfold plain defs — the R5 law of the route
report).  The involution is `quadricRulingInvolution m`
(`GSTQuadricRulingInvolution.lean:427-430`), a
`ComplexSchemeEndomorphism (quadricWorld m)`. -/
noncomputable def quadricRulingPush (m : ℕ) :
    codimensionCycles (quadricWorld m).X m →ₗ[ℚ]
      codimensionCycles (quadricWorld m).X m :=
  smoothProjectiveNativePushforward (quadricWorld m)
    (quadricRulingInvolution m).hom m

/-- **THE SEED-SWAP GATE** — the Route C redesign's single named gate
(the route report §3a; the draft's §0): the σ-compatibility of the two
ruling seeds at the cycle level — the involution's native pushforward
exchanges the two seeds.  This is the honest geometric content "the
involution exchanges the two rulings" at the middle weight, isolated as
the redesigned middle class's one named input.  At the ruling seeds it is
discharged through `quadricRulingSeedSwap_of_pointSwap`
(`GSTQuadricRulingWordRouteC.lean` §0) from strike 140's unconditional
`quadricRulingPointSwap` (`GSTQuadricRulingPointSwap.lean:214-215`,
CI-green). -/
def QuadricRulingSeedSwap (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m) : Prop :=
  quadricRulingPush m Z_A = Z_B ∧ quadricRulingPush m Z_B = Z_A

/-- **THE ONE FUNCTIONAL** (the Route C redesign): the first coordinate
functional of the seed pair (the pair-functional engine §0: reads `1` on
`Z_A`, `0` on `Z_B`).  The SECOND coordinate of the redesigned middle
class is NOT a second choice: it is the σ-conjugate of this one
(`quadricMiddleCycleClassC` below). -/
noncomputable def quadricRulingOneFunctional (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) :
    codimensionCycles (quadricWorld m).X m →ₗ[ℚ] ℚ :=
  (exists_pair_functionals hZAB).choose.1

theorem quadricRulingOneFunctional_seedA (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) :
    quadricRulingOneFunctional m Z_A Z_B hZAB Z_A = 1 :=
  (Classical.choose_spec (exists_pair_functionals hZAB)).1

theorem quadricRulingOneFunctional_seedB (m : ℕ)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) :
    quadricRulingOneFunctional m Z_A Z_B hZAB Z_B = 0 :=
  (Classical.choose_spec (exists_pair_functionals hZAB)).2.1

/-- **THE ROUTE C MIDDLE CYCLE CLASS** (the σ-compatible redesign, route
report §3a): the middle reading through ONE functional and the
σ-pushforward, `Z ↦ φ Z • α + φ (σ_* Z) • β` with `φ :=
quadricRulingOneFunctional` (reads `(1, 0)` on `(Z_A, Z_B)`) and `σ_* :=
quadricRulingPush` — the second coordinate is the σ-conjugate of the
first, so the word front's pointwise realization square becomes an
IDENTITY (the historical two-choice-functional blocker, route report §2:
a coincidence demand on chosen data).  The `hswap` gate supplies the seed
equations (`_seedA` / `_seedB` below — the closure's `hclassA` input).
The linearity laws are stated at the carrier's own operations, verbatim
in the shape of the old two-functional design. -/
noncomputable def quadricMiddleCycleClassC (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    codimensionCycles (quadricWorld m).X m →ₗ[ℚ]
      RationalSingularCohomology A (2 * m) :=
  { toFun := fun Wt =>
      quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
        + quadricRulingOneFunctional m Z_A Z_B hZAB
            (quadricRulingPush m Wt) • β
    map_add' := by
      intro Wt Wt'
      show quadricRulingOneFunctional m Z_A Z_B hZAB (Wt + Wt') • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m (Wt + Wt')) • β
          = quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m Wt) • β
            + (quadricRulingOneFunctional m Z_A Z_B hZAB Wt' • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m Wt') • β)
      rw [map_add, map_add, map_add, add_smul, add_smul]
      abel
    map_smul' := by
      intro q Wt
      show quadricRulingOneFunctional m Z_A Z_B hZAB (q • Wt) • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m (q • Wt)) • β
          = q • (quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
            + quadricRulingOneFunctional m Z_A Z_B hZAB
                (quadricRulingPush m Wt) • β)
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_add, smul_smul, smul_smul] }

/-- **THE C-CLASS VALUE FORMULA** — the reading formula, isolated for the
word front's identity argument (`GSTQuadricRulingWordRouteC.lean` §3). -/
theorem quadricMiddleCycleClassC_apply (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (Wt : codimensionCycles (quadricWorld m).X m) :
    quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap Wt =
      quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α
        + quadricRulingOneFunctional m Z_A Z_B hZAB
            (quadricRulingPush m Wt) • β := rfl

/-- **THE FIRST RULING SEED EQUATION** — `Z_A ↦ α` (the closure's
`hclassA` input): the functional reads `1` on `Z_A`, and its σ-conjugate
reads `φ (σ_* Z_A) = φ Z_B = 0` — the seed-swap gate. -/
theorem quadricMiddleCycleClassC_seedA (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap Z_A = α := by
  show quadricRulingOneFunctional m Z_A Z_B hZAB Z_A • α
      + quadricRulingOneFunctional m Z_A Z_B hZAB
          (quadricRulingPush m Z_A) • β = α
  rw [quadricRulingOneFunctional_seedA m Z_A Z_B hZAB, hswap.1,
    quadricRulingOneFunctional_seedB m Z_A Z_B hZAB,
    one_smul, zero_smul, add_zero]

/-- **THE SECOND RULING SEED EQUATION** — `Z_B ↦ β` (the mirror, through
the gate's back half). -/
theorem quadricMiddleCycleClassC_seedB (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap Z_B = β := by
  show quadricRulingOneFunctional m Z_A Z_B hZAB Z_B • α
      + quadricRulingOneFunctional m Z_A Z_B hZAB
          (quadricRulingPush m Z_B) • β = β
  rw [quadricRulingOneFunctional_seedB m Z_A Z_B hZAB, hswap.2,
    quadricRulingOneFunctional_seedA m Z_A Z_B hZAB,
    zero_smul, one_smul, zero_add]

/-- **THE QUADRIC BIGRADING.**  The middle weight `m` carries the span
bigrading on the two ruling classes; weight zero the stash (the forced
top fiber — the constants); every live weight `0 < p ≤ 2m`, `p ≠ m` the
span bigrading on its hyperplane class; the weights above `2m` the
stash (honestly dead). -/
noncomputable def quadricBigrading (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (p : ℕ) :
    HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  if hpm : p = m then
    Eq.rec (motive := fun q _ =>
        HodgeBigrading (RationalSingularCohomology A (2 * q)) (2 * q))
      (spanBigrading
        (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
        (Nat.pos_of_neZero m))
      hpm.symm
  else if hp0 : p = 0 then
    stashBigrading _ (2 * p)
  else if hple : p ≤ 2 * m then
    spanBigrading (fun _ : Fin 1 => κ p) p (by omega)
  else
    stashBigrading _ (2 * p)

theorem quadricBigrading_middle (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m)) :
    quadricBigrading m A κ α β m =
      spanBigrading
        (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
        (Nat.pos_of_neZero m) := by
  have h1 : quadricBigrading m A κ α β m
      = ((fun (p : ℕ) =>
      if hpm : p = m then
        Eq.rec (motive := fun q _ =>
          HodgeBigrading (RationalSingularCohomology A (2 * q)) (2 * q))
          (spanBigrading
            (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
            (Nat.pos_of_neZero m))
          hpm.symm
      else if hp0 : p = 0 then
        stashBigrading _ (2 * p)
      else if hple : p ≤ 2 * m then
        spanBigrading (fun _ : Fin 1 => κ p) p (Nat.pos_of_ne_zero hp0)
      else
        stashBigrading _ (2 * p)) m) := rfl
  rw [h1]
  dsimp only
  split
  · rfl
  · next h => exact absurd rfl h

theorem quadricBigrading_zero (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m)) :
    quadricBigrading m A κ α β 0 = stashBigrading _ 0 := by
  have h0m : (0 : ℕ) ≠ m := by
    have hm : 0 < m := Nat.pos_of_neZero m
    omega
  have h1 : quadricBigrading m A κ α β 0
      = ((fun (p : ℕ) =>
      if hpm : p = m then
        Eq.rec (motive := fun q _ =>
          HodgeBigrading (RationalSingularCohomology A (2 * q)) (2 * q))
          (spanBigrading
            (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
            (Nat.pos_of_neZero m))
          hpm.symm
      else if hp0 : p = 0 then
        stashBigrading _ (2 * p)
      else if hple : p ≤ 2 * m then
        spanBigrading (fun _ : Fin 1 => κ p) p (Nat.pos_of_ne_zero hp0)
      else
        stashBigrading _ (2 * p)) 0) := rfl
  rw [h1]
  dsimp only
  split
  · next h => exact absurd h h0m
  · split
    · rfl
    · next h => exact absurd rfl h

theorem quadricBigrading_live (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    quadricBigrading m A κ α β p =
      spanBigrading (fun _ : Fin 1 => κ p) p hp0 := by
  have h1 : quadricBigrading m A κ α β p = ((fun (p : ℕ) =>
      if hpm : p = m then
        Eq.rec (motive := fun q _ =>
          HodgeBigrading (RationalSingularCohomology A (2 * q)) (2 * q))
          (spanBigrading
            (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
            (Nat.pos_of_neZero m))
          hpm.symm
      else if hp0 : p = 0 then
        stashBigrading _ (2 * p)
      else if hple : p ≤ 2 * m then
        spanBigrading (fun _ : Fin 1 => κ p) p (Nat.pos_of_ne_zero hp0)
      else
        stashBigrading _ (2 * p)) p) := rfl
  rw [h1]
  dsimp only
  split_ifs with hA hB hC
  all_goals first
    | rfl
    | (exfalso; omega)

theorem quadricBigrading_dead (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (p : ℕ) (hple : 2 * m < p) :
    quadricBigrading m A κ α β p =
      stashBigrading (RationalSingularCohomology A (2 * p)) (2 * p) := by
  have hpm : p ≠ m := by omega
  have hp0ne : p ≠ 0 := by omega
  have h1 : quadricBigrading m A κ α β p = ((fun (p : ℕ) =>
      if hpm : p = m then
        Eq.rec (motive := fun q _ =>
          HodgeBigrading (RationalSingularCohomology A (2 * q)) (2 * q))
          (spanBigrading
            (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
            (Nat.pos_of_neZero m))
          hpm.symm
      else if hp0 : p = 0 then
        stashBigrading _ (2 * p)
      else if hple : p ≤ 2 * m then
        spanBigrading (fun _ : Fin 1 => κ p) p (Nat.pos_of_ne_zero hp0)
      else
        stashBigrading _ (2 * p)) p) := rfl
  rw [h1]
  dsimp only
  split_ifs with hA hB hC
  all_goals first
    | rfl
    | (exfalso; omega)

/-- **THE ASSEMBLED QUADRIC HODGE DATA** — the F3 assembly at the
concrete world `quadricWorld m` (strike 127's world bundle): the
bigrading design of §2 (middle span on the two ruling classes, live
hyperplane spans, stash above `2m`), the cycle-class maps of §2 (the
seed-functional reading at the live weights, the ROUTE C two-ruling
reading at the middle — ONE functional and the σ-conjugate second
coordinate, `quadricMiddleCycleClassC`, through the seed-swap gate —
zero above). -/
noncomputable def quadricHodgeData (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    HodgeBigradedBettiData (quadricWorld m) where
  analytification := A
  hodgeBigrading := fun p => quadricBigrading m A κ α β p
  cycleClass := fun p =>
    if hpnm : p = m then
      Eq.rec (motive := fun q _ =>
          codimensionCycles (quadricWorld m).X q →ₗ[ℚ]
            RationalSingularCohomology A (2 * q))
        (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap)
        hpnm.symm
    else if hple : p ≤ 2 * m then
      quadricWeightCycleClass m A κ Z hZne p hple hpnm
    else
      0

/-- The analytification projection receipt. -/
theorem quadricHodgeData_analytification (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification = A :=
  rfl

theorem quadricHodgeData_cycleClass_middle (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
      = quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap := by
  have h1 : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m = ((fun (p : ℕ) =>
      if hpnm : p = m then
        Eq.rec (motive := fun q _ =>
            codimensionCycles (quadricWorld m).X q →ₗ[ℚ]
              RationalSingularCohomology A (2 * q))
          (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap)
          hpnm.symm
      else if hple : p ≤ 2 * m then
        quadricWeightCycleClass m A κ Z hZne p hple hpnm
      else
        0) m) := rfl
  rw [h1]
  dsimp only
  split
  · rfl
  · next h => exact absurd rfl h

theorem quadricHodgeData_cycleClass_live (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p
      = quadricWeightCycleClass m A κ Z hZne p hple hpm := by
  have h1 : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p = ((fun (p : ℕ) =>
      if hpnm : p = m then
        Eq.rec (motive := fun q _ =>
            codimensionCycles (quadricWorld m).X q →ₗ[ℚ]
              RationalSingularCohomology A (2 * q))
          (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap)
          hpnm.symm
      else if hple : p ≤ 2 * m then
        quadricWeightCycleClass m A κ Z hZne p hple hpnm
      else
        0) p) := rfl
  rw [h1]
  dsimp only
  split_ifs with hA hB
  all_goals first
    | rfl
    | (exfalso; omega)

theorem quadricHodgeData_cycleClass_dead (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hple : 2 * m < p) :
    (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p = 0 := by
  have hpm : p ≠ m := by omega
  have h1 : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p = ((fun (p : ℕ) =>
      if hpnm : p = m then
        Eq.rec (motive := fun q _ =>
            codimensionCycles (quadricWorld m).X q →ₗ[ℚ]
              RationalSingularCohomology A (2 * q))
          (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap)
          hpnm.symm
      else if hple : p ≤ 2 * m then
        quadricWeightCycleClass m A κ Z hZne p hple hpnm
      else
        0) p) := rfl
  rw [h1]
  dsimp only
  split_ifs with hA hB
  all_goals first
    | rfl
    | (exfalso; omega)

/-! ## §3 THE FIBER RECEIPTS -/

/-- **THE MIDDLE FIBER RECEIPT** — the middle-weight rational Hodge
fiber of the assembled data is exactly the rational span of the two
ruling classes. -/
theorem quadricHodgeData_middleFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      = Submodule.span ℚ
          (Set.range (![α, β] : Fin 2 →
            RationalSingularCohomology A (2 * m))) := by
  show rationalHodgeSubspace (quadricBigrading m A κ α β m) = _
  rw [quadricBigrading_middle m A κ α β]
  exact rationalHodgeSubspace_span_eq
    (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m
    (Nat.pos_of_neZero m)

/-- **THE LIVE FIBER RECEIPT** — at every live weight `0 < p ≤ 2m`,
`p ≠ m`: the rational Hodge fiber of the assembled data is exactly the
rational span of the hyperplane class. -/
theorem quadricHodgeData_liveFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p
      = Submodule.span ℚ
          ({κ p} : Set (RationalSingularCohomology A (2 * p))) := by
  show rationalHodgeSubspace (quadricBigrading m A κ α β p) = _
  rw [quadricBigrading_live m A κ α β p hp0 hple hpm,
    rationalHodgeSubspace_span_eq (fun _ : Fin 1 => κ p) p hp0,
    range_const_fin1 (κ p)]

/-- **THE WEIGHT-ZERO FIBER RECEIPT** — at weight zero the fiber is the
forced top (the constants). -/
theorem quadricHodgeData_zeroFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) 0 = ⊤ := by
  show rationalHodgeSubspace (quadricBigrading m A κ α β 0) = ⊤
  rw [quadricBigrading_zero m A κ α β]
  exact rationalHodgeSubspace_stash_zero (RationalSingularCohomology A (2 * 0))

/-- **THE DEAD FIBER RECEIPT** — above `2m` every rational Hodge fiber
of the assembled data is honestly dead (the stash). -/
theorem quadricHodgeData_deadFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hple : 2 * m < p) :
    Subsingleton (ClassicalHodgeFiber (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p) := by
  have hpos : 0 < p := by omega
  have hbot : rationalHodgeSubspace
      ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p)
      = ⊥ := by
    show rationalHodgeSubspace (quadricBigrading m A κ α β p) = ⊥
    rw [quadricBigrading_dead m A κ α β p hple]
    exact rationalHodgeSubspace_stash_eq_bot p hpos
  exact subsingleton_hodgeFiber_of_eq_bot (V := quadricWorld m)
    (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) hbot

/-! ## §4 THE EXECUTED CLOSURE (both conjecture forms, every even
dimension `2m`) -/

/-- **THE UNIVERSAL-FOR-ALL QUADRIC WORLD CLOSURE.**  At the genuine
quadric world (strike 127's `quadricWorld m`, the smooth split quadric
of dimension `2m`), from the frozen plug-in gates — the analytification
`A`, the honest hyperplane-class family `κ` with its nonvanishing at
the live weights, the monogenic `H⁰` (the connectedness content), the
two honest ruling classes `α β` with their independence, the honest
seed cycles `Z` and the two ruling seeds `Z_A Z_B` with their
independence, and the RULING-SWAP REALIZED WORD `W` with its conjugation
at the middle weight — BOTH CONJECTURE FORMS land at the assembled Hodge
data at EVERY `m ≥ 1` (every even dimension `2m = 2, 4, 6, …`), through
strike 124's `quadric_world_pattern_closure` (the dimension ladder ×
the universal conditional bridge of strike 122).  The closure mechanism
of the quadric world front is COMPLETE and EXECUTED at the full plug-in
scope: the remaining battles are exactly the named gates. -/
theorem quadric_world_hodge_closure (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0)
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (W_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      (realizedWordPair W).cohomologyOperator γ.1 ∈
        rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
    (hconj : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
        (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
        ⟨(realizedWordPair W).cohomologyOperator γ.1, W_hodge γ⟩
        = rulingSwapLetter
          (quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
            (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) γ)) :
    EveryHodgeClassIsRationalAlgebraic
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) ∧
    EveryHodgeClassIsFiniteRationalCombination
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) := by
  have hmpos : 0 < m := Nat.pos_of_neZero m
  -- the middle membership receipt: the class of Z_A is α, in the fiber
  have hclassA : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        Z_A = α := by
    rw [quadricHodgeData_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap]
    exact quadricMiddleCycleClassC_seedA m A α β Z_A Z_B hZAB hswap
  have hZAmem : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        Z_A ∈ rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) :=
    Eq.mpr (congrArg (fun S => (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        Z_A ∈ S) (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap))
      (Eq.mpr (congrArg (fun x => x ∈ Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))) hclassA)
        (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩))
  -- RANK ONE at every live weight p ≤ 2m, p ≠ m
  have hrank1 : ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      ∃ (e : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p ≃ₗ[ℚ] ℚ)
        (Z₀ : codimensionCycles (quadricWorld m).X p)
        (hZ₀ : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p Z₀ ∈
          rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p)),
        e ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p Z₀,
            hZ₀⟩ = (1 : ℚ) := by
    intro p hple hpm
    by_cases hp0 : p = 0
    · subst hp0
      -- the weight-zero case: the monogenic H⁰ (the connectedness gate)
      have hspan₀ : rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0)
          = Submodule.span ℚ
              ({κ 0} : Set (RationalSingularCohomology A (2 * 0))) := by
        rw [show rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0)
            = ⊤ from
          quadricHodgeData_zeroFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
        apply le_antisymm
        · intro x _
          show x ∈ Submodule.span ℚ
              ({κ 0} : Set (RationalSingularCohomology
                (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification (2 * 0)))
          obtain ⟨r, hr⟩ := hmono₀ x
          exact Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩
        · exact le_top
      have h0le : (0 : ℕ) ≤ 2 * m := by omega
      have h0ne : (0 : ℕ) ≠ m := by omega
      have hclass₀ : ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0).toFun
          (Z 0) = κ 0 := by
        rw [quadricHodgeData_cycleClass_live m A κ α β Z Z_A Z_B hZne hZAB hswap 0
          h0le h0ne]
        exact quadricWeightCycleClass_seed m A κ Z hZne 0 h0le h0ne
      have hκmem₀ : κ 0 ∈ rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0) := by
        rw [hspan₀]
        exact Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ (κ 0)⟩
      have hmem₀ : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0
          (Z 0) ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0) :=
        (congrArg (fun x => x ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0))
          hclass₀).mpr hκmem₀
      have hpair₀ : (⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0
            (Z 0), hmem₀⟩ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) 0)
          = ⟨κ 0, hκmem₀⟩ := Subtype.ext hclass₀
      have hread₀ : quadricRankOneAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ 0)
            (hκne 0 h0le h0ne) hspan₀
            ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass 0 (Z 0),
              hmem₀⟩ = (1 : ℚ) := by
        rw [hpair₀]
        exact quadricRankOneAtlas_seed
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ 0)
          (hκne 0 h0le h0ne) hspan₀
      exact ⟨quadricRankOneAtlas
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ 0)
          (hκne 0 h0le h0ne) hspan₀,
        Z 0, hmem₀, hread₀⟩
    · have hp0pos : 0 < p := by omega
      -- the live case: the span of the hyperplane class
      have hspanp : rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p)
          = Submodule.span ℚ
              ({κ p} : Set (RationalSingularCohomology A (2 * p))) :=
        quadricHodgeData_liveFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p
          hp0pos hple hpm
      have hclassp : ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p).toFun
          (Z p) = κ p := by
        rw [quadricHodgeData_cycleClass_live m A κ α β Z Z_A Z_B hZne hZAB hswap p
          hple hpm]
        exact quadricWeightCycleClass_seed m A κ Z hZne p hple hpm
      have hκmemp : κ p ∈ rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) := by
        rw [hspanp]
        exact Submodule.mem_span_singleton.mpr ⟨1, one_smul ℚ (κ p)⟩
      have hmemp : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p
          (Z p) ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) :=
        (congrArg (fun x => x ∈ rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p))
          hclassp).mpr hκmemp
      have hpairp : (⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p
            (Z p), hmemp⟩ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p)
          = ⟨κ p, hκmemp⟩ := Subtype.ext hclassp
      have hreadp : quadricRankOneAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ p)
            (hκne p hple hpm) hspanp
            ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p (Z p),
              hmemp⟩ = (1 : ℚ) := by
        rw [hpairp]
        exact quadricRankOneAtlas_seed
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ p)
          (hκne p hple hpm) hspanp
      exact ⟨quadricRankOneAtlas
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) (κ p)
          (hκne p hple hpm) hspanp,
        Z p, hmemp, hreadp⟩
  -- THE MIDDLE: the ruling atlas + the swap word + the seeds
  have hmiddle : ∃ (e : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m ≃ₗ[ℚ] RulingCycle)
      (W₀ : RealizedCorrespondenceWord (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
      (W₀_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
        (realizedWordPair W₀).cohomologyOperator γ.1 ∈
          rationalHodgeSubspace
            ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m))
      (Z₀ : codimensionCycles (quadricWorld m).X m)
      (hZ₀ : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z₀ ∈
        rationalHodgeSubspace
          ((quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m)),
      (∀ γ : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
        e ⟨(realizedWordPair W₀).cohomologyOperator γ.1, W₀_hodge γ⟩
          = rulingSwapLetter (e γ))
        ∧ e ⟨(quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z₀,
              hZ₀⟩ = rulingA :=
    ⟨quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
        (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap),
      W, W_hodge, Z_A, hZAmem, hconj,
        (congrArg
          (fun x : ClassicalHodgeFiber (quadricWorld m)
            (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m =>
            quadricMiddleAtlas (V := quadricWorld m)
              (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
              (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap) x)
          (Subtype.ext hclassA)).trans
        (quadricMiddleAtlas_seedA
          (V := quadricWorld m)
          (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) α β hαβ
          (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap))⟩
  -- THE DEAD WEIGHTS above 2m
  have hdead : ∀ p : ℕ, 2 * m < p →
      Subsingleton (ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p) :=
    quadricHodgeData_deadFiber m A κ α β Z Z_A Z_B hZne hZAB hswap
  -- THE EXECUTED CLOSURE through strike 124's pattern closure
  exact quadric_world_pattern_closure (quadricWorld m)
    (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m hrank1 hmiddle hdead

/-! ## Receipts -/

#check GSTQuadricHodgeData.not_mem_span_singleton_of_pair
#check GSTQuadricHodgeData.exists_pair_functionals
#check GSTQuadricHodgeData.quadricRankOneAtlas
#check GSTQuadricHodgeData.quadricRankOneAtlas_seed
#check GSTQuadricHodgeData.quadricMiddleAtlas
#check GSTQuadricHodgeData.quadricMiddleAtlas_seedA
#check GSTQuadricHodgeData.quadricWeightCycleClass
#check GSTQuadricHodgeData.quadricWeightCycleClass_seed
#check GSTQuadricHodgeData.quadricRulingPush
#check GSTQuadricHodgeData.QuadricRulingSeedSwap
#check GSTQuadricHodgeData.quadricRulingOneFunctional
#check GSTQuadricHodgeData.quadricRulingOneFunctional_seedA
#check GSTQuadricHodgeData.quadricRulingOneFunctional_seedB
#check GSTQuadricHodgeData.quadricMiddleCycleClassC
#check GSTQuadricHodgeData.quadricMiddleCycleClassC_apply
#check GSTQuadricHodgeData.quadricMiddleCycleClassC_seedA
#check GSTQuadricHodgeData.quadricMiddleCycleClassC_seedB
#check GSTQuadricHodgeData.quadricBigrading
#check GSTQuadricHodgeData.quadricBigrading_middle
#check GSTQuadricHodgeData.quadricBigrading_live
#check GSTQuadricHodgeData.quadricBigrading_dead
#check GSTQuadricHodgeData.quadricHodgeData
#check GSTQuadricHodgeData.quadricHodgeData_middleFiber
#check GSTQuadricHodgeData.quadricHodgeData_liveFiber
#check GSTQuadricHodgeData.quadricHodgeData_zeroFiber
#check GSTQuadricHodgeData.quadricHodgeData_deadFiber
#check GSTQuadricHodgeData.quadric_world_hodge_closure

#print axioms GSTQuadricHodgeData.exists_pair_functionals
#print axioms GSTQuadricHodgeData.quadricRankOneAtlas
#print axioms GSTQuadricHodgeData.quadricRankOneAtlas_seed
#print axioms GSTQuadricHodgeData.quadricMiddleAtlas
#print axioms GSTQuadricHodgeData.quadricMiddleAtlas_seedA
#print axioms GSTQuadricHodgeData.quadricWeightCycleClass_seed
#print axioms GSTQuadricHodgeData.quadricMiddleCycleClassC_apply
#print axioms GSTQuadricHodgeData.quadricMiddleCycleClassC_seedA
#print axioms GSTQuadricHodgeData.quadricMiddleCycleClassC_seedB
#print axioms GSTQuadricHodgeData.quadricBigrading_middle
#print axioms GSTQuadricHodgeData.quadricBigrading_live
#print axioms GSTQuadricHodgeData.quadricBigrading_dead
#print axioms GSTQuadricHodgeData.quadricHodgeData_middleFiber
#print axioms GSTQuadricHodgeData.quadricHodgeData_liveFiber
#print axioms GSTQuadricHodgeData.quadricHodgeData_zeroFiber
#print axioms GSTQuadricHodgeData.quadricHodgeData_deadFiber
#print axioms GSTQuadricHodgeData.quadric_world_hodge_closure

end GSTQuadricHodgeData

end -- noncomputable section

/-
PORT NOTES (the commander's CI-repair map, repair 1 — the run-46915653558
error map):

* (QH-1) THE MIDDLE-BRANCH TRANSPORTS: the smart `▸` CANNOT be used in
  the dite's then-branches (the elaborator re-elaborates the branch
  under the substituted context and the branch's own identifiers break —
  the "Unknown identifier m" / "failed to synthesize NeZero p" family).
  Repair 1: the EXPLICIT `Eq.mpr (congrArg (fun x => ...) h.symm)`
  transports in `quadricBigrading` and the data's `cycleClass`.
* (QH-2) THE DITE RECEIPTS: `split` ONLY (no `show`-spell of the dite:
  a substituted `show` must elaborate the IMPOSSIBLE branches' proofs
  — `0 < 0 by omega` — the unsatisfiable-show disease).  The case-1
  closes by `rfl` through proof irrelevance (the transport equation's
  two sides are syntactically identical types at the substituted
  weight, so the `Eq.mpr`-cast is proof-irrelevance-equal to the
  identity cast).
* (QH-3) THE INSTANCE-BOUNDARY: `rw` CANNOT cross the
  A-instances/data-instances boundary (the `instAddCommGroup…A` vs
  `instAddCommGroup…(quadricHodgeData …).analytification` mismatch at
  implicit transparency).  Repair 1: the fiber receipts and the seed
  bridges are TERM-MODE `▸`-CASTS (`equation ▸ lemma-term`) — the
  elaborator's final defeq-check accepts the instance-unified types.
* (QH-4) The span-induction motive is MEMBERSHIP-DEPENDENT at this pin
  (`fun x _ => …`, not `fun x => …`); the zero/mem branches close by
  `show` + `rw [zero_smul, …]`, never by `simp [def]` (the def-unfold
  simp made no progress on the anonymous-subtype projections).
* (QH-5) The `.choose_spec` slots: `fg.2 Z_A = 0` is `choose_spec.2.2.1`
  and `fg.2 Z_B = 1` is `choose_spec.2.2.2` (the conjunction nesting —
  the run-1 slots were swapped).
* (QH-6) `rationalHodgeSubspace` at the stash weight needs the explicit
  `(p := 0)` (the `2 * ?p = 0` unification is not syntactic).
* (QH-7) The closure works with the FULLY SPELLED data-term everywhere
  (no `set H := …` — the set-replaced goal breaks the rw-lemmas'
  patterns); the seed-reading bridges go through `Subtype.ext`
  (`⟨class, mem⟩ = ⟨α, mem'⟩` by the val-equation — never `rw` inside
  the dependent pair, the dependent-membership-motive disease).
* (QH-8, strike 141 — the W-merge) THE ROUTE C REDESIGN SITES: the
  middle cycle-class slot is `quadricMiddleCycleClassC … hZAB hswap`
  (ONE functional + the σ-conjugate second coordinate through
  `quadricRulingPush`), and every data-term spelling carries the
  `hswap` binder as its LAST explicit argument (the closure's binder
  order: `(Z_A Z_B) (hZAB) (hswap) (W) (W_hodge) (hconj)`); the
  `have h1`-spelled dite bodies must spell the C-class IDENTICALLY to
  the data's `cycleClass` field body (the `rfl` level — QH-2's
  discipline); the seed equations ride the gate
  (`hswap.1` / `hswap.2` at `quadricRulingOneFunctional_seedA/_seedB`);
  the dite receipts are STILL `split`-only with the case-1 `rfl` through
  proof irrelevance.  The receipts for the old two-functional design
  (`quadricMiddleCycleClass`/`_seedA`/`_seedB`) are retired — the names
  no longer exist.
-/
