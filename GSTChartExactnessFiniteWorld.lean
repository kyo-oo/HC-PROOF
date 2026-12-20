/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTFinitePointCapacityAssembly
import GSTRecycledCycleBirth
import GSTIntegralChargeRecycling

/-!
# X-5 — CONSTRUCT CHART EXACTNESS AT THE FINITE-POINT WORLD (MAJOR-1 repair)

## The gap being repaired

The X-9 audit found that every producer module of the campaign consumes the
mod-`ell` source-existence statement as a HYPOTHESIS:

    hexact : ∀ b, delta b = 0 → ∃ a, red a = b

(`GSTRecycledCycleBirth.recycled_cycle_birth`, the integral-lifting layer:
every uncharged read class is the read of an actual cycle).  This module
CONSTRUCTS that statement at a genuine world — the finite-point world
`finitePointWorld (M+1)` of `GSTFinitePointWorldCarrier`, at weight `0` —
and fires the producer there with the exactness proved, not assumed.

## Why the construction lives on the INTEGRAL lattice (SHARED-BRIEF §2)

The corpus's native cycle group `codimensionCycles X p` is a `Submodule ℚ`
(`GSTGeometricRealizationStage2D.lean:42`) — a rational vector space, hence a
DIVISIBLE additive group.  Every additive read from a divisible group into an
`ell`-torsion group vanishes identically (`rational_source_read_vanishes`
below: `Z = ell • (Z/ell)`, so `red Z = ell • red (Z/ell) = 0`).  Consequently
no mod-`ell` read `red : codimensionCycles V.X p →+ B` with `B` genuine
`ell`-torsion (`ell ≠ 0`) can be exact onto a nonzero kernel, at ANY world
(`rational_cycle_group_exactness_forces_trivial_modulus`: exactness at the
finite world would force `ell = 1`).  This is DEFECT 1 (rationalizing the
space that carries the obstruction) appearing on the SOURCE side.

The integral source lattice of the finite world is therefore the free abelian
group on its `M+1` points,

    finitePointIntegralCycles M := Fin (M+1) → ℤ,

an `AddCommGroup` with no scalar ring, realized into the native rational cycle
group by integer combinations of the genuine point cycles
(`realizeIntegralCycle`).  On THIS lattice the mod-`ell` coordinate read is
defined (the multiplicity vector is integral), additive, and surjective:
every `b : Fin (M+1) → ZMod ell` is the reduction of the actual integral
zero-cycle `a i := ZMod.cast (b i)` — the exactness, constructed
(`finite_world_hexact`).

## The finite-coefficient datum constructed here

* read space `B := finitePointReadSpace M ell = Fin (M+1) → ZMod ell`,
  `ell`-torsion (`finitePointReadSpace_torsion`), never a `ℚ`-module;
* source lattice `Λ := finitePointIntegralCycles M` (`AddCommGroup` only);
* read `red := finitePointRead M ell : Λ →+ B`, the coordinatewise reduction
  of the multiplicity vector (`finitePointRead`);
* Bockstein `delta := finiteWorldBockstein M ell = 0`: a zero-dimensional
  world carries no `H¹` torsion, so the weight-`0` Bockstein charge of every
  read vanishes (`finite_world_hzero`);
* exactness `hexact` — `finite_world_hexact`, a theorem;
* the class weld: the rational class of the realized cycle under the corpus's
  genuine degree map `zeroCycleClass (M+1)` is the rationalization of the
  lifted multiplicity vector (`realizeIntegralCycle_class`);
* the producer: `finite_world_cycle_birth` — the end-to-end recycled-cycle
  birth at the finite world, at any genuine datum (`hA`, `hgenuine`), with
  the exactness CONSTRUCTED; the canonical-family row
  `canonical_finiteWorld_cycle_birth`; the honest-datum row.  The producer's
class-weld conjunct carries the datum's class through `classAlong` — the
  corpus's cases-defined identification transport (the `zeroCycleClassAlong`
  discipline, applied to class values) — because the honest `H⁰` iso
  `finitePointCohomologyIso (M+1)` reads classes of
  `finitePointAnalytification (M+1)` while the datum's class lives in the
  cohomology of the datum's own analytification.

## Honesty ledger (residuals)

* Chart exactness at POSITIVE-dimensional worlds — where the Bockstein is
  genuinely nontrivial and the integral lattice is the codimension-`p` cycle
  group with integer coefficients — remains the named input of the producer
  modules.  What this module proves is that the input is TRUE at the
  finite-point world (weight `0`), and that it CANNOT be stated over the
  rational cycle group at any world.
* The producer's weld maps `cbar : C →+ B` / `ι : Λ →+ C` have no nontrivial
  instantiation with `C` the rational cycle group (same divisibility
  obstruction).  The honest instantiation is `C :=` the integral lattice,
  `cbar := finitePointRead`, with `ι` the integer-to-rational realization
  `realizeIntegralCycle` landing in the native class lattice — exactly the
  shape of `finite_world_cycle_birth`.

Every theorem is proved from the hypotheses stated; there are no placeholders,
no new axioms, and no kernel-bridging tactics.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTFinitePointWorldCarrier GSTFinitePointAnalytification GSTFinitePointCohomology
open GSTFinitePointHodgeData GSTFinitePointCapacityAssembly
open GSTGeometricRealizationStage2D GSTNativeCodimensionCyclePresentation
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G GSTCanonicalGenuineFamily

namespace GSTChartExactnessFiniteWorld

/-! ## §1 The finite-coefficient read space (`ell`-torsion, never rational) -/

/-- The mod-`ell` read space at the `(M+1)`-point world: coefficient vectors
over `ZMod ell`, indexed by the points.  A `ZMod ell`-module by the Pi
instance; never a `ℚ`-module. -/
abbrev finitePointReadSpace (M ell : ℕ) :=
  Fin (M+1) → ZMod ell

/-- The read space is annihilated by `ell` (SHARED-BRIEF §2, layer 2):
coordinatewise, `(ell : ℤ) • x = ((ell : ℤ) : ZMod ell) * x = 0 * x = 0`,
the cast of `ell` being zero in `ZMod ell` because `ell ∣ ell`. -/
theorem finitePointReadSpace_torsion (M ell : ℕ) (b : finitePointReadSpace M ell) :
    (ell : ℤ) • b = 0 := by
  funext i
  rw [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul]
  have h0 : ((ell : ℤ) : ZMod ell) = 0 := by
    -- CI receipt (f10a30f, error at :117): the iff-rewrite closes the goal by
    -- its own trailing `rfl` (the divisibility side is reflexively closed at
    -- the elaborator's reducible transparency); the former `exact dvd_refl`
    -- line ran on an empty goal and died as "No goals to be solved".
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [h0, zero_mul]

/-! ## §2 The integral zero-cycle lattice and the coordinate read -/

/-- The integral source lattice of the finite world (SHARED-BRIEF §2, layer 1):
the free abelian group on the `M+1` points, as the additive group of integer
multiplicity vectors.  No scalar ring is placed on it. -/
abbrev finitePointIntegralCycles (M : ℕ) :=
  Fin (M+1) → ℤ

/-- The coordinate read: the mod-`ell` reduction of the multiplicity vector
of an integral zero-cycle.  Additive by `Int.cast_add`. -/
noncomputable def finitePointRead (M ell : ℕ) :
    finitePointIntegralCycles M →+ finitePointReadSpace M ell where
  toFun a i := (a i : ZMod ell)
  map_zero' := by
    funext i
    simp only [Pi.zero_apply, Int.cast_zero]
  map_add' := by
    intro a b
    funext i
    simp only [Pi.add_apply, Int.cast_add]

@[simp]
theorem finitePointRead_apply (M ell : ℕ) (a : finitePointIntegralCycles M)
    (i : Fin (M+1)) :
    finitePointRead M ell a i = (a i : ZMod ell) :=
  rfl

/-! ## §3 The weight-zero Bockstein charge vanishes on a zero-dimensional world -/

/-- The torsion Bockstein at weight `0` of the finite world: the zero charge
map.  A finite set of points has no `H¹`, hence no integral torsion for a
Bockstein to land in; every read is uncharged. -/
noncomputable def finiteWorldBockstein (M ell : ℕ) :
    finitePointReadSpace M ell →+ finitePointReadSpace M ell :=
  0

/-- Every read of an actual integral cycle carries zero Bockstein charge
(the producer's `hzero`). -/
theorem finite_world_hzero (M ell : ℕ) (a : finitePointIntegralCycles M) :
    finiteWorldBockstein M ell (finitePointRead M ell a) = 0 :=
  rfl

/-- Every direction is charge-free at the finite world: the weight-`0`
Bockstein is zero on the whole read space, so the producer's charge-freeness
hypothesis on a direction `s x` is automatic. -/
theorem finite_world_charge_free (M ell : ℕ) (b : finitePointReadSpace M ell) :
    finiteWorldBockstein M ell b = 0 :=
  rfl

/-! ## §4 THE EXACTNESS — constructed -/

/-- **FINITE-WORLD CHART EXACTNESS (CONSTRUCTED).**  Every mod-`ell` read
vector on the `(M+1)`-point world is the reduction of an actual integral
zero-cycle: lift each coordinate `b i : ZMod ell` to the integer
`ZMod.cast (b i) : ℤ` and take the integral cycle with that multiplicity
vector.  Its read is coordinatewise `((ZMod.cast (b i) : ℤ) : ZMod ell) = b i`
(`ZMod.intCast_zmod_cast`).  This is the mod-`ell` source-existence statement
at a nontrivial world, as a theorem. -/
theorem finite_world_hexact (M ell : ℕ) (b : finitePointReadSpace M ell) :
    ∃ a : finitePointIntegralCycles M, finitePointRead M ell a = b := by
  refine ⟨fun i => (ZMod.cast (b i) : ℤ), ?_⟩
  funext i
  simp only [finitePointRead_apply]
  exact ZMod.intCast_zmod_cast (b i)

/-- The exactness in the producer's shape: every uncharged read class is the
read of an actual integral cycle.  The charge hypothesis is vacuous here
(`finite_world_charge_free`), which is exactly the zero-dimensional
phenomenon; the content is the surjectivity constructed above. -/
theorem finite_world_hexact_uncharged (M ell : ℕ) :
    ∀ b : finitePointReadSpace M ell,
      finiteWorldBockstein M ell b = 0 →
        ∃ a : finitePointIntegralCycles M, finitePointRead M ell a = b :=
  fun b _hb => finite_world_hexact M ell b

/-- Coefficient exactness in the integral layer (`GSTIntegralChargeRecycling.
ker_delta_eq_range_red`): the kernel of the weight-`0` Bockstein — the whole
read space — is the range of the coordinate read. -/
theorem finite_world_ker_delta_eq_range (M ell : ℕ) :
    (finiteWorldBockstein M ell).ker = AddMonoidHom.range (finitePointRead M ell) :=
  GSTIntegralChargeRecycling.ker_delta_eq_range_red
    (finitePointRead M ell) (finiteWorldBockstein M ell)
    (finite_world_hzero M ell) (finite_world_hexact_uncharged M ell)

/-! ## §5 Realization into the native rational cycle group, and the class weld -/

/-- Realization of an integral zero-cycle as a native rational algebraic
cycle of the finite world: the integer combination of the genuine point
cycles `codimensionPointCycle (finitePointWorld (M+1)).X 0 (finitePointPt (M+1) i)`
inside the corpus's codimension-`0` cycle group.  Additive by
`Int.cast_add` and `Finset.sum_add_distrib`. -/
noncomputable def realizeIntegralCycle (M : ℕ) :
    finitePointIntegralCycles M →+ codimensionCycles (finitePointWorld (M+1)).X 0 where
  toFun a := ∑ i : Fin (M+1), ((a i : ℤ) : ℚ) •
    codimensionPointCycle (finitePointWorld (M+1)).X 0 (finitePointPt (M+1) i)
  map_zero' := by
    simp only [Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero]
  map_add' := by
    intro a b
    simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, add_smul]

@[simp]
theorem realizeIntegralCycle_apply (M : ℕ) (a : finitePointIntegralCycles M) :
    realizeIntegralCycle M a =
      ∑ i : Fin (M+1), ((a i : ℤ) : ℚ) •
        codimensionPointCycle (finitePointWorld (M+1)).X 0 (finitePointPt (M+1) i) :=
  rfl

/-- The public definitional copy of the fat-core datum of
`GSTFinitePointCapacityAssembly` (`coreDatum`): the constructed analytification
with a supplied bigrading field and a supplied class-map field. -/
abbrev finiteWorldDatum (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) :
    HodgeBigradedBettiData (finitePointWorld (M+1)) :=
  ⟨finitePointAnalytification (M+1), hbig, hcl⟩

/-- **THE CLASS WELD.**  Under the corpus's genuine degree map
`zeroCycleClass (M+1)` and the honest `H⁰` isomorphism
`finitePointCohomologyIso (M+1)`, the class of the realized integral cycle
is the rationalization of its integer multiplicity vector: the point-class
equation (`zeroCycleClass_point`) and the indicator decomposition.  The
computation is the corpus's (`GSTFinitePointCapacityAssembly.coreChartHodge`). -/
theorem realizeIntegralCycle_class (M : ℕ) (a : finitePointIntegralCycles M) :
    (finitePointCohomologyIso (M+1))
        (zeroCycleClass (M+1) (realizeIntegralCycle M a)) =
      (fun i => ((a i : ℤ) : ℚ)) := by
  have hpt : ∀ i : Fin (M+1),
      zeroCycleClass (M+1)
        (codimensionPointCycle (finitePointWorld (M+1)).X 0 (finitePointPt (M+1) i)) =
      (finitePointCohomologyIso (M+1)).symm (Pi.single i (1 : ℚ)) := by
    intro i
    rw [← zeroCycleClass_point (M+1) i, (finitePointCohomologyIso (M+1)).symm_apply_apply]
  have hfin : ∑ i : Fin (M+1), ((a i : ℤ) : ℚ) • Pi.single i (1 : ℚ) =
      (fun i => ((a i : ℤ) : ℚ)) := by
    funext k
    -- CI receipt (f10a30f, linter warning at :259:25): `Finset.sum_ite_eq'`
    -- was an unused simp argument (never fired); omitted per the linter's
    -- own hint, so the simp result is unchanged.
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
      Finset.sum_ite_eq]
  -- the corpus's two-step `map_sum` discipline (`coreChartHodge`): the first
  -- rewrite distributes the degree map (a `LinearMap`) over the point sum,
  -- the second distributes the honest `H⁰` iso (a `LinearEquiv`).
  rw [realizeIntegralCycle_apply, map_sum, map_sum]
  calc ∑ i : Fin (M+1), (finitePointCohomologyIso (M+1))
        (zeroCycleClass (M+1) (((a i : ℤ) : ℚ) •
          codimensionPointCycle (finitePointWorld (M+1)).X 0 (finitePointPt (M+1) i))) =
      ∑ i : Fin (M+1), ((a i : ℤ) : ℚ) • (finitePointCohomologyIso (M+1))
        (zeroCycleClass (M+1)
          (codimensionPointCycle (finitePointWorld (M+1)).X 0 (finitePointPt (M+1) i))) :=
        Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
    _ = ∑ i : Fin (M+1), ((a i : ℤ) : ℚ) • Pi.single i (1 : ℚ) :=
        Finset.sum_congr rfl fun i _ => by rw [hpt i, LinearEquiv.apply_symm_apply]
    _ = (fun i => ((a i : ℤ) : ℚ)) := hfin

/-- The class weld in the cohort's cohomological form: the class of the
realized cycle IS the `H⁰` vector obtained by rationalizing the lifted
multiplicity vector. -/
theorem realizeIntegralCycle_class' (M : ℕ) (a : finitePointIntegralCycles M) :
    zeroCycleClass (M+1) (realizeIntegralCycle M a) =
      (finitePointCohomologyIso (M+1)).symm (fun i => ((a i : ℤ) : ℚ)) := by
  -- CI receipt (f10a30f, whnf timeout at :282): `exact (iso).symm_apply_apply _`
  -- unified `iso.symm (iso ?x) = ?x` against the goal, a wrong-direction defeq
  -- that whnf's `finitePointCohomologyIso`/`zeroCycleClass` until the heartbeat
  -- wall.  Repair: the explicit `Eq.trans` chain with EVERY argument literal —
  -- the deterministic twin of `GSTFinitePointCohomology.finitePointCohomology_
  -- subsingleton` (:620-621), `(e.symm_apply_apply a).symm.trans
  -- (congrArg e.symm key)` — zero metavariables, zero nontrivial defeq.
  have key : (finitePointCohomologyIso (M+1))
      (zeroCycleClass (M+1) (realizeIntegralCycle M a)) =
      (fun i => ((a i : ℤ) : ℚ)) :=
    realizeIntegralCycle_class M a
  exact ((finitePointCohomologyIso (M+1)).symm_apply_apply
      (zeroCycleClass (M+1) (realizeIntegralCycle M a))).symm.trans
    (congrArg (finitePointCohomologyIso (M+1)).symm key)

/-- Every realized integral cycle has a weight-`0` class at any datum of the
finite world whose class map is the genuine degree map: the weight-`0` Hodge
fiber is the whole of `H⁰` (`rationalHodgeSubspace_eq_top_of_degree_zero`). -/
theorem realizeIntegralCycle_hodge (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (a : finitePointIntegralCycles M) :
    hcl 0 (realizeIntegralCycle M a) ∈
      rationalHodgeSubspace ((finiteWorldDatum M hbig hcl).hodgeBigrading 0) := by
  rw [rationalHodgeSubspace_eq_top_of_degree_zero (finiteWorldDatum M hbig hcl)]
  exact Submodule.mem_top

/-! ## §6 The obstruction: reads from a RATIONAL source vanish identically -/

/-- **THE DIVISIBILITY OBSTRUCTION (DEFECT 1 on the source side).**  Every
additive read from a `ℚ`-vector space — in particular from the corpus's native
rational cycle group `codimensionCycles V.X p` — into an `ell`-torsion group
vanishes identically when `ell ≠ 0`.  Proof: `Z = (ell : ℚ) • ((ell : ℚ)⁻¹ • Z)`
by divisibility; the `ℚ`-scalar `ell` acts as the integer `ell`
(`Int.cast_smul_eq_zsmul`); the read commutes with the integer scalar
(`map_zsmul`); and the target is annihilated by `ell`.  Hence the mod-`ell`
source lattice must be INTEGRAL — the rational cycle group cannot carry the
read at any world. -/
theorem rational_source_read_vanishes {Lam B : Type*}
    [AddCommGroup Lam] [Module ℚ Lam] [AddCommGroup B]
    {ell : ℕ} (hell : ell ≠ 0) (hB : ∀ b : B, (ell : ℤ) • b = 0)
    (red : Lam →+ B) (Z : Lam) : red Z = 0 := by
  have hellq : (ell : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hell
  have hcast : (ell : ℚ) = ((ell : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
  have hZ : Z = (ell : ℚ) • ((ell : ℚ)⁻¹ • Z) := by
    rw [← mul_smul, mul_inv_cancel₀ hellq, one_smul]
  have hbridge : (ell : ℚ) • ((ell : ℚ)⁻¹ • Z) = (ell : ℤ) • ((ell : ℚ)⁻¹ • Z) := by
    rw [hcast]
    exact Int.cast_smul_eq_zsmul ..
  -- CI receipt (f10a30f, type mismatch at :321:34): the former tail
  -- `hB ((ell : ℚ)⁻¹ • Z)` fed the read-space annihilation hypothesis a
  -- SOURCE-cycle, but after `map_zsmul` the goal's annihilated point is the
  -- READ `red ((ell : ℚ)⁻¹ • Z)`.  Repair: the corpus twin's implicit form
  -- `rw [map_zsmul, hB]` (`GSTIntegralCycleBirth.naive_separation_forces_
  -- read_zero`, :59-60) — `rw` instantiates `hB`'s binder at the read.
  rw [hZ, hbridge, map_zsmul, hB]

/-- **EXACTNESS OVER THE RATIONAL CYCLE GROUP FORCES THE TRIVIAL MODULUS.**
At the finite world, if a read from the native rational cycle group
`codimensionCycles (finitePointWorld (M+1)).X 0` into the mod-`ell` read space
is surjective — which the producer's `hexact` demands whenever the Bockstein
kernel is nonzero — then `ell = 1`: the read space is trivial and the
finite-coefficient layer is void.  This is the precise reason the producer's
integral-lifting lattice must be re-pointed to the integral lattice. -/
theorem rational_cycle_group_exactness_forces_trivial_modulus (M ell : ℕ)
    (hell : ell ≠ 0)
    (red : codimensionCycles (finitePointWorld (M+1)).X 0 →+ finitePointReadSpace M ell)
    (hsurj : ∀ b : finitePointReadSpace M ell, ∃ a, red a = b) : ell = 1 := by
  obtain ⟨a, ha⟩ := hsurj 1
  have h1 : (1 : finitePointReadSpace M ell) = 0 :=
    calc (1 : finitePointReadSpace M ell) = red a := ha.symm
      _ = 0 := rational_source_read_vanishes hell (finitePointReadSpace_torsion M ell) red a
  have hi : (1 : ZMod ell) = 0 := by
    have h := congrFun h1 (⟨0, Nat.succ_pos M⟩ : Fin (M+1))
    simpa using h
  exact ZMod.one_eq_zero_iff.mp hi

/-- The vanishing at the finite world, stated directly: every read from the
native rational zero-cycle group of the `(M+1)`-point world into the
mod-`ell` read space is zero (for `ell ≠ 0`). -/
theorem rational_zero_cycle_reads_vanish (M ell : ℕ) (hell : ell ≠ 0)
    (red : codimensionCycles (finitePointWorld (M+1)).X 0 →+ finitePointReadSpace M ell)
    (Z : codimensionCycles (finitePointWorld (M+1)).X 0) : red Z = 0 :=
  rational_source_read_vanishes hell (finitePointReadSpace_torsion M ell) red Z

/-! ## §7 The producer fired at the finite world (exactness constructed) -/

/-- Transport of a weight-`0` class along an analytification identification —
the corpus's cases-defined cast discipline (`zeroCycleClassAlong`,
`GSTFinitePointCapacityAssembly.lean:125-131`; `ambientCycleClassZeroAlong`,
`GSTAmbientWeightZeroAugmentation.lean:384-390`), applied to the CLASS VALUE
instead of the class map: at a reflexive identification (`subst hA`,
`hA := rfl`) it iota-melts to the class itself at default transparency (delta
on this def + iota on the literal `rfl`), with no dependence on the
elaborator's `▸`-residue (the round-1 CI receipt, run 48623841321 — the
`Eq.symm`-major of a `▸`-transport stays opaque after the `subst`).  This is
the type-correct carrier of the producer's class-weld conjunct: the honest
`H⁰` iso `finitePointCohomologyIso (M+1)` reads classes of the constructed
analytification `finitePointAnalytification (M+1)`, while the datum's class
lives in the cohomology of the datum's OWN analytification `A`, so the class
is carried along the supplied identification `hA` before the iso reads it.
If `cases hA` errors on the implicit `A`, make `A` explicit or use
`match hA with | rfl => c` (same elimination tree). -/
noncomputable def classAlong (M : ℕ)
    {A : AnalytificationData (finitePointWorld (M+1))}
    (hA : A = finitePointAnalytification (M+1))
    (c : RationalSingularCohomology A 0) :
    RationalSingularCohomology (finitePointAnalytification (M+1)) 0 := by
  cases hA
  exact c

/-- The destructured engine of the finite-world producer: the raw
variable-equation `subst` melts the cases-defined transport (`hA := rfl`),
after which the honest `H⁰` iso and the genuine degree map apply — the
wave-11 kernel-reducible cast discipline of
`GSTFinitePointCapacityAssembly.anyDatum_capacity_sources_engine`.  The
class-weld conjunct carries the datum's class through `classAlong` (the
`zeroCycleClassAlong` cases-cast for class values) because the honest iso
reads classes of `finitePointAnalytification (M+1)`. -/
theorem finite_world_cycle_birth_engine (M ell : ℕ)
    (A : AnalytificationData (finitePointWorld (M+1)))
    (hbig : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (hclF : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p))
    (hA : A = finitePointAnalytification (M+1))
    (hgenuine : hclF 0 = zeroCycleClassAlong M hA)
    {F : Type*} [AddCommGroup F]
    (r : finitePointReadSpace M ell →+ F) (s : F →+ finitePointReadSpace M ell)
    (hsection : ∀ y, r (s y) = y) (x : F) :
    ∃ (a : finitePointIntegralCycles M)
      (Z : codimensionCycles (finitePointWorld (M+1)).X 0),
      finitePointRead M ell a = s x ∧
      finiteWorldBockstein M ell (finitePointRead M ell a) = 0 ∧
      r (finitePointRead M ell a) = x ∧
      (ell : ℤ) • x = 0 ∧
      Z = realizeIntegralCycle M a ∧
      (finitePointCohomologyIso (M+1)) (classAlong M hA (hclF 0 Z)) =
        (fun i => ((a i : ℤ) : ℚ)) ∧
      hclF 0 Z ∈ rationalHodgeSubspace (hbig 0) := by
  subst hA
  have hcl0 : hclF 0 = zeroCycleClass (M+1) := hgenuine
  -- the integral lifting layer: exactness, constructed (not assumed)
  obtain ⟨a, ha⟩ := finite_world_hexact M ell (s x)
  refine ⟨a, realizeIntegralCycle M a, ha, finite_world_hzero M ell a, ?_,
    GSTRecycledCycleBirth.modular_read_is_torsion r s hsection ell
      (finitePointReadSpace_torsion M ell) x, rfl, ?_, ?_⟩
  · rw [ha, hsection]
  · rw [hcl0]
    exact realizeIntegralCycle_class M a
  · rw [hcl0]
    have htop : rationalHodgeSubspace (hbig 0) = ⊤ :=
      rationalHodgeSubspace_eq_top_of_degree_zero (finiteWorldDatum M hbig hclF)
    rw [htop]
    exact Submodule.mem_top

/-- **FINITE-WORLD RECYCLED CYCLE BIRTH.**  The producer chain of
`GSTRecycledCycleBirth.recycled_cycle_birth`, fired at the finite world with
the integral lattice as the source and the exactness CONSTRUCTED: for every
split modular read `(r, s)` and EVERY direction `x : F` (charge-freeness is
automatic on a zero-dimensional world), an actual integral zero-cycle `a` is
born with
* `red a = s x` — the integral lift (the constructed exactness);
* `delta (red a) = 0` — vanishing Bockstein charge;
* `r (red a) = x` — the modular read of the born cycle is the direction;
* `(ell : ℤ) • x = 0` — the modular layer is genuine `ell`-torsion;
* the born ACTUAL native cycle `Z = realizeIntegralCycle M a` of the
  codimension-`0` cycle group, whose class under ANY genuine datum of the
  finite world (`hA`, `hgenuine` — the corpus's two input-identification
  premises) is the rationalization of the lifted multiplicity vector — carried
  along the identification by `classAlong`, since the honest `H⁰` iso reads
  classes of `finitePointAnalytification (M+1)` — and lands in the weight-`0`
  rational Hodge subspace. -/
theorem finite_world_cycle_birth (M ell : ℕ)
    (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (hgenuine : D.cycleClass 0 = zeroCycleClassAlong M hA)
    {F : Type*} [AddCommGroup F]
    (r : finitePointReadSpace M ell →+ F) (s : F →+ finitePointReadSpace M ell)
    (hsection : ∀ y, r (s y) = y) (x : F) :
    ∃ (a : finitePointIntegralCycles M)
      (Z : codimensionCycles (finitePointWorld (M+1)).X 0),
      finitePointRead M ell a = s x ∧
      finiteWorldBockstein M ell (finitePointRead M ell a) = 0 ∧
      r (finitePointRead M ell a) = x ∧
      (ell : ℤ) • x = 0 ∧
      Z = realizeIntegralCycle M a ∧
      (finitePointCohomologyIso (M+1)) (classAlong M hA (D.cycleClass 0 Z)) =
        (fun i => ((a i : ℤ) : ℚ)) ∧
      D.cycleClass 0 Z ∈ rationalHodgeSubspace (D.hodgeBigrading 0) := by
  obtain ⟨A, hbig, hclF⟩ := D
  exact finite_world_cycle_birth_engine M ell A hbig hclF hA hgenuine r s hsection x

/-- **THE CANONICAL-FAMILY ROW.**  The producer fired at the canonical genuine
family `canonicalGenuineFamilyOf inp` at the finite world, under the corpus's
two input-identification premises (the wave-11 instantiation pattern of
`canonical_finitePoint_capacity_cyclic`): the born native cycle's class in
the canonical family is the rationalization of the lifted multiplicity
vector — carried along the identification by `classAlong` — and is Hodge. -/
theorem canonical_finiteWorld_cycle_birth (inp : ClassicalG0Inputs) (M ell : ℕ)
    (hA : inp.analytification (finitePointWorld (M+1))
        = finitePointAnalytification (M+1))
    (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
        = zeroCycleClassAlong M hA)
    {F : Type*} [AddCommGroup F]
    (r : finitePointReadSpace M ell →+ F) (s : F →+ finitePointReadSpace M ell)
    (hsection : ∀ y, r (s y) = y) (x : F) :
    ∃ (a : finitePointIntegralCycles M)
      (Z : codimensionCycles (finitePointWorld (M+1)).X 0),
      finitePointRead M ell a = s x ∧
      finiteWorldBockstein M ell (finitePointRead M ell a) = 0 ∧
      r (finitePointRead M ell a) = x ∧
      (ell : ℤ) • x = 0 ∧
      Z = realizeIntegralCycle M a ∧
      (finitePointCohomologyIso (M+1))
          (classAlong M hA
            ((canonicalGenuineFamilyOf inp (finitePointWorld (M+1))).cycleClass 0 Z)) =
        (fun i => ((a i : ℤ) : ℚ)) ∧
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))).cycleClass 0 Z ∈
        rationalHodgeSubspace
          ((canonicalGenuineFamilyOf inp (finitePointWorld (M+1))).hodgeBigrading 0) :=
  finite_world_cycle_birth M ell (canonicalGenuineFamilyOf inp (finitePointWorld (M+1)))
    hA hgenuine r s hsection x

/-- **THE HONEST-DATUM ROW.**  The producer fired at the corpus's honest
finite-point datum `finitePointHodgeData (M+1)` (constructed analytification,
genuine degree-map cycle class): no premise remains. -/
theorem finite_world_cycle_birth_honestDatum (M ell : ℕ)
    {F : Type*} [AddCommGroup F]
    (r : finitePointReadSpace M ell →+ F) (s : F →+ finitePointReadSpace M ell)
    (hsection : ∀ y, r (s y) = y) (x : F) :
    ∃ (a : finitePointIntegralCycles M)
      (Z : codimensionCycles (finitePointWorld (M+1)).X 0),
      finitePointRead M ell a = s x ∧
      r (finitePointRead M ell a) = x ∧
      Z = realizeIntegralCycle M a ∧
      zeroCycleClass (M+1) Z = (finitePointCohomologyIso (M+1)).symm (fun i => ((a i : ℤ) : ℚ)) ∧
      zeroCycleClass (M+1) Z ∈
        rationalHodgeSubspace ((finitePointHodgeData (M+1)).hodgeBigrading 0) := by
  obtain ⟨a, Z, h1, _, h3, _, hZ, _, h5⟩ :=
    finite_world_cycle_birth M ell (finitePointHodgeData (M+1)) rfl rfl r s hsection x
  have h5' : zeroCycleClass (M+1) Z ∈
      rationalHodgeSubspace ((finitePointHodgeData (M+1)).hodgeBigrading 0) := h5
  refine ⟨a, Z, h1, h3, hZ, ?_, h5'⟩
  -- the class weld: the generic row's iso-coordinate statement transported
  -- through `realizeIntegralCycle_class'` along `Z = realizeIntegralCycle M a`
  rw [← realizeIntegralCycle_class' M a, hZ]

/-! ## Receipts (no placeholder gap anywhere in this module) -/

#check @finitePointReadSpace_torsion
#check @finitePointRead
#check @finite_world_hzero
#check @finite_world_charge_free
#check @finite_world_hexact
#check @finite_world_hexact_uncharged
#check @finite_world_ker_delta_eq_range
#check @realizeIntegralCycle
#check @realizeIntegralCycle_class
#check @realizeIntegralCycle_class'
#check @realizeIntegralCycle_hodge
#check @rational_source_read_vanishes
#check @rational_cycle_group_exactness_forces_trivial_modulus
#check @rational_zero_cycle_reads_vanish
#check @classAlong
#check @finite_world_cycle_birth_engine
#check @finite_world_cycle_birth
#check @canonical_finiteWorld_cycle_birth
#check @finite_world_cycle_birth_honestDatum

#print axioms finitePointReadSpace_torsion
#print axioms finite_world_hzero
#print axioms finite_world_charge_free
#print axioms finite_world_hexact
#print axioms finite_world_hexact_uncharged
#print axioms finite_world_ker_delta_eq_range
#print axioms realizeIntegralCycle_class
#print axioms realizeIntegralCycle_class'
#print axioms realizeIntegralCycle_hodge
#print axioms rational_source_read_vanishes
#print axioms rational_cycle_group_exactness_forces_trivial_modulus
#print axioms rational_zero_cycle_reads_vanish
#print axioms classAlong
#print axioms finite_world_cycle_birth_engine
#print axioms finite_world_cycle_birth
#print axioms canonical_finiteWorld_cycle_birth
#print axioms finite_world_cycle_birth_honestDatum

end GSTChartExactnessFiniteWorld

end -- noncomputable section

/-!
MODULE STATUS (Round 2, task 4-f / X-5 — chart exactness constructed at the
finite-point world, MAJOR-1 repair).

What was PROVED (every step a theorem):

1. `finitePointReadSpace_torsion`: the mod-`ell` read space
   `Fin (M+1) → ZMod ell` is `ell`-torsion (coefficient-layer doctrine §2).
2. `finite_world_hexact`: EVERY mod-`ell` read vector is the reduction of an
   actual integral zero-cycle of the `(M+1)`-point world — the lift
   `a i := ZMod.cast (b i)` and `ZMod.intCast_zmod_cast`.  In the producer's
   shape: `finite_world_hexact_uncharged`; as coefficient exactness:
   `finite_world_ker_delta_eq_range` (through the corpus's integral-layer
   `ker_delta_eq_range_red`).
3. `finite_world_hzero` / `finite_world_charge_free`: the weight-`0` Bockstein
   of a zero-dimensional world is zero, so every read is uncharged.
4. `realizeIntegralCycle_class` / `_class'`: the realized cycle's class under
   the genuine degree map is the rationalization of the lifted multiplicity
   vector (the corpus's point-class equation + indicator decomposition).
5. `finite_world_cycle_birth`: the producer chain fired at the finite world
   with the exactness constructed; canonical-family and honest-datum rows.
   The class-weld conjunct of the producer rows rides `classAlong` — the
   corpus's cases-defined identification transport (the `zeroCycleClassAlong`
   discipline for class values), iota-melted after `subst hA` — the kernel's
   f10a30f verdict proved the bare `iso (hclF 0 Z)` conjunct ill-typed (the iso
   reads classes of the constructed analytification, the datum's class lives in
   the datum's own), and the transport is the content-preserving repair.
6. `rational_source_read_vanishes` +
   `rational_cycle_group_exactness_forces_trivial_modulus`: the structural
   finding — the native RATIONAL cycle group carries only the zero mod-`ell`
   read, so the producer's integral-lifting lattice must be integral.

HONEST RESIDUAL: chart exactness at positive-dimensional worlds (nontrivial
Bockstein, integral codimension-`p` cycle lattice) remains the named input of
the producer modules; this module proves the input at the finite world and
proves it cannot be stated over the rational cycle group anywhere.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms;
expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.  REGISTRATION NOTE: a NEW ROOT of
`GSTHodgeProofSpineLib` (commander-level); the import cone is
`GSTFinitePointCapacityAssembly` + `GSTRecycledCycleBirth` (both already
registered roots).
-/
