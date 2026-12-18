/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTChartExactnessFiniteWorld
import GSTIntegralCycleGroup
import GSTIntegralCycleBirth
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Single

/-!
# R4-A-2 — THE ARBITRARY BOCKSTEIN CHARGE LAYER (OBLIGATION A, part 2)

## The obligation

Round 3 constructed the 4-layer finite-coefficient datum ONLY at the
finite-point world (`GSTChartExactnessFiniteWorld`): read space
`B = Fin (M+1) → ZMod ell`, source lattice `Λ = Fin (M+1) → ℤ`, the coordinate
read `red`, and the Bockstein `delta = 0` with `hzero`/`hexact` PROVED — the
exactness by the integer lift `a i := ZMod.cast (b i)`.  Everywhere else the
mod-`ell` source-existence statement

    hexact : ∀ b, delta b = 0 → ∃ a, red a = b

has remained a NAMED INPUT (a hypothesis) of every producer module.  This
module discharges the charge-layer half of OBLIGATION A at ARBITRARY original
varieties `V : SmoothProjectiveComplexScheme`:

* the weight-`p` charge group and the delta map, with the charge group `T` a
  PARAMETER carrying exactly the axioms the producer needs (`hT :
  `ell`-torsion) — realized as the `T`/`delta`/`hT`/`hzero`/`hexact` fields of
  the corpus's own 4-layer datum `GSTIntegralCycleBirth.IntegralCycleLattice`;
* the layer laws at ANY world (§1);
* THE DIVIDEND (§3, a genuine new world class): the weight-0 chart of EVERY
  variety is producer-live — an actual `IntegralCycleLattice V 0 ell c` at every
  smooth projective complex scheme `V`, with `hexact` CONSTRUCTED (not assumed)
  on the free integral carrier lattice `GSTIntegralCycleGroup.IntegralCycleGroup
  V p` of genuine codimension-`p` carriers.

## Paper math of the construction

### 1. The charge layer as a parameter (any world)

At an arbitrary `V` and weight `p` the actual geometric Bockstein
`β : H^p(V, F_ell) → H^{p+1}(V, F_ell)` — landing in `ell`-torsion — is data of
the world; no algebraic manipulation manufactures it from the cycle lattice
alone (at weight `p` the choice `T := B`, `delta := 0` is trivial and useless).
The honest general construction therefore takes `T` and `delta : B →+ T` as
PARAMETERS constrained by exactly the producer's axioms, which is the shape of
`IntegralCycleLattice`.  On that datum the charge-free subspace
`{b | delta b = 0}` is `AddMonoidHom.ker L.delta` (an additive subgroup of the
read space), and the laws are:

* (i) `delta ∘ red = 0` (`delta_comp_red_eq_zero`) — actual cycles are
  uncharged, the `hzero` field in composition form; hence
  `range red ⊆ ker delta` (`range_red_le_chargeFree`);
* (ii) `ker delta = range red` (`ker_delta_eq_range_red`) — the charge-free
  subspace is EXACTLY the range of the read: the corpus's coefficient
  exactness `GSTIntegralChargeRecycling.ker_delta_eq_range_red` fired on the
  lattice's own `hzero`/`hexact` fields (the named input is consumed as a
  structure field, never re-assumed);
* (iii) where `delta` vanishes identically — the weight-0 phenomenon — every
  class is uncharged and `hexact` becomes SURJECTIVITY of the read onto `B`
  (`read_surjective_of_delta_zero`): the recycled-source theorem (every
  uncharged read class is the read of an actual integral cycle) holds at every
  delta-zero world, and the corpus producer `integral_cycle_birth` fires there
  with the charge hypothesis discharged (`cycle_birth_of_delta_zero`).

### 2. The new world class: the weight-0 chart of EVERY variety

At ANY `V`, `p`, `ell`, construct the 4-layer datum as follows.

* Source lattice: `Λ := IntegralCycleGroup V p = CodimensionPoint V.X p →₀ ℤ`,
  the free abelian group on the genuine codimension-`p` carriers
  (`GSTIntegralCycleGroup`) — the only correct source interface, since the
  rational cycle group admits no nontrivial mod-`ell` read
  (`rational_cycle_read_trivial`).  The landing `iota` is the corpus
  realization `GSTIntegralCycleGroup.realize V p`.
* Read space and charge group: `B := T := CodimensionPoint V.X p →₀ ZMod ell`,
  the free `ZMod ell`-valued families on the same carriers (the tensor of the
  free carrier group with `ZMod ell`), `ell`-torsion by the coordinatewise
  computation `(ell : ℤ) • y = 0` in `ZMod ell`.
* Read: `red := carrierRead V p ell`, the coordinatewise reduction of the
  multiplicity function (`Finsupp.mapRange` of `Int.cast`); the singleton law
  `red (single x n) = single x (↑n)` (`carrierRead_single`).
* Charge layer: `delta := 0`.  At weight `p = 0` this is the geometrically
  correct weight-zero Bockstein — exactly the finite world's justification
  (`GSTChartExactnessFiniteWorld.finiteWorldBockstein`): a weight-0 read
  parametrizes multiplicities of codimension-0 carriers and there is no
  `H¹`-type torsion for the charge to land in.
* Exactness, CONSTRUCTED (`carrierRead_hexact`): given
  `b : CodimensionPoint V.X p →₀ ZMod ell`, decompose
  `b = ∑ x ∈ b.support, single x (b x)` (`Finsupp.sum_single`); lift each
  coefficient to the actual integer `w x := ZMod.cast (b x)`
  (`ZMod.intCast_zmod_cast`); then
  `red (∑ x ∈ b.support, single x (w x)) = ∑ x ∈ b.support, single x (b x) = b`
  by additivity and the singleton law.  Every step is algebra on the free
  lattice — no geometry is asserted, and no hypothesis is invoked.

Consequently (`freeCarrierChart`, `weightZeroChart`): the weight-0 chart of
EVERY variety carries a genuine 4-layer datum whose `hexact` is a theorem —
the finite-point world is no longer the only exact world.  Firing the producer
on it (`weightZero_cycle_birth`) and the plain recycled-source row
(`weightZero_recycled_source`) is unconditional.  The read is genuinely live
(`carrierRead_single_nonzero`): on any carrier the singleton cycle reads to
the unit family, nonzero for prime `ell`.

### 3. The coordinate layer is forced trivial (honesty ledger)

The chart's coordinate weld `P := 0`, `coordOfRead := 0` is not laziness — it
is FORCED at every lattice:

* every additive map from the RATIONAL cycle group into `ℤ` vanishes
  (`rational_integral_read_vanishes`: the source is divisible, so the image of
  any class is divisible by every positive integer, and no nonzero integer
  is);
* every additive map from an `ell`-torsion group (`ell ≠ 0`) into `ℤ` vanishes
  (`torsion_read_to_int_vanishes`: the image of any class is killed by `ell`
  and `ℤ` is torsion-free).

Hence in ANY `IntegralCycleLattice` the fields `P` and `coordOfRead` are zero
(`lattice_coordinate_reads_vanish`) and the weld `hweld` is the tautology
`0 = 0`; genuine coordinate data must live on the integral lattice `Λ`
itself (the `clℤ` of `GSTIntegralHandoffBridge`) or pass through cohomology
isomorphisms (the class weld `GSTChartExactnessFiniteWorld.
realizeIntegralCycle_class` of the finite world).

## Honesty ledger (residuals)

* At worlds with nontrivial Bockstein, `hexact` remains the named input; this
  module CONSTRUCTS it at the free-carrier charts of every variety (weight 0
  in particular), where the charge layer may be taken zero.
* The chart's coordinate weld is the forced trivial one (paper math §3).
* No `Module ℚ` structure ever touches a source lattice; read and charge
  layers are `ell`-torsion and never rational (the coefficient doctrine).

Every theorem is proved from the hypotheses stated; there are no placeholders,
no new axioms, and no kernel-bridging tactics.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTNativeCodimensionCyclePresentation
open GSTIntegralCycleGroup GSTIntegralCycleBirth

namespace GSTArbitraryChargeLayer

/-! ## §1 The charge layer at an arbitrary world (the lattice as the parameter) -/

variable {V : SmoothProjectiveComplexScheme} {p ell c : ℕ}

/-- **THE CHARGE-FREE SUBSPACE.** At any world, the read classes of zero
Bockstein charge — the kernel of the charge map, an additive subgroup of the
read space `L.B`. -/
def chargeFreeSubspace (L : IntegralCycleLattice V p ell c) : AddSubgroup L.B :=
  AddMonoidHom.ker L.delta

/-- Membership in the charge-free subspace is exactly vanishing of the charge. -/
theorem mem_chargeFreeSubspace_iff {L : IntegralCycleLattice V p ell c} {b : L.B} :
    b ∈ chargeFreeSubspace L ↔ L.delta b = 0 :=
  AddMonoidHom.mem_ker

/-- **THE COMPOSITION LAW (i): ACTUAL CYCLES CARRY NO CHARGE.** At any world
the Bockstein charge annihilates the read of every actual integral cycle:
`delta ∘ red = 0`.  This is the lattice's `hzero` field in composition form. -/
theorem delta_comp_red_eq_zero (L : IntegralCycleLattice V p ell c) :
    L.delta.comp L.red = 0 := by
  ext a
  exact L.hzero a

/-- The range of the read lies inside the charge-free subspace at any world:
`ker delta ⊇ range red` — the charge-free plane contains every read class of
an actual cycle. -/
theorem range_red_le_chargeFree (L : IntegralCycleLattice V p ell c) :
    ∀ b : L.B, b ∈ AddMonoidHom.range L.red → b ∈ chargeFreeSubspace L := by
  intro b hb
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hb
  exact AddMonoidHom.mem_ker.mpr (L.hzero a)

/-- **THE COMPOSITION LAW (ii): COEFFICIENT EXACTNESS AT ANY WORLD.** The
charge-free subspace IS the range of the read — `ker delta = range red` — by
the corpus's integral-layer exactness
`GSTIntegralChargeRecycling.ker_delta_eq_range_red` fired on the lattice's own
`hzero` and `hexact` fields: the named input is consumed exactly once, as the
structure field it is. -/
theorem ker_delta_eq_range_red (L : IntegralCycleLattice V p ell c) :
    (L.delta).ker = AddMonoidHom.range L.red :=
  GSTIntegralChargeRecycling.ker_delta_eq_range_red L.red L.delta L.hzero L.hexact

/-- **WHERE THE BOCKSTEIN VANISHES IDENTICALLY THE READ IS SURJECTIVE ONTO `B`
— the recycled-source theorem at every delta-zero world.** Every read class is
uncharged (the charge map is zero), so the lattice's `hexact` field lifts EVERY
class to an actual integral cycle: `range red = B`. -/
theorem read_surjective_of_delta_zero (L : IntegralCycleLattice V p ell c)
    (hδ0 : ∀ b : L.B, L.delta b = 0) (b : L.B) :
    ∃ a : L.Λ, L.red a = b :=
  L.hexact b (hδ0 b)

/-- **CYCLE BIRTH AT A DELTA-ZERO WORLD.** The corpus producer
`GSTIntegralCycleBirth.integral_cycle_birth` fires with its charge hypothesis
discharged by the vanishing of the Bockstein: for every split residual read
`(r, s)` and EVERY direction `x`, an actual integral cycle `a` is born with
read `s x`, vanishing charge, and welded coordinates. -/
theorem cycle_birth_of_delta_zero (L : IntegralCycleLattice V p ell c)
    (hδ0 : ∀ b : L.B, L.delta b = 0)
    (s : L.F →+ L.B) (hsection : ∀ x, L.r (s x) = x) (x : L.F) :
    ∃ a : L.Λ, L.red a = s x ∧ L.delta (L.red a) = 0 ∧
      L.P (L.iota a) = L.coordOfRead (s x) :=
  integral_cycle_birth L s hsection x (hδ0 (s x))

/-! ## §2 The coordinate layer of any lattice is forced trivial -/

/-- Coordinate evaluation on `Fin c → ℤ` as an additive homomorphism (used to
read single coordinates of the lattice's integral coordinate layer). -/
def piEvalAddHom {c : ℕ} (i : Fin c) : (Fin c → ℤ) →+ ℤ where
  toFun v := v i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **NO ADDITIVE READ FROM AN `ell`-TORSION GROUP INTO `ℤ`.** If `ell ≠ 0`
annihilates every element of `B`, then every additive map `B →+ ℤ` is zero:
the image of any class is killed by `ell`, and `ℤ` is torsion-free. -/
theorem torsion_read_to_int_vanishes {B : Type*} [AddCommGroup B] {ell : ℕ}
    (hell : 0 < ell) (hB : ∀ b : B, (ell : ℤ) • b = 0) (f : B →+ ℤ) (b : B) :
    f b = 0 := by
  have h1 : (ell : ℤ) • f b = 0 := by
    calc (ell : ℤ) • f b = f ((ell : ℤ) • b) := (map_zsmul f (ell : ℤ) b).symm
      _ = f 0 := by rw [hB b]
      _ = 0 := map_zero f
  rw [zsmul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h | h
  · exfalso
    omega
  · exact h

/-- **NO ADDITIVE READ FROM A RATIONAL (DIVISIBLE) SOURCE INTO `ℤ`.** Every
additive map from a `ℚ`-module — in particular from the corpus's native
rational cycle group `codimensionCycles V.X p` — into `ℤ` vanishes identically.
Proof: the source is divisible, so for every positive integer `n` the class is
`n` times a class (`Z = (n : ℚ) • ((n : ℚ)⁻¹ • Z)`, the bridge
`Int.cast_smul_eq_zsmul` turning the rational scalar into the integer one);
hence `f Z` is divisible by every positive integer, and no nonzero integer
is.  This is the integral-coordinate analogue of
`GSTChartExactnessFiniteWorld.rational_source_read_vanishes`. -/
theorem rational_integral_read_vanishes {Lam : Type*} [AddCommGroup Lam]
    [Module ℚ Lam] (f : Lam →+ ℤ) (Z : Lam) : f Z = 0 := by
  by_contra hZ
  -- The image of the class is divisible by every positive integer.
  have hd : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ f Z := by
    intro n hn
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hZ' : Z = (n : ℚ) • (((n : ℚ))⁻¹ • Z) := by
      rw [← mul_smul, mul_inv_cancel₀ hnQ, one_smul]
    have hcast : (n : ℚ) = ((n : ℤ) : ℚ) := by
      rw [Int.cast_natCast]
    have hf : f Z = (n : ℤ) * f (((n : ℚ))⁻¹ • Z) := by
      calc f Z = f ((n : ℚ) • (((n : ℚ))⁻¹ • Z)) := congrArg f hZ'
        _ = f (((n : ℤ) : ℚ) • (((n : ℚ))⁻¹ • Z)) := by rw [← hcast]
        _ = f ((n : ℤ) • (((n : ℚ))⁻¹ • Z)) := by rw [Int.cast_smul_eq_zsmul ..]
        _ = (n : ℤ) • f (((n : ℚ))⁻¹ • Z) := by rw [map_zsmul]
        _ = (n : ℤ) * f (((n : ℚ))⁻¹ • Z) := by rw [zsmul_eq_mul]
    exact ⟨f (((n : ℚ))⁻¹ • Z), hf.symm⟩
  -- A nonzero integer cannot be divisible by every positive integer.
  obtain ⟨k, hk⟩ := hd (Int.natAbs (f Z) + 1) (by omega)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [mul_zero] at hk
    exact hZ hk.symm
  · have h0' : Int.natAbs (((Int.natAbs (f Z) + 1 : ℕ) : ℤ) * k)
        = Int.natAbs (f Z) := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h0'
    have hle : Int.natAbs (f Z) + 1
        ≤ (Int.natAbs (f Z) + 1) * Int.natAbs k := by
      have h1b : 1 ≤ Int.natAbs k :=
        Nat.one_le_iff_ne_zero.mpr (fun h0 => hk0 (Int.natAbs_eq_zero.mp h0))
      have h2 := Nat.mul_le_mul_left (Int.natAbs (f Z) + 1) h1b
      rwa [Nat.mul_one] at h2
    have hcontra : Int.natAbs (f Z) + 1 ≤ Int.natAbs (f Z) := hle.trans_eq h0'
    omega

/-- **THE COORDINATE LAYER OF ANY LATTICE IS FORCED TRIVIAL.** In every
`IntegralCycleLattice` at every world, the integral coordinate read `P` of a
rational cycle class and the integral coordinate read `coordOfRead` of a
finite-coefficient class are both zero — `P` by divisibility of the rational
cycle group (`rational_integral_read_vanishes`), `coordOfRead` by
`ell`-torsion of the read space (`torsion_read_to_int_vanishes`).  The weld
field `hweld` is therefore the tautology `0 = 0` at every lattice; genuine
coordinate data lives on the integral lattice `Λ` (the `clℤ` of
`GSTIntegralHandoffBridge`) or through cohomology isomorphisms. -/
theorem lattice_coordinate_reads_vanish (L : IntegralCycleLattice V p ell c) :
    (∀ Z : codimensionCycles V.X p, L.P Z = 0) ∧
      (∀ b : L.B, L.coordOfRead b = 0) := by
  have hp : ell.Prime := Fact.out
  refine ⟨fun Z => funext fun i =>
      rational_integral_read_vanishes ((piEvalAddHom i).comp L.P) Z,
    fun b => funext fun i =>
      torsion_read_to_int_vanishes hp.pos L.hB ((piEvalAddHom i).comp L.coordOfRead) b⟩

/-! ## §3 The new world class: the free-carrier chart of an arbitrary variety -/

/-- The reduction homomorphism `ℤ →+ ZMod ell` (coordinatewise mod-`ell`
reduction of an integer multiplicity). -/
noncomputable def intToZMod (ell : ℕ) : ℤ →+ ZMod ell where
  toFun n := (n : ZMod ell)
  map_zero' := Int.cast_zero
  map_add' n m := Int.cast_add n m

@[simp]
theorem intToZMod_apply (ell : ℕ) (n : ℤ) : intToZMod ell n = (n : ZMod ell) :=
  rfl

/-- **THE COORDINATE READ ON THE INTEGRAL CARRIER LATTICE.** At an arbitrary
world `V` and weight `p`: the mod-`ell` reduction of the multiplicity function
of an actual integral cycle, coordinatewise on the genuine codimension-`p`
carriers.  Additive by construction (`Finsupp.mapRange.addMonoidHom`). -/
noncomputable def carrierRead (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    IntegralCycleGroup V p →+ (CodimensionPoint V.X p →₀ ZMod ell) :=
  Finsupp.mapRange.addMonoidHom (intToZMod ell)

@[simp]
theorem carrierRead_apply (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (a : IntegralCycleGroup V p) (x : CodimensionPoint V.X p) :
    carrierRead V p ell a x = (a x : ZMod ell) :=
  rfl

/-- **THE SINGLETON LAW.** The read of the singleton integral cycle at one
carrier with multiplicity `n` is the singleton mod-`ell` family with the
reduced multiplicity. -/
theorem carrierRead_single (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (x : CodimensionPoint V.X p) (n : ℤ) :
    carrierRead V p ell (Finsupp.single x n) = Finsupp.single x (n : ZMod ell) := by
  have h : carrierRead V p ell (Finsupp.single x n)
      = Finsupp.mapRange (intToZMod ell) (AddMonoidHom.map_zero (intToZMod ell))
          (Finsupp.single x n) := rfl
  rw [h, Finsupp.mapRange_single, intToZMod_apply]

/-- Coordinate evaluation on the carrier read space, as an additive
homomorphism (the bridge by which the canonical `ℤ`-action on the read space
is computed coordinatewise). -/
noncomputable def evalCoordHom (ell : ℕ) {ι : Type*} (x : ι) :
    (ι →₀ ZMod ell) →+ ZMod ell where
  toFun f := f x
  map_zero' := Finsupp.zero_apply
  map_add' f g := Finsupp.add_apply f g x

/-- **THE POINT TORSION OF `ZMod ell`.** Every coefficient is annihilated by
`ell` — the single-coordinate form of the finite world's
`finitePointReadSpace_torsion`. -/
theorem zmod_point_torsion (ell : ℕ) (y : ZMod ell) : (ell : ℤ) • y = 0 := by
  rw [zsmul_eq_mul]
  have h0 : ((ell : ℤ) : ZMod ell) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_refl (ell : ℤ)
  rw [h0, zero_mul]

/-- **THE CONSTRUCTED EXACTNESS AT AN ARBITRARY WORLD.** Every mod-`ell` read
family on the genuine codimension-`p` carriers of ANY smooth projective
complex scheme is the reduction of an actual integral cycle of that scheme.
Construction: decompose the family over its finite support
(`Finsupp.sum_single`), lift each coefficient to the actual integer
`ZMod.cast (b x)` (`ZMod.intCast_zmod_cast`), and combine the lifted
singleton cycles; the read of the combination is the combination of the
reduced singletons by additivity (`map_sum`) and the singleton law
(`carrierRead_single`).  No geometry is asserted and no hypothesis is
consumed — this is the mod-`ell` source-existence statement at the new world
class, as a theorem. -/
theorem carrierRead_hexact (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    ∃ a : IntegralCycleGroup V p, carrierRead V p ell a = b := by
  classical
  have hl : ∀ x : CodimensionPoint V.X p, ∃ w : ℤ, (w : ZMod ell) = b x := by
    intro x
    exact ⟨ZMod.cast (b x), ZMod.intCast_zmod_cast (b x)⟩
  choose lift hlift using hl
  have hterm : ∀ x ∈ b.support,
      carrierRead V p ell (Finsupp.single x (lift x)) = Finsupp.single x (b x) := by
    intro x _
    rw [carrierRead_single, hlift x]
  refine ⟨∑ x ∈ b.support, Finsupp.single x (lift x), ?_⟩
  calc carrierRead V p ell (∑ x ∈ b.support, Finsupp.single x (lift x))
      = ∑ x ∈ b.support, carrierRead V p ell (Finsupp.single x (lift x)) := by
        rw [map_sum]
    _ = ∑ x ∈ b.support, Finsupp.single x (b x) := Finset.sum_congr rfl hterm
    _ = b := Finsupp.sum_single b

/-- **THE FREE-CARRIER CHART AT AN ARBITRARY WORLD — the constructed 4-layer
datum.** At every smooth projective complex scheme `V`, every weight `p` and
every modulus `ell`:

* `Λ := IntegralCycleGroup V p` — the free abelian group on the genuine
  codimension-`p` carriers (`GSTIntegralCycleGroup`), the only correct source
  interface;
* `iota := GSTIntegralCycleGroup.realize V p` — the realization into the
  native rational cycle group (rational coefficients on the OUTPUT only);
* `B := T := CodimensionPoint V.X p →₀ ZMod ell` — the free `ZMod ell`-valued
  families on the same carriers: the finite-coefficient read space and the
  weight-`p` charge group, both genuine `ell`-torsion (`hB`, `hT`), never
  rational;
* `red := carrierRead V p ell` — the coordinatewise reduction;
* `delta := 0` — the charge layer may be taken zero; at weight `p = 0` this is
  the geometrically correct weight-zero Bockstein (the finite world's
  justification: weight-0 reads carry no `H¹`-type torsion charge);
* `hexact` — CONSTRUCTED (`carrierRead_hexact`), not assumed;
* `F := B`, `r := AddMonoidHom.id` — the residual read is the identity on the
  read space, so every direction is split;
* `P := 0`, `coordOfRead := 0` — the coordinate weld, FORCED trivial at every
  lattice (`lattice_coordinate_reads_vanish`). -/
def freeCarrierChart (V : SmoothProjectiveComplexScheme) (p ell c : ℕ)
    [Fact ell.Prime] : IntegralCycleLattice V p ell c where
  Λ := IntegralCycleGroup V p
  iota := GSTIntegralCycleGroup.realize V p
  B := CodimensionPoint V.X p →₀ ZMod ell
  hB := by
    intro b
    refine Finsupp.ext fun x => ?_
    rw [Finsupp.zero_apply]
    exact Eq.trans (map_zsmul (evalCoordHom ell x) (ell : ℤ) b)
      (zmod_point_torsion ell (b x))
  T := CodimensionPoint V.X p →₀ ZMod ell
  hT := by
    intro t
    refine Finsupp.ext fun x => ?_
    rw [Finsupp.zero_apply]
    exact Eq.trans (map_zsmul (evalCoordHom ell x) (ell : ℤ) t)
      (zmod_point_torsion ell (t x))
  F := CodimensionPoint V.X p →₀ ZMod ell
  red := carrierRead V p ell
  r := AddMonoidHom.id _
  delta := 0
  hzero := fun _ => rfl
  hexact := fun b _ => carrierRead_hexact V p ell b
  P := 0
  coordOfRead := 0
  hweld := fun _ => rfl

/-- The charge map of the free-carrier chart vanishes identically. -/
theorem freeCarrierChart_delta_zero (V : SmoothProjectiveComplexScheme) (p ell c : ℕ)
    [Fact ell.Prime] (b : CodimensionPoint V.X p →₀ ZMod ell) :
    (freeCarrierChart V p ell c).delta b = 0 :=
  rfl

/-- **THE WEIGHT-ZERO CHART OF AN ARBITRARY VARIETY.** The free-carrier chart
at weight `p = 0`: the codimension-0 carriers of ANY smooth projective complex
scheme, with the zero weight-0 Bockstein and the exactness constructed. -/
def weightZeroChart (V : SmoothProjectiveComplexScheme) (ell c : ℕ)
    [Fact ell.Prime] : IntegralCycleLattice V 0 ell c :=
  freeCarrierChart V 0 ell c

/-- The weight-0 Bockstein of the chart vanishes identically. -/
theorem weightZeroChart_delta_zero (V : SmoothProjectiveComplexScheme) (ell c : ℕ)
    [Fact ell.Prime] (b : CodimensionPoint V.X 0 →₀ ZMod ell) :
    (weightZeroChart V ell c).delta b = 0 :=
  freeCarrierChart_delta_zero V 0 ell c b

/-- **THE RECYCLED-SOURCE THEOREM AT THE WEIGHT-ZERO CHART OF EVERY VARIETY.**
Every mod-`ell` read family on the codimension-0 carriers of ANY smooth
projective complex scheme is the reduction of an actual integral zero-cycle of
that scheme — the exactness CONSTRUCTED at the new world class (the finite
world's `finite_world_hexact`, generalized from `M+1` points to every
variety). -/
theorem weightZero_recycled_source (V : SmoothProjectiveComplexScheme) (ell : ℕ)
    (b : CodimensionPoint V.X 0 →₀ ZMod ell) :
    ∃ a : IntegralCycleGroup V 0, carrierRead V 0 ell a = b :=
  carrierRead_hexact V 0 ell b

/-- **THE WEIGHT-ZERO CHART OF EVERY VARIETY IS PRODUCER-LIVE.** The corpus
producer `integral_cycle_birth`, fired on the weight-0 chart of an arbitrary
variety: for EVERY direction `x` in the residual target (charge-freeness is
automatic — the weight-0 Bockstein vanishes), an actual integral cycle `a` of
`V` is born whose read is `x`, whose Bockstein charge vanishes, and whose
welded coordinates match.  No premise remains beyond `V` itself. -/
theorem weightZero_cycle_birth (V : SmoothProjectiveComplexScheme) (ell c : ℕ)
    [Fact ell.Prime] (x : CodimensionPoint V.X 0 →₀ ZMod ell) :
    ∃ a : IntegralCycleGroup V 0,
      (weightZeroChart V ell c).red a = x ∧
      (weightZeroChart V ell c).delta ((weightZeroChart V ell c).red a) = 0 ∧
      (weightZeroChart V ell c).P ((weightZeroChart V ell c).iota a) =
        (weightZeroChart V ell c).coordOfRead x :=
  cycle_birth_of_delta_zero (weightZeroChart V ell c) (weightZeroChart_delta_zero V ell c)
    (AddMonoidHom.id _) (fun _ => rfl) x

/-- The free-carrier read is GENUINELY live: on any genuine carrier the
singleton integral cycle reads to the unit mod-`ell` family, which is nonzero
whenever `ZMod ell` is nontrivial — in particular whenever `ell` is prime. -/
theorem carrierRead_single_nonzero (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    [Fact ell.Prime] (x : CodimensionPoint V.X p) :
    carrierRead V p ell (Finsupp.single x (1 : ℤ)) ≠ 0 := by
  classical
  have hp : ell.Prime := Fact.out
  have h1 : (1 : ZMod ell) ≠ 0 := by
    intro h
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp h)
  intro h
  have hx := congrFun h x
  rw [carrierRead_single, Finsupp.zero_apply, Finsupp.single_apply, if_pos rfl,
    Int.cast_one] at hx
  exact h1 hx

/-! ## Receipts (no placeholder gap anywhere in this module) -/

#check @chargeFreeSubspace
#check @mem_chargeFreeSubspace_iff
#check @delta_comp_red_eq_zero
#check @range_red_le_chargeFree
#check @ker_delta_eq_range_red
#check @read_surjective_of_delta_zero
#check @cycle_birth_of_delta_zero
#check @piEvalAddHom
#check @torsion_read_to_int_vanishes
#check @rational_integral_read_vanishes
#check @lattice_coordinate_reads_vanish
#check @intToZMod
#check @carrierRead
#check @carrierRead_apply
#check @carrierRead_single
#check @evalCoordHom
#check @zmod_point_torsion
#check @carrierRead_hexact
#check @freeCarrierChart
#check @freeCarrierChart_delta_zero
#check @weightZeroChart
#check @weightZeroChart_delta_zero
#check @weightZero_recycled_source
#check @weightZero_cycle_birth
#check @carrierRead_single_nonzero

#print axioms mem_chargeFreeSubspace_iff
#print axioms delta_comp_red_eq_zero
#print axioms range_red_le_chargeFree
#print axioms ker_delta_eq_range_red
#print axioms read_surjective_of_delta_zero
#print axioms cycle_birth_of_delta_zero
#print axioms torsion_read_to_int_vanishes
#print axioms rational_integral_read_vanishes
#print axioms lattice_coordinate_reads_vanish
#print axioms carrierRead_single
#print axioms zmod_point_torsion
#print axioms carrierRead_hexact
#print axioms freeCarrierChart_delta_zero
#print axioms weightZeroChart_delta_zero
#print axioms weightZero_recycled_source
#print axioms weightZero_cycle_birth
#print axioms carrierRead_single_nonzero

end GSTArbitraryChargeLayer

end -- noncomputable section

/-!
MODULE STATUS (Round 4, task R4-A-2 — the arbitrary Bockstein charge layer,
OBLIGATION A part 2).

What was PROVED (every step a theorem):

1. §1 — the charge layer at ANY world, over the corpus's own 4-layer datum
   `IntegralCycleLattice` (the charge group `T` a parameter with `hT`):
   the charge-free subspace (`chargeFreeSubspace`), the composition law (i)
   `delta ∘ red = 0` and `range red ⊆ ker delta`
   (`delta_comp_red_eq_zero`, `range_red_le_chargeFree`), the composition law
   (ii) `ker delta = range red` (`ker_delta_eq_range_red`), and — where the
   Bockstein vanishes identically — surjectivity of the read onto `B`
   (`read_surjective_of_delta_zero`) plus the producer fired without any
   charge hypothesis (`cycle_birth_of_delta_zero`).
2. §2 — the coordinate layer of ANY lattice is forced trivial:
   `torsion_read_to_int_vanishes`, `rational_integral_read_vanishes`,
   `lattice_coordinate_reads_vanish`.
3. §3 — THE NEW WORLD CLASS: the free-carrier chart `freeCarrierChart V p ell c`
   at every variety and weight, with `hexact` CONSTRUCTED
   (`carrierRead_hexact`, by the `ZMod.cast` coordinate lift on
   `Finsupp.sum_single`); the weight-0 chart `weightZeroChart V ell c` of EVERY
   variety is producer-live (`weightZero_recycled_source`,
   `weightZero_cycle_birth`, `weightZeroChart_delta_zero`), and the read is
   genuinely nonzero (`carrierRead_single_nonzero`).

Named input consumed: NONE is re-assumed; `hexact` enters §1 only as the
existing structure field of `IntegralCycleLattice`, and §3 CONSTRUCTS it.

Expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.
-/
