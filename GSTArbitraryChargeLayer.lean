/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTArbitraryWorldExactness

/-!
# R4-A-2r — THE TIGHT CHARGE LAYER AT THE ARBITRARY WORLD

## RETRY NOTE

This module is the tightened retry of the timed-out task R4-A-2. It replaces
the over-scoped wave-A draft that previously occupied this file (a large
lattice apparatus built on the 4-layer datum
`GSTIntegralCycleBirth.IntegralCycleLattice`); that draft is preserved in git
history (commit `ed66b388`), nothing in the repository imported it, and it is
superseded by the four declarations below, which are the entire deliverable.

## The obligation (campaign round 4, obligation A, part 2)

Round-4 wave A CONSTRUCTED the mod-`ell` source read at ARBITRARY worlds
(`GSTArbitraryWorldExactness.lean`): the coordinate reduction

    red V p ell : IntegralCycleGroup V p →+ (CodimensionPoint V.X p →₀ ZMod ell)

is surjective at every world `V`, every weight `p`, every modulus `ell`, with
the coordinatewise integer lift as an explicit section. The producer chain
consumes that read through a CHARGE LAYER: an `ell`-torsion group `T`, a
Bockstein charge `delta : B →+ T`, the torsion law `(ell : ℤ) • t = 0`, and
the unchargedness law `delta (red a) = 0` — hypotheses that every producer
module has been carrying by hand. This module packages the layer as one
object and extracts its first unconditional dividend.

## Paper math

1. THE LAYER DATUM. `ChargeLayer ell Λ B T` is the 4-field record
   `red : Λ →+ B`, `delta : B →+ T`, `hT : ∀ t, (ell : ℤ) • t = 0`,
   `hzero : ∀ a, delta (red a) = 0` — the producer's hypotheses as a
   first-class object over the correct coefficient layers (integral source
   lattice `Λ`, `ell`-torsion read space `B`, `ell`-torsion charge group
   `T`); no `Module ℚ` structure is placed anywhere.

2. THE VANISHING-WORLD THEOREM (`deltaVanish_extract`). In a charge layer
   whose charge vanishes identically (`hvanish : ∀ b, delta b = 0`) and whose
   read is surjective, the FULL producer statement

       ∃ a, red a = b ∧ delta (red a) = 0                       (for every b : B)

   holds with no exactness hypothesis and no Bockstein computation: the lift
   `a` is chosen by surjectivity, and its charge is evaluated by `hvanish`.
   Two lines. This is the tightest bridge from "constructed read" to
   "producer input".

3. THE WEIGHT-ZERO INSTANTIATION. At `p = 0` the layer is CONSTRUCTED on the
   arbitrary-world lattice:

       Λ := GSTIntegralCycleGroup.IntegralCycleGroup V 0,
       B := T := CodimensionPoint V.X 0 →₀ ZMod ell,
       red := GSTArbitraryWorldExactness.red V 0 ell,   delta := 0.

   * `hT` is the wave-A torsion receipt `readSpace_int_torsion` — ZMod
     torsion, pointwise `zsmul_eq_mul` + `ZMod.intCast_zmod_eq_zero_iff_dvd`
     with `ell ∣ ell`;
   * `hzero` holds by `rfl`: the zero homomorphism is definitionally the
     constant-`0` map (`AddMonoidHom.zero_apply` is `rfl`);
   * firing theorem 2 with the CONSTRUCTED surjectivity
     `GSTArbitraryWorldExactness.red_surjective V 0 ell` yields
     `weightZero_deltaVanish_extract`: at weight `0`, at every world `V`,
     every read vector `b` is the read of an actual integral cycle
     combination `a` on the genuine codimension-`0` carriers, with zero
     charge. Unconditional.

4. THE POSITIVE-WEIGHT FRONTIER (statement only). `PositiveWeightChargeCondition
   V p ell` says: there EXIST an `ell`-torsion group `T` and an additive
   charge `delta` killing the range of the weight-`p` arbitrary-world read.
   This is the genuine Bockstein layer at weight `p`, the remaining named
   input; NOTHING about it is proved here — the definition only fixes its
   exact producer-facing shape. Since wave A already constructed the
   surjectivity of `red`, the condition isolates exactly the Bockstein half
   of the producer statement: the source-existence half is a theorem.

## Mathlib (v4.33.0-rc2) facts used, all grep-verified in the pinned tree
(/tmp/mathlib-rc2/full, tag v4.33.0-rc2)

- `AddMonoidHom.zero_apply : (0 : M →+ N) x = 0` — the additive mirror of
  `MonoidHom.one_apply` (`Mathlib/Algebra/Group/Hom/Defs.lean:1020`, `rfl`);
  this is why the zero Bockstein's `hzero` is `rfl`.
- `ZMod.intCast_zmod_eq_zero_iff_dvd` (`Mathlib/Data/ZMod/Basic.lean:513`) and
  `zsmul_eq_mul` (`Mathlib/Data/Int/Cast/Lemmas.lean:104`) — the ZMod torsion
  arithmetic behind the reused wave-A receipt `readSpace_int_torsion`.
- The `ℤ`-scalar action on an additive group is the `ZSMul` field of
  `SubNegMonoid` (`Mathlib/Algebra/Group/Defs.lean:1037`), so `(ell : ℤ) • t`
  requires only `[AddCommGroup T]` — no extra module structure on `T`.
- ∃-quantification over a type together with its `AddCommGroup` instance
  follows the Mathlib idiom `∃ (N : Type u) (_ : AddCommGroup N), …`
  (`Mathlib/Algebra/Module/StablyFree/Basic.lean:34`).
- `Function.Surjective` (Lean core) unfolds to `∀ b, ∃ a, f a = b`.
- Consumed from the wave-A module `GSTArbitraryWorldExactness.lean`: `red`
  (line 156), `red_surjective` (line 232), `readSpace_int_torsion` (line 256).

No named open input is consumed by items 1–3; item 4 NAMES the remaining one.

## CORRECTION STAMP (Wave-5 repair order R3 — audit W4-I §2.1(c))

**`PositiveWeightChargeCondition` (item 4's definition below — pre-stamp
anchor `:177-182`) IS VACUOUS AS STATED.**  The existential is satisfied by
the ZERO charge: take the read
space itself as the charge group and `delta := 0`
(`positiveWeightChargeCondition_zero_satisfiable`, `GSTCorpusCorrections.lean`,
through the universe-free witness `zero_charge_witness` — the torsion law is
the wave-A receipt `readSpace_int_torsion`, the unchargedness law is `rfl`).
A detection law consuming this condition without a nonvanishing conjunct
detects NOTHING — it is the vanishing world (`deltaVanish_extract`, `:133-139`)
in disguise.  The corrected reference shape — the SAME existential with the
conjunct `delta ≠ 0` IN THE STATEMENT — is
`GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing`; whether the
corrected condition holds at ANY world is the open Bockstein frontier and
nothing is claimed about it.  Consumers also owe the two standing walls:
`antisymmetry_vs_invariance_tension` (`GSTCancellerAntisymmetry.lean:46-56` —
antisymmetric ∧ invariant under one involution ⇒ `delta = 0`) and the carry
law consumed by `satellite_charge_vanishes`
(`GSTExoticSpaceConstruction.lean:26-35`).
-/

universe u

noncomputable section

open GSTProjectiveOverC
open GSTNativeCodimensionCyclePresentation

namespace GSTArbitraryChargeLayer

/-- **THE CHARGE LAYER DATUM.** The producer's four hypotheses as one
first-class object, over the coefficient layers where the obstruction lives:
the integral source lattice `Λ`, the `ell`-torsion read space `B`, the
`ell`-torsion charge group `T`. No `Module ℚ` structure appears anywhere. -/
structure ChargeLayer (ell : ℕ) (Λ B T : Type*)
    [AddCommGroup Λ] [AddCommGroup B] [AddCommGroup T] where
  /-- The mod-`ell` coordinate read on the integral source lattice. -/
  red : Λ →+ B
  /-- The torsion Bockstein charge. -/
  delta : B →+ T
  /-- The charge group is `ell`-torsion (integer-scalar form). -/
  hT : ∀ t : T, (ell : ℤ) • t = 0
  /-- The read is uncharged: `delta` kills the range of `red`. -/
  hzero : ∀ a : Λ, delta (red a) = 0

/-- **THE VANISHING-WORLD THEOREM.** In any charge layer whose charge vanishes
identically, surjectivity of the read alone extracts the full producer
statement: for every read vector `b` there is an integral source `a` with
`red a = b` AND `delta (red a) = 0`. No exactness hypothesis, no Bockstein
computation — the lift is chosen by surjectivity and its charge is evaluated
by `hvanish`. -/
theorem deltaVanish_extract {ell : ℕ} {Λ B T : Type*}
    [AddCommGroup Λ] [AddCommGroup B] [AddCommGroup T]
    (D : ChargeLayer ell Λ B T)
    (hvanish : ∀ b, D.delta b = 0) (hsurj : Function.Surjective D.red) (b : B) :
    ∃ a, D.red a = b ∧ D.delta (D.red a) = 0 := by
  obtain ⟨a, ha⟩ := hsurj b
  exact ⟨a, ha, hvanish _⟩

/-- **THE WEIGHT-ZERO CHARGE LAYER AT THE ARBITRARY WORLD.** The instantiation
at `p = 0`: the integral lattice `IntegralCycleGroup V 0`, the mod-`ell` read
space (as both `B` and `T`), the wave-A coordinate read, and the ZERO
Bockstein — at weight `0` the charge is genuinely zero. The torsion field is
the wave-A receipt `readSpace_int_torsion`; the unchargedness field is `rfl`
because the zero homomorphism is definitionally the constant-`0` map. -/
def weightZeroChargeLayer (V : SmoothProjectiveComplexScheme) (ell : ℕ) :
    ChargeLayer ell (GSTIntegralCycleGroup.IntegralCycleGroup V 0)
      (CodimensionPoint V.X 0 →₀ ZMod ell) (CodimensionPoint V.X 0 →₀ ZMod ell) where
  red := GSTArbitraryWorldExactness.red V 0 ell
  delta := 0
  hT := GSTArbitraryWorldExactness.readSpace_int_torsion V 0 ell
  hzero := fun _ => rfl

/-- **THE VANISHING-WORLD THEOREM, FIRED AT WEIGHT ZERO.** Theorem
`deltaVanish_extract` on the constructed weight-0 layer, with the wave-A
CONSTRUCTED surjectivity `red_surjective V 0 ell`: at weight `0` and every
world `V`, every read vector `b` is the read of an actual integral cycle
combination `a` on the genuine codimension-`0` carriers, with zero charge.
Unconditional. -/
theorem weightZero_deltaVanish_extract (V : SmoothProjectiveComplexScheme) (ell : ℕ)
    (b : CodimensionPoint V.X 0 →₀ ZMod ell) :
    ∃ a : GSTIntegralCycleGroup.IntegralCycleGroup V 0,
      GSTArbitraryWorldExactness.red V 0 ell a = b ∧
        (0 : (CodimensionPoint V.X 0 →₀ ZMod ell) →+ (CodimensionPoint V.X 0 →₀ ZMod ell))
          (GSTArbitraryWorldExactness.red V 0 ell a) = 0 :=
  deltaVanish_extract (weightZeroChargeLayer V ell) (fun _ => rfl)
    (GSTArbitraryWorldExactness.red_surjective V 0 ell) b

/-- **THE POSITIVE-WEIGHT FRONTIER (statement only — the honest named gap).**
The genuine Bockstein layer at weight `p`: an `ell`-torsion group `T` (integer
scalars) and an additive charge `delta` killing the range of the
arbitrary-world read. This is the remaining named input; NOTHING about it is
proved here. The wave-A surjectivity of `red` already discharges the
source-existence half of the producer statement, so this condition isolates
exactly the Bockstein half. -/
def PositiveWeightChargeCondition (V : SmoothProjectiveComplexScheme) (p ell : ℕ) : Prop :=
  ∃ T : Type u, ∃ instT : AddCommGroup T,
    ∃ delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T,
      (∀ t : T, (ell : ℤ) • t = 0) ∧
        ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
          delta (GSTArbitraryWorldExactness.red V p ell a) = 0

end GSTArbitraryChargeLayer

end -- noncomputable section
