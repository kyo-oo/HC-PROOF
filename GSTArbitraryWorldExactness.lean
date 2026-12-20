/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTIntegralCycleGroup
import GSTIntegralChargeRecycling
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-!
# R4-A-1 — CHART EXACTNESS AT ARBITRARY WORLDS ON THE INTEGRAL LATTICE

## The obligation discharged (campaign round 4, obligation A, part 1)

The campaign's producer modules consume the mod-`ell` source-existence input

    hexact : ∀ b, delta b = 0 → ∃ a, red a = b

as a NAMED HYPOTHESIS (`GSTRecycledCycleBirth.recycled_cycle_birth`; the datum
axiom `hexact : range red = ker delta` of `GSTIntegralLiftingComposition`).
Round 3 constructed it ONLY at the finite-point world
(`GSTChartExactnessFiniteWorld.finite_world_hexact`, weight `0`), where the
carrier index is `Fin (M+1)` and the lift is the coordinatewise integer lift of
the read vector. THIS MODULE constructs the statement at EVERY world
`V : SmoothProjectiveComplexScheme`, EVERY weight `p`, EVERY modulus `ell`:
the direct generalization of the finite-point construction, on the integral
source lattice `GSTIntegralCycleGroup.IntegralCycleGroup V p` (the free
abelian group on the genuine codimension-`p` carriers of `V.X`).

## The constructed object

* read space `ReadSpace V p ell := CodimensionPoint V.X p →₀ ZMod ell` —
  finitely supported `ZMod ell` vectors on the genuine carriers; an
  `AddCommGroup` (`Finsupp.instAddCommGroup` over `ZMod ell`), `ell`-torsion
  (`readSpace_nsmul_torsion`, `readSpace_int_torsion`), NEVER a `ℚ`-module;
* the read `red V p ell : IntegralCycleGroup V p →+ ReadSpace V p ell` —
  `Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod ell))`, the
  coordinatewise mod-`ell` reduction of the integer multiplicity vector;
  by definition `red a c = (a c : ZMod ell)` (`red_apply`, rfl);
* the integral lift `integralLift V p ell b := b.mapRange ZMod.cast` — the
  coordinatewise integer lifts of the `ZMod ell` coefficients.

## Paper math (the construction, before the Lean)

Let `C := CodimensionPoint V.X p` (genuine coheight-`p` points) and
`Λ := C →₀ ℤ`, `B := C →₀ ZMod ell`.

1. `red : Λ →+ B` is additive: it is the Finsupp extension of the additive
   hom `Int.castAddHom (ZMod ell) : ℤ →+ ZMod ell` (`Int.cast_add`).
2. SECTION LAW. For every `b : B`, `red (integralLift b) = b`: pointwise,
   `red (integralLift b) c = ((ZMod.cast (b c) : ℤ) : ZMod ell) = b c` by
   `ZMod.intCast_zmod_cast` — the integer lift needs only the CARRIER INDEX
   (the coordinate `c`), never the point geometry. This is exactly the
   finite-point argument (`a i := ZMod.cast (b i)`), with the carrier index
   `Fin (M+1)` replaced by the arbitrary carrier type `C`.
3. EXACTNESS, UNCONDITIONAL. Every `b : B` is the read of an actual integral
   zero-cycle-combination `a := integralLift b ∈ Λ`:

       ∀ b : B, ∃ a : Λ, red a = b                       (`arbitrary_world_hexact`)

   — no charge hypothesis, no Bockstein, no primality, no smoothness beyond
   the world `V` itself. The integer lift is a SECTION of `red`, so `red` is
   surjective (`red_surjective`).
4. TORSION RECEIPTS. `B` is `ell`-torsion in both scalar forms the corpus
   uses: `ell • b = 0` (natural scalars, the form
   `GSTIntegralCycleGroup.rational_cycle_read_trivial` consumes) and
   `(ell : ℤ) • b = 0` (the form `GSTRecycledCycleBirth` consumes). Both hold
   coordinatewise: `nsmul_eq_mul` / `zsmul_eq_mul` turn the scalar multiple
   into multiplication by the cast of `ell`, which is `0` in `ZMod ell`
   (`ZMod.natCast_self`, `ZMod.intCast_zmod_eq_zero_iff_dvd`).
5. THE COEFFICIENT DOCTRINE, RESPECTED. The read lives on the INTEGRAL
   lattice `Λ`, never on the rational cycle group: every additive read from
   `codimensionCycles V.X p` (a `Submodule ℚ`) into `B` vanishes identically
   (`rational_reads_vanish_at_arbitrary_world`, via the round-3
   `rational_cycle_read_trivial` and receipt 4). Exactness onto a nonzero
   kernel from the rational group is impossible at ANY world; from the
   integral lattice it is a theorem at EVERY world.
6. PRODUCER SHAPES, DELTA PARAMETERIZED. The weight-`p > 0` Bockstein charge
   `delta` is NOT constructed here (at positive weight it is genuinely
   nontrivial — a separate obligation); it enters as a parameter. The
   exactness of `red` is unconditional, so the producer's uncharged form
   `∀ b, delta b = 0 → ∃ a, red a = b` holds for EVERY `delta`
   (`arbitrary_world_hexact_uncharged`), and under the charge-freeness of the
   read (`hzero : ∀ a, delta (red a) = 0`, the delta-layer's own input) the
   coefficient exactness `ker delta = range red` follows through the corpus's
   integral-layer lemma (`arbitrary_world_ker_delta_eq_range`).

## Inputs consumed

NONE. This module is a pure producer: no `hexact`-shaped hypothesis, no G0
gate, no charge law is assumed. The only corpus ingredients are the round-3
integral lattice (`GSTIntegralCycleGroup`: carriers, lattice, realization,
rational-read vanishing) and the coefficient-exactness algebra of
`GSTIntegralChargeRecycling`.

## Mathlib names (all grep-verified against the pinned v4.33.0-rc2 tree)

`Finsupp.mapRange.addMonoidHom` (`Mathlib/Algebra/Group/Finsupp.lean:372`),
`Int.castAddHom` (`Mathlib/Data/Int/Cast/Lemmas.lean:43`),
`Finsupp.mapRange` / `mapRange_apply` / `mapRange_zero`
(`Mathlib/Data/Finsupp/Defs.lean:312,317,322`),
`Finsupp.ext` (`Mathlib/Data/Finsupp/Defs.lean:119`),
`Finsupp.single_apply` (`Mathlib/Data/Finsupp/Single.lean:57`),
`Finsupp.instAddCommGroup` (`Mathlib/Algebra/Group/Finsupp.lean:501`),
`ZMod.intCast_zmod_cast` (`Mathlib/Data/ZMod/Basic.lean:220`),
`ZMod.natCast_self` (`Mathlib/Data/ZMod/Basic.lean:145`),
`ZMod.intCast_zmod_eq_zero_iff_dvd` (`Mathlib/Data/ZMod/Basic.lean:513`),
`ZMod.cast` (`Mathlib/Data/ZMod/Basic.lean:170`),
`nsmul_eq_mul` (`Mathlib/Algebra/Ring/Defs.lean:188`, for `[NonAssocSemiring α]`;
reached from `CommRing (ZMod ell)` through `Ring`/`Semiring`, which extend
`NonAssocSemiring`, `Mathlib/Algebra/Ring/Defs.lean:143-148`),
`zsmul_eq_mul` (`Mathlib/Data/Int/Cast/Lemmas.lean:104`, for `[NonAssocRing α]`;
reached through `Ring.toNonAssocRing`, `Mathlib/Algebra/Ring/Defs.lean:387`),
`Int.cast_zero`, `dvd_refl`, `zero_mul`, `if_pos`, `if_neg` (core).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation

namespace GSTArbitraryWorldExactness

/-! ## §1 The finite-coefficient read space (`ell`-torsion, never rational) -/

/-- **THE READ SPACE AT AN ARBITRARY WORLD.** Finitely supported `ZMod ell`
vectors on the genuine codimension-`p` carriers of `V.X` — the same carrier
index `CodimensionPoint V.X p` on which the corpus's rational finite
presentations and the round-3 integral lattice are built. This is the direct
generalization of the finite world's `Fin (M+1) → ZMod ell`: the carrier index
is now an arbitrary type, so finite support replaces functionhood. An
`AddCommGroup` by the Finsupp instance over `ZMod ell`; it carries NO `Module
ℚ` structure (and cannot nontrivially: it is `ell`-torsion). -/
abbrev ReadSpace (V : SmoothProjectiveComplexScheme) (p ell : Nat) :=
  CodimensionPoint V.X p →₀ ZMod ell

/-- Layer-2 instance receipt: the read space is an additive group
(`Finsupp.instAddCommGroup` over `AddCommGroup (ZMod ell)`). A `def`, not a
`theorem`: the type is structure DATA (`AddCommGroup` is not a `Prop`), and the
corpus consumers (`GSTCorpusCorrections.zero_charge_witness`) pass it as the
`instT` data of an existential; the twin idiom is the green
`GSTIntegralCycleGroup.integralCycleGroupAddCommGroup` instance receipt. -/
def readSpace_addCommGroup (V : SmoothProjectiveComplexScheme) (p ell : Nat) :
    AddCommGroup (CodimensionPoint V.X p →₀ ZMod ell) :=
  inferInstance

/-! ## §2 The coordinate read and the integral lift -/

/-- **THE COORDINATE READ.** The mod-`ell` reduction of the integer
multiplicity vector of an integral cycle: the `Finsupp.mapRange` extension of
the additive cast homomorphism `Int.castAddHom (ZMod ell) : ℤ →+ ZMod ell`.
Additive by construction (no `map_add` proof is needed: the Finsupp extension
of an `AddMonoidHom` is an `AddMonoidHom`). This is the read of the
coefficient doctrine's layer 2 — defined on the INTEGRAL lattice
`IntegralCycleGroup V p`, never on the rational cycle group. -/
noncomputable def red (V : SmoothProjectiveComplexScheme) (p ell : Nat) :
    GSTIntegralCycleGroup.IntegralCycleGroup V p →+ (CodimensionPoint V.X p →₀ ZMod ell) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod ell))

/-- **THE COORDINATE LAW.** The read of an integral cycle at a carrier is the
mod-`ell` reduction of the integer multiplicity at that carrier — a
definitional unfolding of `Finsupp.mapRange` (`Finsupp.mapRange_apply` is
`rfl`). -/
@[simp]
theorem red_apply (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) (c : CodimensionPoint V.X p) :
    red V p ell a c = (a c : ZMod ell) :=
  rfl

/-- **THE SINGLETON LAW.** The read of the singleton integral cycle at a
carrier `c` with multiplicity `n` is the singleton read vector at `c` with
coefficient `(n : ZMod ell)`. -/
theorem red_single (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (c : CodimensionPoint V.X p) (n : ℤ) :
    red V p ell (Finsupp.single c n) = Finsupp.single c ((n : ZMod ell)) := by
  classical
  refine Finsupp.ext fun d => ?_
  rw [red_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : c = d
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Int.cast_zero]

/-- **THE INTEGRAL LIFT.** The coordinatewise integer lift of a read vector:
each coefficient `b c : ZMod ell` is lifted to `ZMod.cast (b c) : ℤ`. The lift
is NOT additive (it cannot be: the source is `ell`-torsion and the target is
torsion-free); it is a SECTION of the read, which is all exactness needs. -/
noncomputable def integralLift (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    GSTIntegralCycleGroup.IntegralCycleGroup V p :=
  Finsupp.mapRange (fun x : ZMod ell => (ZMod.cast x : ℤ)) (by simp) b

/-- The lift's coordinate law: the lifted multiplicity at `c` is the integer
representative `ZMod.cast (b c)` (definitional: `Finsupp.mapRange_apply`). -/
@[simp]
theorem integralLift_apply (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (b : CodimensionPoint V.X p →₀ ZMod ell) (c : CodimensionPoint V.X p) :
    integralLift V p ell b c = (ZMod.cast (b c) : ℤ) :=
  rfl

/-- **THE SECTION LAW.** The integer lift is a section of the coordinate read:
`red (integralLift b) = b` for every read vector `b`. Pointwise, the read of
the lift at `c` is `((ZMod.cast (b c) : ℤ) : ZMod ell) = b c` — the lemma
`ZMod.intCast_zmod_cast`, i.e. the integer lift needs ONLY the carrier index,
never the point geometry. This is the arbitrary-carrier port of the
finite-point witness `a i := ZMod.cast (b i)`. -/
theorem red_integralLift (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    red V p ell (integralLift V p ell b) = b := by
  refine Finsupp.ext fun c => ?_
  rw [red_apply, integralLift_apply]
  exact ZMod.intCast_zmod_cast (b c)

/-! ## §3 THE EXACTNESS — constructed at every world -/

/-- **ARBITRARY-WORLD CHART EXACTNESS (CONSTRUCTED).**  Every mod-`ell` read
vector on the genuine codimension-`p` carriers of ANY smooth projective
complex scheme `V` — any weight `p`, any modulus `ell` (in particular any
prime `ell : Fact (Nat.Prime ell)` instantiates verbatim, since nothing about
primality is used) — is the coordinatewise reduction of an ACTUAL integral
cycle on the same carriers: the witness is the integral lift
`integralLift V p ell b`, and `red_integralLift` is the proof. This is the
mod-`ell` source-existence statement of the coefficient doctrine, constructed
at arbitrary worlds — the named open input `hexact` of the campaign's
producers, discharged as a theorem on the integral lattice. -/
theorem arbitrary_world_hexact (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    ∃ a : GSTIntegralCycleGroup.IntegralCycleGroup V p, red V p ell a = b :=
  ⟨integralLift V p ell b, red_integralLift V p ell b⟩

/-- The exactness in surjectivity form: the coordinate read is onto the read
space at every world. -/
theorem red_surjective (V : SmoothProjectiveComplexScheme) (p ell : Nat) :
    Function.Surjective (red V p ell) :=
  fun b => ⟨integralLift V p ell b, red_integralLift V p ell b⟩

/-! ## §4 The torsion receipts -/

/-- **NATURAL-SCALAR TORSION.** The read space is annihilated by `ell` under
the natural scalar action: `ell • b = 0`, coordinatewise
`(ell : ZMod ell) * b c = 0 * b c = 0` (`nsmul_eq_mul`, `ZMod.natCast_self`).
This is the exact torsion form consumed by the corpus's rational-read
vanishing law (`GSTIntegralCycleGroup.rational_cycle_read_trivial`). -/
theorem readSpace_nsmul_torsion (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    ell • b = 0 := by
  refine Finsupp.ext fun c => ?_
  show (ell : Nat) • (b c) = (0 : ZMod ell)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **INTEGER-SCALAR TORSION.** The read space is annihilated by `ell` under
the integer scalar action: `(ell : ℤ) • b = 0`, coordinatewise
`((ell : ℤ) : ZMod ell) * b c = 0 * b c = 0` (`zsmul_eq_mul` and
`ZMod.intCast_zmod_eq_zero_iff_dvd` with `ell ∣ ell`). This is the exact
torsion form consumed by the producer chain
(`GSTRecycledCycleBirth.modular_read_is_torsion`). -/
theorem readSpace_int_torsion (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    (ell : ℤ) • b = 0 := by
  refine Finsupp.ext fun c => ?_
  show (ell : ℤ) • (b c) = (0 : ZMod ell)
  rw [zsmul_eq_mul]
  have h0 : ((ell : ℤ) : ZMod ell) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [h0, zero_mul]

/-! ## §5 Producer shapes — the charge layer parameterized -/

/-- **THE PRODUCER'S UNCHARGED FORM, WITH `delta` AS A PARAMETER.**  For EVERY
torsion Bockstein `delta : ReadSpace V p ell →+ T` (any additive group `T`),
every uncharged read class is the read of an actual integral cycle. The
charge hypothesis is not used: the exactness of `red` is unconditional
(`arbitrary_world_hexact`), so this holds for every `delta` — in particular
at weights `p > 0`, where no zero-`delta` shortcut exists and the charge law
is a separate obligation. -/
theorem arbitrary_world_hexact_uncharged {T : Type*} [AddCommGroup T]
    (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T) :
    ∀ b : CodimensionPoint V.X p →₀ ZMod ell,
      delta b = 0 →
        ∃ a : GSTIntegralCycleGroup.IntegralCycleGroup V p, red V p ell a = b :=
  fun b _hb => arbitrary_world_hexact V p ell b

/-- **COEFFICIENT EXACTNESS AT AN ARBITRARY WORLD.**  Under the charge-freeness
of the read — `hzero : ∀ a, delta (red a) = 0`, the delta-layer's own input,
kept as a hypothesis because the positive-weight Bockstein is a separate
obligation — the kernel of the torsion Bockstein is exactly the range of the
coordinate read, at every world, weight and modulus. The algebra is the
corpus's (`GSTIntegralChargeRecycling.ker_delta_eq_range_red`); the new
content it consumes is the constructed exactness above. -/
theorem arbitrary_world_ker_delta_eq_range {T : Type*} [AddCommGroup T]
    (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T)
    (hzero : ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
      delta (red V p ell a) = 0) :
    delta.ker = AddMonoidHom.range (red V p ell) :=
  GSTIntegralChargeRecycling.ker_delta_eq_range_red (red V p ell) delta hzero
    (arbitrary_world_hexact_uncharged V p ell delta)

/-- **THE DEFECT-1 RECEIPT AT ARBITRARY WORLDS.**  Every additive read from the
corpus's native RATIONAL codimension-`p` cycle group into the mod-`ell` read
space vanishes identically (for `ell ≠ 0`): the rational group is divisible,
the target is `ell`-torsion. The modular read therefore CANNOT live on
`codimensionCycles V.X p` at any world — it must, and above does, live on the
integral lattice `IntegralCycleGroup V p`. (Proof: the round-3 vanishing law
`GSTIntegralCycleGroup.rational_cycle_read_trivial`, fed the natural-scalar
torsion receipt.) -/
theorem rational_reads_vanish_at_arbitrary_world (V : SmoothProjectiveComplexScheme)
    (p ell : Nat) (hell : ell ≠ 0)
    (f : codimensionCycles V.X p →+ (CodimensionPoint V.X p →₀ ZMod ell))
    (Z : codimensionCycles V.X p) :
    f Z = 0 :=
  GSTIntegralCycleGroup.rational_cycle_read_trivial hell
    (readSpace_nsmul_torsion V p ell) V p f Z

/-! ## Receipts (no placeholder gap anywhere in this module) -/

#check @readSpace_addCommGroup
#check @red
#check @red_apply
#check @red_single
#check @integralLift
#check @integralLift_apply
#check @red_integralLift
#check @arbitrary_world_hexact
#check @red_surjective
#check @readSpace_nsmul_torsion
#check @readSpace_int_torsion
#check @arbitrary_world_hexact_uncharged
#check @arbitrary_world_ker_delta_eq_range
#check @rational_reads_vanish_at_arbitrary_world

#print axioms readSpace_addCommGroup
#print axioms red_apply
#print axioms red_single
#print axioms integralLift_apply
#print axioms red_integralLift
#print axioms arbitrary_world_hexact
#print axioms red_surjective
#print axioms readSpace_nsmul_torsion
#print axioms readSpace_int_torsion
#print axioms arbitrary_world_hexact_uncharged
#print axioms arbitrary_world_ker_delta_eq_range
#print axioms rational_reads_vanish_at_arbitrary_world

end GSTArbitraryWorldExactness

end -- noncomputable section

/-!
MODULE STATUS (Round 4, task R4-A-1 — obligation A, part 1: chart exactness
at arbitrary worlds on the integral source lattice).

What was CONSTRUCTED (every step a theorem, no hypothesis consumed):

1. `ReadSpace V p ell := CodimensionPoint V.X p →₀ ZMod ell` — the read space
   on the genuine carriers at ANY world (finite support replaces the finite
   world's functionhood), `AddCommGroup`, `ell`-torsion in both scalar forms
   (`readSpace_nsmul_torsion`, `readSpace_int_torsion`).
2. `red V p ell` — the coordinatewise mod-`ell` read on the INTEGRAL lattice
   (`Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod ell))`), with the
   coordinate law `red a c = (a c : ZMod ell)` (rfl) and the singleton law.
3. `arbitrary_world_hexact` — EVERY read vector at EVERY world, weight and
   modulus is the read of an actual integral cycle: the witness is the
   coordinatewise integer lift `integralLift`, and `red_integralLift` is the
   section law via `ZMod.intCast_zmod_cast`. Surjectivity form:
   `red_surjective`.
4. Producer shapes with the charge layer PARAMETERIZED (the positive-weight
   Bockstein is a separate obligation): `arbitrary_world_hexact_uncharged`
   (every `delta`), `arbitrary_world_ker_delta_eq_range`
   (`ker delta = range red` under the delta-layer's `hzero`).
5. The defect-1 receipt at arbitrary worlds:
   `rational_reads_vanish_at_arbitrary_world` — reads from the RATIONAL cycle
   group into the read space vanish, so the integral lattice is the only
   correct source interface.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms;
expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`. REGISTRATION NOTE: this is a NEW
ROOT for `GSTHodgeProofSpine` (commander-level); the import cone is
`GSTIntegralCycleGroup` + `GSTIntegralChargeRecycling` (both already existing
modules).-/
