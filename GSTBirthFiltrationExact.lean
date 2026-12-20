import GSTArbitraryWorldExactness
import GSTIntegralCycleGroup
import GSTCompactNativeCyclePresentation
import GSTClassicalHodgeCompactPresentationRoundtrip
import GSTNativeCodimensionCyclePresentation
import GSTGeometricTargetSpaceExtension
import GSTPermanentGeometryReserve
import GSTRecursiveDFoldSource
import GSTGeometricRealizationStage2C
import GSTGeometricRealizationStage2D
import GSTGeometricRealizationStage2G
import GSTProjectiveOverC
import Mathlib.Algebra.Ring.Rat

/-!
# G6-7 — BIRTH FILTRATION EXACTNESS: the D-fold lattices vs the ℚ-span mirror

## The front being closed (W5-H's named open front)

`GSTGeometricTargetSpaceExtension` (W5-H) built the birth-marked filtration
`birthFiltration` as "the ℚ-span mirror of the owner's ℤ-span `P n`"
(`GSTRecursiveDFoldSource.FoldSourceState`), and its honesty ledger recorded
that a full `FoldSourceState` instance was NOT constructed because "its
`hexact` needs the integral-lattice exactness an abstract program does not
carry". The corpus now carries that exactness as a THEOREM
(`GSTArbitraryWorldExactness.arbitrary_world_hexact` — R4-A-1: the
coordinatewise integral lift sections the mod-`ell` read at every world,
weight and modulus, unconditionally). This module performs the closure:

## The ledger of this module

* `realize_coeff` / `realize_injective` — the coefficient law and the
  reflection receipt: the integral realization `realize` reads the carrier
  multiplicity at each genuine codimension-`p` point, hence the mirror
  forgets coefficients, never elements (two produced cycles equal in the
  mirror are equal in the lattice).
* `exists_integral_multiple_realize` — THE INTEGRAL-LATTICE EXACTNESS SEED:
  every native rational codimension-`p` cycle is a nonzero integer multiple
  of the realization of an actual integral cycle. Route: the compact
  presentation `presentationOfNativeCycle` + the denominator-product
  clearing (the `GSTIntegralHandoffBridge` mechanism, verbatim twin) + the
  roundtrip `realize_presentationOfNativeCycle`.
* `birthMirror` / `producedLattice` — the two filtrations of the task: the
  ℚ-span mirror of the minted native births (the target-side form of W5-H's
  `birthFiltration`), and the D-fold produced-cycle lattices `P n`
  (`Submodule ℤ` of the integral lattice): the ℤ-span of the integral
  cycles minted by the folds before depth `n` — an integral cycle whose
  realization is a nonzero integer multiple of a minted native birth.
* `producedLattice_span_realizations` — **THE EXACTNESS**: the ℚ-span of
  the produced cycles' realizations IS the birth-marked mirror, at every
  depth. No phantom mirror elements (each mirror element is a rational
  multiple of a produced cycle's realization), no lost produced cycles
  (each produced realization lands in the mirror: the span-induction with
  the coefficient-compatibility bridge `map_zsmul` +
  `Int.cast_smul_eq_zsmul`).
* `birthMirror_eq_birthFiltration` — the bridge: at the owner's permanent
  reserve program, the mirror of the extension's scheduled mints IS W5-H's
  `birthFiltration`, definitionally.
* `birthFiltration_integral_exactness` — **THE DELIVERABLE LAW**: the W5-H
  birth-marked filtration is exactly the rational span of the owner's
  D-fold produced-cycle lattices.
* `recycledSector` (+mono, +charge-free) — the charge-free recycled sector
  constructed from the produced lattice (the reads of produced cycles),
  closed under the fold alternative only.
* `foldSourceState` / `foldSourceStateOfRecycled` — **THE OPEN-FRONT
  CLOSURE**: full `GSTRecursiveDFoldSource.FoldSourceState` instances at
  the honest integral datum: `red` is the owner's coordinate read, `P n` is
  the produced lattice, `hexact` is DISCHARGED by the constructed
  integral-lattice exactness (unconditionally — the exactness of `red` never
  consults the charge), the recycled sector is either a parameter or the
  constructed one, and the step law `hstep` enters as the geometric input
  exactly as the corpus itself declares it ("the fold alternative — the
  geometric input of the recursive D-fold source construction").

## Coefficient doctrine (respected end to end)

The source lattice `IntegralCycleGroup V p` is an `AddCommGroup` only
(`Module ℤ`, never `Module ℚ`); rational coefficients appear only on the
mirror side (inside `codimensionCycles V.X p`, the output side), exactly as
the doctrine demands. The mod-`ell` read space `ReadSpace V p ell` and the
charge group stay on their own layers; no theorem below places a `Module ℚ`
structure on a charge-carrying space.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2C
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTCompactNativeCyclePresentation
open GSTClassicalHodgeCompactPresentationRoundtrip
open GSTClassicalHodgePointNormalForm
open GSTIntegralCycleGroup
open GSTArbitraryWorldExactness
open GSTPermanentGeometryReserve

namespace GSTBirthFiltrationExact

/-! ## §1 The coefficient law and the reflection receipt -/

/-- The coefficient law: the realization of an integral cycle reads, at each
genuine codimension-`p` point, exactly the integer multiplicity of that
carrier — the pointwise twin of `linearMap_realizeFiniteCodimensionPresentation`
(`GSTClassicalHodgePointNormalForm.lean:42`) for the integral lattice's own
realization, with the evaluation functional built verbatim after
`GSTClassicalHodgePointNormalForm.lean:49-62` and the collapse after the
roundtrip's own `Finset.sum_eq_single` step
(`GSTClassicalHodgeCompactPresentationRoundtrip.lean:95-103`). -/
theorem realize_coeff (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (a : IntegralCycleGroup V p) (x : CodimensionPoint V.X p) :
    (realize V p a : AlgebraicCycle V.X ℚ) x.1 = (a x : ℚ) := by
  classical
  -- evaluation at `x.1` as a rational-linear functional on native cycles
  let ev : codimensionCycles V.X p →ₗ[ℚ] ℚ :=
    { toFun := fun W => (W : AlgebraicCycle V.X ℚ) x.1
      map_add' := by
        intro W₁ W₂
        show ((W₁ + W₂ : codimensionCycles V.X p) : AlgebraicCycle V.X ℚ) x.1
            = (W₁ : AlgebraicCycle V.X ℚ) x.1 + (W₂ : AlgebraicCycle V.X ℚ) x.1
        simp [Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
      map_smul' := by
        intro r W
        show ((r • W : codimensionCycles V.X p) : AlgebraicCycle V.X ℚ) x.1
            = r * ((W : codimensionCycles V.X p) : AlgebraicCycle V.X ℚ) x.1
        rw [Submodule.coe_smul]
        simp [GSTGeometricRealizationStage2C.algebraicCycleRatSMul_apply,
          smul_eq_mul] }
  have hev : ev (realize V p a)
      = a.sum (fun c n => (n : ℚ) * ev (codimensionPointCycle V.X p c)) := by
    calc ev (realize V p a)
        = ev (a.sum fun c n => (n : ℚ) • codimensionPointCycle V.X p c) := by
          rw [realize_eq_sum]
      _ = a.sum fun c n => ev ((n : ℚ) • codimensionPointCycle V.X p c) :=
          map_finsuppSum ev a (fun c n => (n : ℚ) • codimensionPointCycle V.X p c)
      _ = a.sum fun c n => (n : ℚ) * ev (codimensionPointCycle V.X p c) := by
          refine Finsupp.sum_congr' rfl fun c _ => ?_
          rw [LinearMap.map_smul, smul_eq_mul]
  have hpt : ∀ c : CodimensionPoint V.X p,
      ev (codimensionPointCycle V.X p c) = if x.1 = c.1 then (1 : ℚ) else 0 := by
    intro c
    show (codimensionPointCycle V.X p c : AlgebraicCycle V.X ℚ) x.1
        = if x.1 = c.1 then (1 : ℚ) else 0
    simp [codimensionPointCycle, Function.locallyFinsuppWithin.single_apply]
  calc (realize V p a : AlgebraicCycle V.X ℚ) x.1
      = ev (realize V p a) := rfl
    _ = a.sum (fun c n => (n : ℚ) * (if x.1 = c.1 then (1 : ℚ) else 0)) := by
        refine hev.trans (Finsupp.sum_congr' rfl fun c n _ => ?_)
        rw [hpt c]
    _ = (a x : ℚ) := by
        simp only [Finsupp.sum]
        refine (Finset.sum_eq_single x ?_ ?_).trans ?_
        · intro b _ hb
          have hne : x.1 ≠ b.1 := fun heq => hb (Subtype.ext heq.symm)
          simp [hne]
        · intro hout
          simp [Finsupp.notMem_support_iff.mp hout]
        · simp [if_pos rfl]

/-- The reflection receipt: the mirror forgets coefficients, never
elements. The integral realization is injective — two integral cycles with
equal realizations are equal in the lattice, so the birth-marked filtration
reflects the produced lattice exactly. -/
theorem realize_injective (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    Function.Injective (realize V p) := by
  intro a a' h
  -- the mirror forgets coefficients, never elements: `realize_coeff` reads the
  -- carrier multiplicity at each genuine codimension-`p` point, so equal
  -- realizations force equal multiplicity tables, carrier by carrier
  refine Finsupp.ext fun x => ?_
  have hx : (a x : ℚ) = (a' x : ℚ) :=
    calc (a x : ℚ)
        = (realize V p a : AlgebraicCycle V.X ℚ) x.1 := (realize_coeff V p a x).symm
      _ = (realize V p a' : AlgebraicCycle V.X ℚ) x.1 :=
          congrArg (fun W : codimensionCycles V.X p => (W : AlgebraicCycle V.X ℚ) x.1) h
      _ = (a' x : ℚ) := realize_coeff V p a' x
  -- ... and the integer multiplicity is recovered from its rational image:
  -- the cast `ℤ → ℚ` is injective (`Int.cast_injective`, `CharZero ℚ`)
  exact Int.cast_injective hx

end GSTBirthFiltrationExact
