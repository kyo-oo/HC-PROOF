import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTHyperbolicPrimality
import GSTQuadricRulingLattice
import GSTFiniteLinePointAlgebra

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-TOWER — THE SUB-QUADRIC TRUNCATION TOWER AND THE Z-FAMILY

THE TARGETS (the gates `(Z : ∀ p, codimensionCycles (quadricWorld m).X p)` and
`(hZne : ∀ p ≤ 2m, p ≠ m → Z p ≠ 0)` of `quadric_world_hodge_closure`,
`GSTQuadricHodgeData.lean:979-980`):

* the truncation tower: for each `p ≤ 2m`, the codimension-`p` sub-quadric —
  the closed subscheme of `quadricWorld m` cutting the last `p` variables —
  whose homogeneous ideal is prime because the truncated form on the surviving
  variables is still the split hyperbolic form (the restriction of a hyperbolic
  form to a head-tail pair set is hyperbolic — the coefficient bookkeeping of
  `GSTHyperbolicPrimality.lean` §0-§3 is the keystone), so its generic point is
  a genuine `CodimensionPoint (quadricScheme m) p`;
* `quadricZ (m : ℕ) [NeZero m] (p : ℕ) : codimensionCycles (quadricWorld m).X p`
  — the unit cycle at the truncation point
  (`codimensionPointCycle`, the green `codimensionPointCycle_ne_zero` receipt of
  `GSTFiniteLinePointAlgebra.lean:1401-1408`);
* `quadricZ_ne_zero (p ≤ 2m) (p ≠ m) : quadricZ m p ≠ 0` — nonvanishing.

THE LATTICE INPUT: the coheight of each truncation point is `p` (the same
side-retraction route as the ruling lattice; for the middle-free weights the
truncation point is the generic point of a codimension-`p` sub-quadric).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTGeometricRealizationStage2D
open GSTClassicalHodgePointKernelOperatorLift
open MvPolynomial


namespace GSTQuadricTruncationTower

/-! ## §1 The linear family (the isotropic kept sets of the head side) -/

/-- **THE LINEAR KEPT FAMILY** — at codimension `p ≤ m`: the first `p+1`
variables kept (a subset of the head side, hence isotropic).  The ruling
side A is the top case `p = m` (`rfl`). -/
def quadLinearKept (m : ℕ) (p : ℕ) : Fin (2 * m + 2) → Prop :=
  fun i => (i : ℕ) < p + 1

instance (m : ℕ) (p : ℕ) : DecidablePred (quadLinearKept m p) :=
  fun _ => Nat.decLt _ _

/-- **THE RULING SIDE IS THE TOP OF THE LINEAR FAMILY** (definitional). -/
theorem quadLinearKept_top (m : ℕ) : quadLinearKept m m = quadSideA m := rfl

/-- **THE LINEAR FAMILY IS ISOTROPIC** — no pair `(i, 2m+1-i)` lies entirely
in the first `p+1` variables when `p ≤ m`: the partner `2m+1-i` of a kept
variable is `> 2m-p ≥ m ≥ p`, outside the family. -/
theorem quadLinearKept_isotropic (m : ℕ) {p : ℕ} (hp : p ≤ m) :
    QuadSideIsotropic m (quadLinearKept m p) := by
  intro i hcontra
  have h1 : ((i : ℕ) < p + 1) := hcontra.1
  have h2 : ((2 * m + 1 - (i : ℕ)) < p + 1) := hcontra.2
  have hiv : (i : ℕ) < m + 1 := i.isLt
  omega

/-- **THE LINEAR POINT** — the Proj point of the linear family's side ideal
(the generic point of the linear `p`-space `L_p ⊂ L_A ⊂ Q_{2m}`). -/
noncomputable def quadLinearPoint (m : ℕ) (p : ℕ) (hp : p ≤ m) :
    quadricScheme m :=
  quadSidePoint m (quadLinearKept m p) (quadLinearKept_isotropic m hp)
    ⟨0, by omega⟩ (by
      show (0 : ℕ) < p + 1
      omega)

/-! ## §2 The linear lattice gate and the Z-family at the low weights -/

/-- **THE LINEAR LATTICE GATE** — the coheight of every linear point is its
codimension `p` (the same chain battle as the ruling lattice — the ruling is
the `p = m` case; the upper bound is the isolated gate, the lower bound is
the explicit comap chain of the ruling-lattice route). -/
def QuadricLinearLattice (m : ℕ) : Prop :=
  ∀ p : ℕ, ∀ hp : p ≤ m,
    Order.coheight (quadLinearPoint m p hp) = p

/-- **THE LINEAR-SPACE CYCLE** — at every low weight `p ≤ m`: the unit cycle
at the linear point, a genuine codimension-`p` cycle from the lattice gate
(the seeds' `quadricRulingSeedA` pattern, `GSTQuadricSeeds.lean:457-461`). -/
noncomputable def quadricZLinear (m : ℕ)
    (Q : QuadricLinearLattice m) {p : ℕ} (hp : p ≤ m) :
    codimensionCycles (quadricWorld m).X p :=
  codimensionPointCycle (quadricWorld m).X p
    ⟨quadLinearPoint m p hp, Q p hp⟩

/-- **THE LINEAR-SPACE CYCLES DO NOT VANISH** (the green
`codimensionPointCycle_ne_zero` receipt, `GSTFiniteLinePointAlgebra.lean:1401-1408`,
consumed at the seeds' :484-492). -/
theorem quadricZLinear_ne_zero (m : ℕ)
    (Q : QuadricLinearLattice m) {p : ℕ} (hp : p ≤ m) :
    quadricZLinear m Q hp ≠ 0 :=
  GSTFiniteLinePointAlgebra.codimensionPointCycle_ne_zero
    (⟨quadLinearPoint m p hp, Q p hp⟩ : CodimensionPoint (quadricWorld m).X p)

/-! ## Receipts -/

#check quadLinearKept
#check quadLinearKept_top
#check quadLinearKept_isotropic
#check quadLinearPoint
#check QuadricLinearLattice
#check quadricZLinear
#check quadricZLinear_ne_zero
#check quadSidePoint
#check quadSideIdeal_isPrime

end GSTQuadricTruncationTower


end -- noncomputable section
