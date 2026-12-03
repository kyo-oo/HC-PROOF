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

end GSTQuadricTruncationTower

end -- noncomputable section
