import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTFiniteLinePointAlgebra
import GSTClassicalHodgeCodimensionPointTower

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-LATTICE — THE RULING LATTICE FACT (the coheight of both ruling points)

THE TARGET: `quadricRulingLattice (m : ℕ) [NeZero m] : GSTQuadricSeeds.QuadricRulingLattice m`
— the discharge of the single isolated hypothesis of the seeds file
(`GSTQuadricSeeds.lean:428`): `Order.coheight (quadricRulingPointA m) = m` and
`Order.coheight (quadricRulingPointB m) = m`.

THE ROUTE (the side-retraction route — the cone is bypassed): the retraction
`quadSideRetraction` (`GSTQuadricSeeds.lean:220`) is a surjection of the quadric
quotient onto the side polynomial ring with kernel exactly the side (ruling)
ideal (`ker_quadSideProj`, `GSTQuadricSeeds.lean:185`; `quadIdeal_le_ker_quadSideProj`,
:205).  Primes of the quadric quotient above the ruling ideal therefore
correspond to primes of the side ring `ℂ[X₀,…,X_m]` (preimages under a
surjection are prime; images of primes under a surjection are prime).

* THE LOWER BOUND: the explicit chain `(0) ⊂ (X_{i₁}) ⊂ … ⊂ (X_{i₁},…,X_{i_k})`
  in the side ring — each step is prime (the quotient is a polynomial ring over
  a field, a domain), each preimage stays strictly below the irrelevant ideal
  (each misses a head variable), transported through the retraction.
* THE UPPER BOUND: every strict chain above the ruling ideal transports to a
  strict chain of primes in `ℂ[X₀,…,X_m]` strictly below the maximal variable
  ideal — the corpus dimension engine
  (`GSTClassicalHodgeCodimensionPointTower.lean`) and the finite-line
  coheight patterns (`Order.coheight_eq_of_strictMono`,
  `lineGenericPoint_coheight`) are the templates.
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

namespace GSTQuadricRulingLattice

end GSTQuadricRulingLattice

end -- noncomputable section
