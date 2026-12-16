import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTFiniteLinePointAlgebra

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
  (the finite-line coheight patterns (`Order.coheight_eq_of_strictMono`,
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

/-! ## §1 The retraction kernel and the comap primes (the pure ring bricks) -/

/-- **THE RETRACTION'S KERNEL IS THE RULING IDEAL A** — the membership
characterization of the side ideal (`mem_quadSideIdeal_iff`,
`GSTQuadricSeeds.lean:236`) IS the kernel identification: vanishing under the
side retraction is exactly membership in the ruling ideal. -/
theorem quadSideRetraction_ker (m : ℕ) :
    RingHom.ker (quadSideRetraction m (quadSideA m)
      (quadSideA_isotropic m)).toRingHom = quadricRulingIdealA m := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    exact (mem_quadSideIdeal_iff m (quadSideA m)
      (quadSideA_isotropic m) x).mpr hx
  · intro x hx
    rw [RingHom.mem_ker]
    exact (mem_quadSideIdeal_iff m (quadSideA m)
      (quadSideA_isotropic m) x).mp hx

/-- **THE COMAP OF A SIDE PRIME IS PRIME** — the first brick of the chain
war: the preimage of a prime ideal of the head polynomial ring under the side
retraction is a prime of the quadric quotient (the membership route: the
comap membership is the retraction membership, `Ideal.mem_comap`, and the
retraction is a ring homomorphism — pure algebra, no scheme input). -/
theorem quadComap_isPrime (m : ℕ) {q : Ideal
      (MvPolynomial {k : Fin (2 * m + 2) // quadSideA m k} ℂ)}
    (hq : q.IsPrime) :
    (Ideal.comap (quadSideRetraction m (quadSideA m)
      (quadSideA_isotropic m)).toRingHom q).IsPrime := by
  constructor
  · intro htop
    have hone' : (1 : quadQuotient m) ∈
        Ideal.comap (quadSideRetraction m (quadSideA m)
          (quadSideA_isotropic m)).toRingHom q := by
      rw [htop]
      simp
    rw [Ideal.mem_comap, map_one] at hone'
    have hqtop : q = ⊤ := by
      refine le_antisymm le_top (fun y _ => ?_)
      have hy : y * (1 : MvPolynomial
          {k : Fin (2 * m + 2) // quadSideA m k} ℂ) ∈ q :=
        Ideal.mul_mem_left q y hone'
      rwa [mul_one] at hy
    exact hq.1 hqtop
  · intro x y hxy
    rw [Ideal.mem_comap, map_mul] at hxy
    rcases hq.2 hxy with h | h
    · exact Or.inl (by rw [Ideal.mem_comap]; exact h)
    · exact Or.inr (by rw [Ideal.mem_comap]; exact h)

/-- **THE COMAP CONTAINS THE RULING IDEAL** — the comap of ANY side ideal
contains the retraction's kernel, which IS the ruling ideal (the ker-rewrite
route: membership in the ruling ideal IS vanishing under the retraction). -/
theorem quadComap_le_of_ruling (m : ℕ) (q : Ideal
      (MvPolynomial {k : Fin (2 * m + 2) // quadSideA m k} ℂ)) :
    quadricRulingIdealA m ≤ Ideal.comap (quadSideRetraction m (quadSideA m)
      (quadSideA_isotropic m)).toRingHom q := by
  intro x hx
  have hxker : x ∈ RingHom.ker (quadSideRetraction m (quadSideA m)
      (quadSideA_isotropic m)).toRingHom := by
    rw [quadSideRetraction_ker m]
    exact hx
  have hzero : (quadSideRetraction m (quadSideA m)
      (quadSideA_isotropic m)).toRingHom x = 0 :=
    RingHom.mem_ker.mp hxker
  rw [Ideal.mem_comap, hzero]
  simp


#check quadSideRetraction_ker
#check quadComap_isPrime
#check quadComap_le_of_ruling
#check @Ideal.IsPrime.mem_or_mem
#check @Ideal.mul_mem_left

end GSTQuadricRulingLattice

end -- noncomputable section
