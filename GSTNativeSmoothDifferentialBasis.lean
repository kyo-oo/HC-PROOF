import GSTNativeConormalUnitPulse
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-! Smooth local coordinate rings have an actual finite differential
basis made of genuine differentials of ring elements. This pays the
basis input in the conormal unit-Jacobian theorem. -/
namespace GSTNativeSmoothDifferentialBasis
open Algebra
universe u
variable {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [Algebra.EssFiniteType K R] [Algebra.FormallySmooth K R]

theorem smooth_local_differential_basis :
    ∃ (n : ℕ) (a : Fin n → R) (b : Module.Basis (Fin n) R (KaehlerDifferential K R)),
      ∀ j, b j = KaehlerDifferential.D K R (a j) := by
  classical
  obtain ⟨ι,a,b,h⟩ := Module.exists_basis_of_span_of_flat (KaehlerDifferential.D K R)
    (KaehlerDifferential.span_range_derivation (R := K) (S := R))
  letI : Finite ι := Module.Finite.finite_basis b
  letI : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,a ∘ e.symm,b.reindex e,?_⟩
  intro j
  simpa using h (e.symm j)

end GSTNativeSmoothDifferentialBasis
