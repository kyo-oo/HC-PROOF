import GSTNativeWorldtraceSourceReturn
import GSTHodgeProofSpine
import GSTHodgeOrbitFrontier

/-!
# Native GST Worldtrace orbit landing

This adapter uses the exact unchanged single-fold certificate, its actual
native orbit, and the original owner's finite ternary source return. A
genuine modular orbit frame suffices for the original spanning claim;
neither an invented fold nor a new hypothesis definition is supplied.
-/

noncomputable section

open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTNativeWorldtraceSourceReturn

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-- One actual orbit source per unit digit suffices. The corrections
may have arbitrarily large integral coordinates and need not tend to
zero in the usual topology. -/
theorem cyclic_of_native_worldtrace_unit_orbit
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (hunit : ∀ j : ι, ∃ y ∈ Submodule.span ℚ (Set.range C.hodgeOrbit),
      ∃ d : ι → ℤ, y = b j + (3 : ℚ) • decode b d) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have hs : Function.Surjective U.subtype := by
    apply actual_source_of_unit_digit_sources U.subtype b
    intro j
    obtain ⟨y, hy, d, hd⟩ := hunit j
    exact ⟨⟨y, hy⟩, d, hd⟩
  apply top_unique
  intro x hx
  obtain ⟨u, hu⟩ := hs x
  change (u : ClassicalHodgeFiber V H p) = x at hu
  exact hu ▸ u.property

/-- The old orbit channels already attained by the SAME certificate
are removed first. Only unit digits in the true residual are needed. -/
theorem cyclic_of_native_worldtrace_residual_orbit
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (W : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hW : W ≤ Submodule.span ℚ (Set.range C.hodgeOrbit))
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p ⧸ W))
    (hunit : ∀ j : ι, ∃ y ∈ Submodule.span ℚ (Set.range C.hodgeOrbit),
      ∃ d : ι → ℤ, W.mkQ y = b j + (3 : ℚ) • decode b d) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have hW' : W ≤ LinearMap.range U.subtype := by
    intro x hx
    exact ⟨⟨x, hW hx⟩, rfl⟩
  have hs : Function.Surjective U.subtype := by
    apply actual_source_of_residual_unit_digit_sources U.subtype W hW' b
    intro j
    obtain ⟨y, hy, d, hd⟩ := hunit j
    exact ⟨⟨y, hy⟩, d, hd⟩
  apply top_unique
  intro x hx
  obtain ⟨u, hu⟩ := hs x
  change (u : ClassicalHodgeFiber V H p) = x at hu
  exact hu ▸ u.property

/-- Direct use of finitely many actual iterates of the same word.
No exact equality to chosen Hodge basis vectors is required. -/
theorem cyclic_of_native_worldtrace_iterates
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (hunit : ∀ j : ι, ∃ (k : ℕ) (d : ι → ℤ),
      C.hodgeOrbit k = b j + (3 : ℚ) • decode b d) :
    C.IsKrylovCyclic := by
  apply cyclic_of_native_worldtrace_unit_orbit C b
  intro j
  obtain ⟨k, d, hd⟩ := hunit j
  exact ⟨C.hodgeOrbit k, Submodule.subset_span ⟨k, rfl⟩, d, hd⟩

/-- Same original GST hypothesis, all weights and all X. The source
condition is on actual strict-word orbits, not abstract coordinate
vectors. The finite-digit criterion is sufficient, not a universal
construction of those strict words. -/
theorem GST_of_native_worldtrace_iterates
    (data : HodgeDataFamily)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      ∃ (C : RealizedCorrespondenceKrylovCertificate V (data V) p)
        (n : ℕ) (b : Module.Basis (Fin n) ℚ (ClassicalHodgeFiber V (data V) p)),
      ∀ j : Fin n, ∃ (k : ℕ) (d : Fin n → ℤ),
        C.hodgeOrbit k = b j + (3 : ℚ) • decode b d) :
    GSTHypothesis data := by
  intro V p
  obtain ⟨C, n, b, hC⟩ := h V p
  exact ⟨C, cyclic_of_native_worldtrace_iterates C b hC⟩

#print axioms cyclic_of_native_worldtrace_unit_orbit
#print axioms cyclic_of_native_worldtrace_residual_orbit
#print axioms cyclic_of_native_worldtrace_iterates
#print axioms GST_of_native_worldtrace_iterates

end GSTHodgeProofSpine
