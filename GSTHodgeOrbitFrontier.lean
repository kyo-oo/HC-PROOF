import GSTHodgeTriangularDischarge

/-! Exact rank-free invariant test for the original GST orbit. This uses
only the existing realized orbit and triangular span mathematics, not
a replacement model or a new geometric assumption. -/

open GSTProjectiveOverC GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- Every invariant channel containing the seed contains the entire orbit. -/
theorem orbit_le_invariant_channel
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (U : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hs : C.seed ∈ U)
    (hstable : ∀ x ∈ U, C.hodgeOperator x ∈ U) :
    Submodule.span ℚ (Set.range C.hodgeOrbit) ≤ U := by
  have horbit : ∀ n : ℕ, C.hodgeOrbit n ∈ U := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact hstable _ ih
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact horbit n

/-- Exact criterion: no proper invariant channel can contain the seed.
The converse uses the actual orbit span as the test channel. -/
theorem cyclic_iff_no_invariant_seed_channel
    (C : RealizedCorrespondenceKrylovCertificate V H p) :
    C.IsKrylovCyclic ↔
      ∀ U : Submodule ℚ (ClassicalHodgeFiber V H p),
        C.seed ∈ U →
        (∀ x ∈ U, C.hodgeOperator x ∈ U) → U = ⊤ := by
  constructor
  · intro hc U hs ht
    apply top_unique
    unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic at hc
    rw [← hc]
    exact orbit_le_invariant_channel C U hs ht
  · intro h
    let O := Submodule.span ℚ (Set.range C.hodgeOrbit)
    have hs : C.seed ∈ O := Submodule.subset_span ⟨0, rfl⟩
    have hmap : O.map C.hodgeOperator ≤ O := by
      change Submodule.map C.hodgeOperator (Submodule.span ℚ (Set.range C.hodgeOrbit)) ≤ O
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨n + 1, rfl⟩
    exact h O hs (fun x hx => hmap (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))

/-- A candidate is rejected immediately if an explicit missing channel lies
outside an invariant containing the seed. No rank bound is required. -/
theorem not_cyclic_of_missing_channel
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (U : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hs : C.seed ∈ U)
    (hstable : ∀ x ∈ U, C.hodgeOperator x ∈ U)
    (a : ClassicalHodgeFiber V H p) (ha : a ∉ U) :
    ¬ C.IsKrylovCyclic := by
  intro hc
  have hU := (cyclic_iff_no_invariant_seed_channel C).mp hc U hs hstable
  exact ha (hU.symm ▸ Submodule.mem_top)

#print axioms orbit_le_invariant_channel
#print axioms cyclic_iff_no_invariant_seed_channel
#print axioms not_cyclic_of_missing_channel

end GSTHodgeProofSpine
