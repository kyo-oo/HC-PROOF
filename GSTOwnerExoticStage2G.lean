import GSTOwnerExoticMixedReceipt
import GSTOwnerExoticPairCollision
import GSTOwnerNumericalStage2G

/-! # Exotic GST gluing on the unchanged original-X cycle-class map

Both the auxiliary and original class maps are the existing genuine
chart maps, not replaceable abstract source oracles. The geometric
supply of an interface certificate is separate from this proof.
-/
noncomputable section
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTOwnerNumericalStage2G GSTOwnerExoticMixedReceipt
namespace GSTOwnerExoticStage2G

variable {V : SmoothProjectiveComplexScheme}

/-- Input certificate only packages the geometric gluing calculation.
It does not contain a target cycle or a Hodge-to-Chow inverse.
The auxiliary native letters and terminal repair are concrete
codimension-cycle-valued maps. -/
structure ChartJet (H : HodgeBigradedBettiData V) (p : ℕ)
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p) where
  aux : SmoothProjectiveComplexScheme
  auxH : HodgeBigradedBettiData aux
  q : ℕ
  auxClass : ∀ z, auxH.cycleClass q z ∈ Fiber auxH q
  tags : ℕ
  reads : ℕ
  width : ℕ
  jetDepth : ℕ
  receiptMatrix : Fin reads → Fin tags → ℚ
  embed : Fin tags → Fiber H p →ₗ[ℚ] Fiber auxH q
  read : Fin reads → Fiber auxH q →ₗ[ℚ] Fiber H p
  nativeRead : Fin reads → codimensionCycles aux.X q →ₗ[ℚ] codimensionCycles V.X p
  repair : Fiber auxH q →ₗ[ℚ] codimensionCycles aux.X q
  terminalRepair : Fiber auxH q →ₗ[ℚ] codimensionCycles aux.X q
  error : Fiber auxH q →ₗ[ℚ] Fiber auxH q
  boundaryWrite : (Fin width → ℚ) →ₗ[ℚ] Fiber auxH q
  boundaryRead : Fiber auxH q →ₗ[ℚ] (Fin width → ℚ)
  nativeSquare : ∀ j a,
    nativeClass H p hclass (nativeRead j a) = read j (nativeClass auxH q auxClass a)
  mixedReturn : ∀ j i x, read j (embed i x) = receiptMatrix j i • x
  gluing : ∀ y, y - error y =
    nativeClass auxH q auxClass (repair y) + boundaryWrite (boundaryRead y)
  terminal : ∀ y, nativeClass auxH q auxClass (terminalRepair y) = (error ^ jetDepth) y
  narrow : width < Module.finrank ℚ (LinearMap.range (receipt receiptMatrix))

/-- The new repair criterion closes the exact unchanged original chart.
No auxiliary source has to be declared algebraic by a new predicate. -/
theorem chart_of_exotic_jet (H : HodgeBigradedBettiData V) (p : ℕ)
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    (G : ChartJet H p hclass) :
    Fiber H p ≤ LinearMap.range (H.cycleClass p) := by
  intro x hx
  have hw : Module.finrank ℚ (Fin G.width → ℚ) <
      Module.finrank ℚ (LinearMap.range (receipt G.receiptMatrix)) := by
    simpa [Module.finrank_pi] using G.narrow
  obtain ⟨c,j,z,_,_,_,hz⟩ := native_source_of_mixed_eventual_jet
    (nativeClass G.auxH G.q G.auxClass) (nativeClass H p hclass)
    G.repair G.terminalRepair G.receiptMatrix G.embed G.read G.nativeRead
    G.nativeSquare G.mixedReturn G.error G.boundaryWrite G.boundaryRead
    G.gluing G.jetDepth G.terminal hw ⟨x,hx⟩
  exact ⟨_,congrArg Subtype.val hz⟩

/-- Genuine all-weight chart closure from the new interface geometry,
with the same Stage-2G definition and same actual cycle carriers. -/
theorem stage2G_of_exotic_jets (H : HodgeBigradedBettiData V)
    (hclass : ∀ p z, H.cycleClass p z ∈ Fiber H p)
    (G : ∀ p, ChartJet H p (hclass p)) :
    BigradedBettiHodgeStatement V H := by
  intro p
  exact chart_of_exotic_jet H p (hclass p) (G p)

/-- A rank-free alternative on the same genuine projective charts.
The two boundary composites are endomorphisms of the auxiliary Hodge
fiber. No numerical width or full-rank receipt is assumed. -/
structure ChartPair (H : HodgeBigradedBettiData V) (p : ℕ)
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p) where
  aux : SmoothProjectiveComplexScheme
  auxH : HodgeBigradedBettiData aux
  q : ℕ
  auxClass : ∀ z, auxH.cycleClass q z ∈ Fiber auxH q
  jetDepth : ℕ
  embed : Fiber H p →ₗ[ℚ] Fiber auxH q
  symmetry : Fiber auxH q →ₗ[ℚ] Fiber auxH q
  read : Fiber auxH q →ₗ[ℚ] Fiber H p
  nativeRead : codimensionCycles aux.X q →ₗ[ℚ] codimensionCycles V.X p
  repair : Fiber auxH q →ₗ[ℚ] codimensionCycles aux.X q
  terminalRepair : Fiber auxH q →ₗ[ℚ] codimensionCycles aux.X q
  error : Fiber auxH q →ₗ[ℚ] Fiber auxH q
  boundary : Fiber auxH q →ₗ[ℚ] Fiber auxH q
  terminalBoundary : Fiber auxH q →ₗ[ℚ] Fiber auxH q
  u : ℚ
  v : ℚ
  distinct : u ≠ v
  nativeSquare : ∀ a,
    nativeClass H p hclass (nativeRead a) = read (nativeClass auxH q auxClass a)
  receiptOne : ∀ x, read (embed x) = u • x
  receiptTwo : ∀ x, read (symmetry (embed x)) = v • x
  gluing : ∀ y, y - error y = nativeClass auxH q auxClass (repair y) + boundary y
  terminal : ∀ y, (error ^ jetDepth) y =
    nativeClass auxH q auxClass (terminalRepair y) + terminalBoundary y
  commuteError : Commute error symmetry
  invisible : ∀ y, boundary (symmetry y) = boundary y
  invisibleTail : ∀ y, terminalBoundary (symmetry y) = terminalBoundary y

/-- Exact original-X source closure by a boundary-invisible fold. -/
theorem chart_of_exotic_pair (H : HodgeBigradedBettiData V) (p : ℕ)
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    (G : ChartPair H p hclass) :
    Fiber H p ≤ LinearMap.range (H.cycleClass p) := by
  have hs := GSTOwnerExoticPairCollision.surjective_of_boundary_invisible_fold
    (nativeClass G.auxH G.q G.auxClass) (nativeClass H p hclass)
    G.repair G.terminalRepair G.embed G.symmetry G.read G.nativeRead
    G.nativeSquare G.u G.v G.distinct G.receiptOne G.receiptTwo
    G.error LinearMap.id G.boundary LinearMap.id G.terminalBoundary
    G.jetDepth G.gluing G.terminal G.commuteError G.invisible G.invisibleTail
  intro x hx
  obtain ⟨z,hz⟩ := hs ⟨x,hx⟩
  exact ⟨z,congrArg Subtype.val hz⟩

/-- Every weight may use a different route, independently: mixed-rank
or rank-free symmetry. The exact Stage-2G target is not altered. -/
theorem stage2G_of_exotic_atlas (H : HodgeBigradedBettiData V)
    (hclass : ∀ p z, H.cycleClass p z ∈ Fiber H p)
    (G : ∀ p, Nonempty (ChartJet H p (hclass p)) ∨
        Nonempty (ChartPair H p (hclass p))) :
    BigradedBettiHodgeStatement V H := by
  intro p
  rcases G p with h | h
  · obtain ⟨J⟩ := h
    exact chart_of_exotic_jet H p (hclass p) J
  · obtain ⟨P⟩ := h
    exact chart_of_exotic_pair H p (hclass p) P

/-- Direct composition with the owner's previously proven visible
native fold. The exotic atlas fills the actual source image, so the
same numerical orbit now spans the entire ORIGINAL Hodge fiber.
This is the weakened native-linear GST law, not a spurious strict
realized-correspondence certificate. -/
theorem full_native_orbit_of_exotic_atlas (H : HodgeBigradedBettiData V)
    (hclass : ∀ p z, H.cycleClass p z ∈ Fiber H p)
    (G : ∀ p, Nonempty (ChartJet H p (hclass p)) ∨
        Nonempty (ChartPair H p (hclass p)))
    (p : ℕ) [FiniteDimensional ℚ (Fiber H p)]
    {B : Type*} [AddCommGroup B] [Module ℚ B]
    (read : Fiber H p →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (hread : ∀ x ∈ LinearMap.range (nativeClass H p (hclass p)), read x = 0 → x = 0) :
    ∃ (T : Module.End ℚ (codimensionCycles V.X p)) (seed : codimensionCycles V.X p),
      T ∈ Submodule.span ℚ (Set.range fun zw : codimensionCycles V.X p × B =>
        GSTOwnerNumericalVisibleFold.nativeRankOne
          (read.comp (nativeClass H p (hclass p))) zw.1 zw.2) ∧
      Submodule.span ℚ (Set.range fun k : ℕ => H.cycleClass p ((T^k) seed)) = Fiber H p := by
  have hc := stage2G_of_exotic_atlas H hclass G p
  have hr : LinearMap.range (H.cycleClass p) ≤ Fiber H p := by
    rintro x ⟨z,rfl⟩
    exact hclass p z
  obtain ⟨T,seed,hT,hspan⟩ := stage2G_algebraic_sector_orbit H p (hclass p) read hread
  exact ⟨T,seed,hT,hspan.trans (le_antisymm hr hc)⟩

#print axioms chart_of_exotic_jet
#print axioms stage2G_of_exotic_jets
#print axioms chart_of_exotic_pair
#print axioms stage2G_of_exotic_atlas
#print axioms full_native_orbit_of_exotic_atlas
end GSTOwnerExoticStage2G
