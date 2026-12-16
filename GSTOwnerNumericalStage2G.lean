import GSTOwnerVisibleAlgebraicOrbit
import GSTGeometricRealizationStage2G

/-! The numerical GST fold uses the identical Stage-2G cycle class,
not a new cycle carrier or independent rational Hodge input. -/
noncomputable section
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTOwnerNumericalVisibleFold

namespace GSTOwnerNumericalStage2G

variable {V : SmoothProjectiveComplexScheme}
variable (H : HodgeBigradedBettiData V) (p : ℕ)

abbrev Fiber := rationalHodgeSubspace (H.hodgeBigrading p)

def nativeClass (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p) :
    codimensionCycles V.X p →ₗ[ℚ] Fiber H p :=
  (H.cycleClass p).codRestrict _ hclass

@[simp] theorem nativeClass_val (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    (z : codimensionCycles V.X p) :
    (nativeClass H p hclass z).val = H.cycleClass p z := rfl

/-- The numerical rank of genuine cycles is an alternative sufficient
condition for the exact unchanged Stage-2G conclusion. -/
theorem stage2G_chart_of_numerical_rank
    [FiniteDimensional ℚ (Fiber H p)]
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    {B : Type*} [AddCommGroup B] [Module ℚ B]
    (read : Fiber H p →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (hrank : Module.finrank ℚ (Fiber H p) ≤
      Module.finrank ℚ (Visible (read.comp (nativeClass H p hclass)))) :
    rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p) := by
  have hs := numerical_rank_forces_full_source (nativeClass H p hclass) read hrank
  intro x hx
  obtain ⟨z,hz⟩ := hs ⟨x,hx⟩
  exact ⟨z, congrArg Subtype.val hz⟩

/-- Finite numerical visibility follows from finite Hodge rank; no
separate numerical finite-dimensionality hypothesis is required. -/
instance visibleFiniteDimensional
    [FiniteDimensional ℚ (Fiber H p)]
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    {B : Type*} [AddCommGroup B] [Module ℚ B]
    (read : Fiber H p →ₗ[ℚ] B →ₗ[ℚ] ℚ) :
    FiniteDimensional ℚ (Visible (read.comp (nativeClass H p hclass))) := by
  let inclusion : Visible (read.comp (nativeClass H p hclass)) →ₗ[ℚ] LinearMap.range read :=
    Submodule.inclusion (LinearMap.range_comp_le_range _ _)
  exact FiniteDimensional.of_injective inclusion (Submodule.inclusion_injective _)

/-- A whole Stage-2G family is discharged by chartwise numerical rank
receipts, retaining the original target and canonical class maps. -/
theorem stage2G_of_numerical_rank_receipts
    (hfinite : ∀ p, FiniteDimensional ℚ (Fiber H p))
    (hclass : ∀ p z, H.cycleClass p z ∈ Fiber H p)
    {B : ℕ → Type*} [∀ p, AddCommGroup (B p)] [∀ p, Module ℚ (B p)]
    (read : ∀ p, Fiber H p →ₗ[ℚ] B p →ₗ[ℚ] ℚ)
    (hrank : ∀ p, Module.finrank ℚ (Fiber H p) ≤
      Module.finrank ℚ (Visible ((read p).comp (nativeClass H p (hclass p))))) :
    BigradedBettiHodgeStatement V H := by
  intro p
  letI := hfinite p
  exact stage2G_chart_of_numerical_rank H p (hclass p) (read p) (hrank p)

/-- Universal numerical orbit on the image of the original cycle map's
pairing with arbitrary probe data.  No surjectivity of the class map is
used.  The genuine geometric pairing is an instance of this interface. -/
theorem stage2G_visible_orbit
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    {B : Type*} [AddCommGroup B] [Module ℚ B]
    (read : Fiber H p →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    [FiniteDimensional ℚ (Fiber H p)] :
    ∃ (T : Module.End ℚ (codimensionCycles V.X p)) (seed : codimensionCycles V.X p),
      T ∈ Submodule.span ℚ (Set.range fun zw : codimensionCycles V.X p × B =>
        nativeRankOne (read.comp (nativeClass H p hclass)) zw.1 zw.2) ∧
      Submodule.span ℚ (Set.range fun k : ℕ =>
        signature (read.comp (nativeClass H p hclass)) ((T^k) seed)) = ⊤ :=
  universal_visible_single_fold (read.comp (nativeClass H p hclass))

/-- If the genuine pairing detects the algebraic image (not the whole
Hodge fiber), one native orbit spans the exact algebraic cohomology
sector of the ORIGINAL chart. -/
theorem stage2G_algebraic_sector_orbit
    [FiniteDimensional ℚ (Fiber H p)]
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    {B : Type*} [AddCommGroup B] [Module ℚ B]
    (read : Fiber H p →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (hread : ∀ x ∈ LinearMap.range (nativeClass H p hclass), read x = 0 → x = 0) :
    ∃ (T : Module.End ℚ (codimensionCycles V.X p)) (seed : codimensionCycles V.X p),
      T ∈ Submodule.span ℚ (Set.range fun zw : codimensionCycles V.X p × B =>
        nativeRankOne (read.comp (nativeClass H p hclass)) zw.1 zw.2) ∧
      Submodule.span ℚ (Set.range fun k : ℕ => H.cycleClass p ((T^k) seed)) =
        LinearMap.range (H.cycleClass p) := by
  obtain ⟨T,seed,hT,hspan⟩ :=
    GSTOwnerVisibleAlgebraicOrbit.universal_algebraic_sector_orbit
      (nativeClass H p hclass) read hread
  refine ⟨T,seed,hT,?_⟩
  have h := congrArg (Submodule.map (Fiber H p).subtype) hspan
  rw [Submodule.map_span, ← Set.range_comp, ← LinearMap.range_comp] at h
  exact h

#print axioms stage2G_chart_of_numerical_rank
#print axioms stage2G_of_numerical_rank_receipts
#print axioms stage2G_visible_orbit
#print axioms stage2G_algebraic_sector_orbit

end GSTOwnerNumericalStage2G
