import GSTNativeActualCapHomology
import Mathlib.LinearAlgebra.Isomorphisms

/-! Genuine bilinear cap operation on actual rational singular classes.
Both quotient descents are paid by the native chain differential;
nothing here asserts nondegeneracy or an algebraic source. -/
noncomputable section
namespace GSTNativeActualCapPairing
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeActualCapPort
open GSTNativeActualCapDifferential GSTNativeActualCapCycleMap
open GSTNativeActualCapCochainDescent GSTNativeActualCapHomology
open scoped BigOperators

theorem capGen_smul_cochain (X:TopCat) (n k r:ℕ) (h:k+r≤n)
    (q:ℚ) (β:(singularChainsOf X).X r→ₗ[ℚ]ℚ) (z:(singularChainsOf X).X n) :
    capGen X n k r h (q • β) z = q • capGen X n k r h β z := by
  obtain ⟨a,ha⟩:=chain_expansion X n z
  rw [ha]
  simp only [map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [capGen_basis,capGen_basis,LinearMap.smul_apply,smul_eq_mul,mul_smul,smul_comm (a s) q]

theorem capHomology_add (X:TopCat) (k r:ℕ) (β γ:cocycles X r) :
    capHomology X k r (β+γ)=capHomology X k r β+capHomology X k r γ := by
  apply LinearMap.ext
  intro u
  obtain ⟨z,rfl⟩ := (boundCycles X (k+r)).mkQ_surjective u
  rw [LinearMap.add_apply,capHomology_mk,capHomology_mk,capHomology_mk,←map_add]
  congr 1
  apply Subtype.ext
  change capGen X (k+r) k r le_rfl (cochainRead X r (β+γ)) z.val =
    capGen X (k+r) k r le_rfl (cochainRead X r β) z.val +
    capGen X (k+r) k r le_rfl (cochainRead X r γ) z.val
  rw [map_add,capGen_add_cochain]

theorem capHomology_smul (X:TopCat) (k r:ℕ) (q:ℚ) (β:cocycles X r) :
    capHomology X k r (q • β)=q • capHomology X k r β := by
  apply LinearMap.ext
  intro u
  obtain ⟨z,rfl⟩ := (boundCycles X (k+r)).mkQ_surjective u
  rw [LinearMap.smul_apply,capHomology_mk,capHomology_mk,←map_smul]
  congr 1
  apply Subtype.ext
  change capGen X (k+r) k r le_rfl (cochainRead X r (q • β)) z.val =
    q • capGen X (k+r) k r le_rfl (cochainRead X r β) z.val
  rw [map_smul,capGen_smul_cochain]

theorem capHomology_eq_of_class (X:TopCat) (k r:ℕ) (β γ:cocycles X r)
    (h:classOfCocycle X r β=classOfCocycle X r γ) :
    capHomology X k r β=capHomology X k r γ := by
  apply LinearMap.ext
  intro u
  obtain ⟨z,rfl⟩ := (boundCycles X (k+r)).mkQ_surjective u
  rw [capHomology_mk,capHomology_mk]
  apply (Submodule.Quotient.eq _).mpr
  apply (boundCycles_iff X k _).mpr
  change
    capGen X (k+r) k r le_rfl (cochainRead X r β) z.val -
      capGen X (k+r) k r le_rfl (cochainRead X r γ) z.val ∈
      LinearMap.range ((singularChainsOf X).d (k+1) k).hom
  cases r with
  | zero =>
    rw [equal_class_zero_degree X β γ h,sub_self]
    exact (LinearMap.range _).zero_mem
  | succ s =>
    have hz : (singularChainsOf X).d (k+s+1) (k+s) z.val=0 := by
      have hh:=z.property
      change (singularChainsOf X).d (k+s+1) ((ComplexShape.up ℕ).prev (k+s+1)) z.val=0 at hh
      rw [CochainComplex.prev_nat_succ] at hh
      exact hh
    rw [capGen_eq_capPort,capGen_eq_capPort]
    exact equal_class_cap_mod_boundary X k s β γ h z.val hz

def capByCocycle (X:TopCat) (k r:ℕ) :
    cocycles X r→ₗ[ℚ](actualHomology X (k+r)→ₗ[ℚ]actualHomology X k) where
  toFun := capHomology X k r
  map_add' := capHomology_add X k r
  map_smul' := capHomology_smul X k r

theorem capByCocycle_kills_class_kernel (X:TopCat) (k r:ℕ) :
    LinearMap.ker (classOfCocycle X r)≤LinearMap.ker (capByCocycle X k r) := by
  intro β hβ
  have h : classOfCocycle X r β=classOfCocycle X r 0 := by
    rw [map_zero]
    exact hβ
  have hh:=capHomology_eq_of_class X k r β 0 h
  change capByCocycle X k r β=0
  change capByCocycle X k r β=capByCocycle X k r 0 at hh
  rw [hh,map_zero]

/-- Actual singular cohomology acts on actual singular homology through
the proved cap transport. -/
def actualCapPairing (X:TopCat) (k r:ℕ) :
    singularCohomologyOf X r→ₗ[ℚ](actualHomology X (k+r)→ₗ[ℚ]actualHomology X k) :=
  ((LinearMap.ker (classOfCocycle X r)).liftQ (capByCocycle X k r)
    (capByCocycle_kills_class_kernel X k r)).comp
    ((classOfCocycle X r).quotKerEquivOfSurjective (classOfCocycle_surj X r)).symm.toLinearMap

theorem actualCapPairing_of_cocycle (X:TopCat) (k r:ℕ) (β:cocycles X r) :
    actualCapPairing X k r (classOfCocycle X r β)=capHomology X k r β := by
  change ((LinearMap.ker (classOfCocycle X r)).liftQ (capByCocycle X k r)
    (capByCocycle_kills_class_kernel X k r))
    (((classOfCocycle X r).quotKerEquivOfSurjective (classOfCocycle_surj X r)).symm
      (classOfCocycle X r β))=_
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

#print axioms capHomology_eq_of_class
#print axioms actualCapPairing
#print axioms actualCapPairing_of_cocycle
end GSTNativeActualCapPairing
