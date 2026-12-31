import GSTNativeActualCechBicomplex
import GSTNativeCechStaircase
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechAugmentedStaircaseAdapter
open GSTNativeActualCechFaces GSTNativeActualCechBicomplex GSTNativeDependentCechLabels
open GSTNativeDependentCechGrade GSTNativeOrderedCechChains
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

theorem aug_step_zero (k:ℕ) (x:C U W 0 k) : step (@labels X L U W k) x.val=0 := by
  classical
  have hx := x.property
  change x.val ∈ grade (@labels X L U W k) 0 at hx
  rw [grade,Finsupp.supported_eq_span_single] at hx
  have hsub : Submodule.span ℚ ((fun i=>Finsupp.single i 1) '' {p:Σ s:survivors U W k,List (labels U W s) | p.2.length=0}) ≤
      LinearMap.ker (step (@labels X L U W k)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s,l⟩,hl,rfl⟩
    have he:l=[] := List.length_eq_zero_iff.mp hl
    subst l
    apply LinearMap.mem_ker.mpr
    simp [step0,bd0]
  exact LinearMap.mem_ker.mp (hsub hx)

theorem aug_surjective (k:ℕ) : Function.Surjective (h U W 0 k) := by
  classical
  intro x
  let choose (s:survivors U W k) : labels U W s :=
    ⟨Classical.choose s.property.1,Classical.choose_spec s.property.1⟩
  obtain ⟨y,hy,he⟩:=grade_step_exact (@labels X L U W k) choose 0 x.val x.property (aug_step_zero U W k x)
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

/-- Actual staircase lift: conditional only on the genuine lower-degree
vertical intersection-exactness, not on representatives agreeing. -/
theorem actual_closed_lift (M:ℕ)
    (v0:∀ r, Function.Surjective (d U W (r+1) 0))
    (vex:∀ r k,k+1 < M→∀ x:C U W (r+1) (k+1),d U W (r+1) k x=0→∃ a:C U W (r+1) (k+2),d U W (r+1) (k+1) a=x)
    (k:ℕ) (hk:k < M) (z:C U W 0 (k+1)) (hz:d U W 0 k z=0) :
    ∃ x:C U W 1 (k+1),h U W 0 (k+1) x=z ∧ d U W 1 k x=0 := by
  apply GSTNativeCechStaircase.lift_closed (fun r k=>C U W (r+1) k)
    (fun r k=>h U W (r+1) k) (fun r k=>d U W (r+1) k)
    (fun r k=>hh U W (r+1) k) (fun r k=>dd U W (r+1) k)
    (fun r k=>hd U W (r+1) k) (fun r k=>hex U W (r+1) k)
    M v0 vex (fun k=>↥(C U W 0 k)) (h U W 0) (d U W 0)
    (aug_surjective U W) (hd U W 0) (hex U W 0) (hh U W 0) k hk z hz

#print axioms aug_surjective
#print axioms actual_closed_lift
end GSTNativeCechAugmentedStaircaseAdapter
