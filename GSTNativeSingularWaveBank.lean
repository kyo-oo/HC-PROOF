import GSTClassicalHodgeProjectivePointTransport

/-! Mixed-grade native trace for DOT's singular bank. The source need
not be smooth. A branch only contributes at its actual image grade.
Division uses the actual nonzero residue weight of a chosen lift.
This file makes no claim about cohomological pushforward. -/

noncomputable section
open CategoryTheory AlgebraicGeometry GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTClassicalHodgePointKernelOperatorLift GSTClassicalHodgeProjectivePointTransport

namespace GSTNativeSingularWaveBank
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (r s : ℕ)

def pointPushforwardPresentationMixed (x : CodimensionPoint X r) :
    FiniteCodimensionPresentation Y s := by
  classical
  exact if h : Order.coheight (f x.1) = s then
    Finsupp.single ⟨f x.1,h⟩ (pointResidueWeight f x.1) else 0

def traceMixed : FiniteCodimensionPresentation X r →ₗ[ℚ]
    FiniteCodimensionPresentation Y s :=
  Finsupp.linearCombination ℚ (pointPushforwardPresentationMixed f r s)

theorem trace_hit (x : CodimensionPoint X r) (y : CodimensionPoint Y s)
    (h : f x.1 = y.1) (a : ℚ) :
    traceMixed f r s (Finsupp.single x a) =
      a • Finsupp.single y (pointResidueWeight f x.1) := by
  classical
  have hy : Order.coheight (f x.1) = s := by rw [h]; exact y.2
  rw [traceMixed,Finsupp.linearCombination_single,pointPushforwardPresentationMixed,
    dif_pos hy,show (⟨f x.1,hy⟩ : CodimensionPoint Y s) = y from Subtype.ext h]

theorem trace_miss (x : CodimensionPoint X r)
    (h : Order.coheight (f x.1) ≠ s) (a : ℚ) :
    traceMixed f r s (Finsupp.single x a) = 0 := by
  classical
  rw [traceMixed,Finsupp.linearCombination_single,pointPushforwardPresentationMixed,
    dif_neg h,smul_zero]

theorem same_grade (φ : FiniteCodimensionPresentation X r) :
    traceMixed f r r φ = pushforwardPresentation f r φ := by
  induction φ using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single x a =>
    rw [pushforwardPresentation_single]
    by_cases h : Order.coheight (f x.1) = r
    · rw [pointPushforwardPresentation_eq_single f r x h]
      exact trace_hit f r r x ⟨f x.1,h⟩ rfl a
    · rw [trace_miss f r r x h,pointPushforwardPresentation_eq_zero f r x h,smul_zero]

def live (y : CodimensionPoint Y s) : Prop :=
  ∃ x : CodimensionPoint X r, f x.1 = y.1 ∧ pointResidueWeight f x.1 ≠ 0

theorem no_false_birth (φ : FiniteCodimensionPresentation X r)
    (y : CodimensionPoint Y s) (hy : ¬ live f r s y) :
    traceMixed f r s φ y = 0 := by
  classical
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,Finsupp.add_apply,ha,hb,add_zero]
  | single x a =>
    by_cases h : Order.coheight (f x.1) = s
    · let z : CodimensionPoint Y s := ⟨f x.1,h⟩
      rw [trace_hit f r s x z rfl a,Finsupp.smul_apply]
      by_cases e : z = y
      · have hz : pointResidueWeight f x.1 = 0 := by
          by_contra hn
          exact hy ⟨x,congrArg Subtype.val e,hn⟩
        simp [hz]
      · rw [Finsupp.single_eq_of_ne (Ne.symm e),smul_zero]
    · rw [trace_miss f r s x h a,Finsupp.zero_apply]

/-- One live branch pays for the whole target point. -/
theorem divide_branch (x : CodimensionPoint X r) (y : CodimensionPoint Y s)
    (h : f x.1 = y.1) (hw : pointResidueWeight f x.1 ≠ 0) :
    traceMixed f r s (Finsupp.single x (pointResidueWeight f x.1)⁻¹) =
      Finsupp.single y 1 := by
  rw [trace_hit f r s x y h,Finsupp.smul_single,smul_eq_mul,inv_mul_cancel₀ hw]

def returnPoint (y : CodimensionPoint Y s) : FiniteCodimensionPresentation X r := by
  classical
  exact if h : live f r s y then
    Finsupp.single h.choose (pointResidueWeight f h.choose.1)⁻¹ else 0

def returnMixed : FiniteCodimensionPresentation Y s →ₗ[ℚ]
    FiniteCodimensionPresentation X r :=
  Finsupp.linearCombination ℚ (returnPoint f r s)

theorem live_read (ψ : FiniteCodimensionPresentation Y s)
    (y : CodimensionPoint Y s) (hy : live f r s y) :
    traceMixed f r s (returnMixed f r s ψ) y = ψ y := by
  classical
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,Finsupp.add_apply,ha,hb,Finsupp.add_apply]
  | single z a =>
    rw [returnMixed,Finsupp.linearCombination_single,map_smul,returnPoint]
    by_cases hz : live f r s z
    · rw [dif_pos hz,divide_branch f r s hz.choose z hz.choose_spec.1 hz.choose_spec.2,
        Finsupp.smul_single,smul_eq_mul,mul_one]
    · have ne : y ≠ z := fun e => hz (e ▸ hy)
      rw [dif_neg hz,map_zero,smul_zero,Finsupp.zero_apply,Finsupp.single_eq_of_ne ne]

theorem exact_support (ψ : FiniteCodimensionPresentation Y s) :
    (∃ φ, traceMixed f r s φ = ψ) ↔ ∀ y ∈ ψ.support, live f r s y := by
  classical
  constructor
  · rintro ⟨φ,rfl⟩ y hy
    by_contra h
    exact (Finsupp.mem_support_iff.mp hy) (no_false_birth f r s φ y h)
  · intro all
    refine ⟨returnMixed f r s ψ,?_⟩
    apply Finsupp.ext
    intro y
    by_cases hy : live f r s y
    · exact live_read f r s ψ y hy
    · rw [no_false_birth f r s _ y hy]
      exact (show ψ y = 0 by
        by_contra h
        exact hy (all y (Finsupp.mem_support_iff.mpr h))).symm

/-- The target may be the original compact world. No compactness or
smoothness assumption is imposed on the branch carrier X. -/
theorem native_exact [CompactSpace Y] (Z : codimensionCycles Y s) :
    (∃ φ, realizeFiniteCodimensionPresentation Y s (traceMixed f r s φ) = Z) ↔
    ∀ y ∈ (presentationOfNativeCycle Y s Z).support, live f r s y := by
  rw [← exact_support]
  constructor
  · rintro ⟨φ,hφ⟩
    refine ⟨φ,?_⟩
    rw [← hφ,presentation_realizeFiniteCodimensionPresentation]
  · rintro ⟨φ,hφ⟩
    exact ⟨φ,by rw [hφ,GSTClassicalHodgePointNormalForm.realize_presentationOfNativeCycle]⟩

theorem divisor_to_codimension_two (x : CodimensionPoint X 1) (y : CodimensionPoint Y 2)
    (h : f x.1 = y.1) :
    realizeFiniteCodimensionPresentation Y 2
      (traceMixed f 1 2 (Finsupp.single x 1)) =
    pointResidueWeight f x.1 • codimensionPointCycle Y 2 y := by
  rw [trace_hit f 1 2 x y h,one_smul,realizeFiniteCodimensionPresentation_single]

/-- Switching branches over the same original address cannot supply
a second direction after the two residue weights are paid. -/
theorem branch_difference (x z : CodimensionPoint X r) (y : CodimensionPoint Y s)
    (hx : f x.1 = y.1) (hz : f z.1 = y.1)
    (wx : pointResidueWeight f x.1 ≠ 0) (wz : pointResidueWeight f z.1 ≠ 0) :
    traceMixed f r s (Finsupp.single x (pointResidueWeight f x.1)⁻¹ -
      Finsupp.single z (pointResidueWeight f z.1)⁻¹) = 0 := by
  rw [map_sub,divide_branch f r s x y hx wx,divide_branch f r s z y hz wz,sub_self]

/-- With compact source, read any native input cycle in its own
grade. Realize the result only after the mixed-grade transport. -/
def nativeMixed [CompactSpace X] :
    codimensionCycles X r →ₗ[ℚ] codimensionCycles Y s :=
  (realizePresentationLinear Y s).comp
    ((traceMixed f r s).comp (presentationOfNativeCycleLinear X r))

theorem native_trace [CompactSpace X]
    (φ : FiniteCodimensionPresentation X r) :
    nativeMixed f r s (realizeFiniteCodimensionPresentation X r φ) =
    realizeFiniteCodimensionPresentation Y s (traceMixed f r s φ) := by
  rw [nativeMixed,LinearMap.comp_apply,LinearMap.comp_apply,
    presentationOfNativeCycleLinear_apply,presentation_realizeFiniteCodimensionPresentation,
    realizePresentationLinear_apply]

theorem native_range [CompactSpace X] [CompactSpace Y] (Z : codimensionCycles Y s) :
    (∃ D, nativeMixed f r s D = Z) ↔
    ∀ y ∈ (presentationOfNativeCycle Y s Z).support, live f r s y := by
  rw [← native_exact f r s Z]
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨presentationOfNativeCycle X r D,rfl⟩
  · rintro ⟨φ,rfl⟩
    exact ⟨_,native_trace f r s φ⟩

#print axioms native_range
#print axioms same_grade
#print axioms native_exact
#print axioms divisor_to_codimension_two
#print axioms branch_difference
end GSTNativeSingularWaveBank
end
