import GSTSLocalChart

/-! Prime and incidence payments on the original scheme.
Incidence counts a component once at a probe. It is a support measurement,
without an intersection multiplicity convention. -/
noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTPermanentGeometryReserve GSTNativeCodimensionCyclePresentation
open GSTCompactNativeCyclePresentation GSTClassicalHodgePointKernelOperatorLift

namespace GSTPermanentDivision.S

variable (k : Chart) {I J : Type*}
  (Z : I → CodimensionPoint k.1.X k.2) (q : J → k.1.X)

/-- Each column records one actual prime and the probes on its closure. -/
def column (x : CodimensionPoint k.1.X k.2) : (I → ℚ) × (J → ℚ) := by
  classical
  exact (fun i => if x = Z i then 1 else 0, fun j => if x.val ⤳ q j then 1 else 0)

def incidence : codimensionCycles k.1.X k.2 →ₗ[ℚ] ((I → ℚ) × (J → ℚ)) := by
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  exact (Finsupp.linearCombination ℚ (column k Z q)).comp
    (presentationOfNativeCycleLinear k.1.X k.2)

theorem incidence_prime (x : CodimensionPoint k.1.X k.2) :
    incidence k Z q (codimensionPointCycle k.1.X k.2 x) = column k Z q x := by
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  have h := presentation_realizeFiniteCodimensionPresentation k.1.X k.2
    (Finsupp.single x (1 : ℚ))
  rw [realizeFiniteCodimensionPresentation_single,one_smul] at h
  simp only [incidence,LinearMap.comp_apply,presentationOfNativeCycleLinear_apply,
    h,Finsupp.linearCombination_single,one_smul]

section Block
variable {A G K : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup G] [Module ℚ G] [AddCommGroup K] [Module ℚ K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Pay all prime rows first. Recompute the point debt on the resulting
cycle before using the second bank. No assumption on the point rows of D. -/
theorem block_payment
    (F : A →ₗ[ℚ] G) (R : A →ₗ[ℚ] ((I → ℚ) × (J → ℚ)))
    (D : I → A) (E : J → A)
    (d0 : ∀ i, F (D i) = 0) (e0 : ∀ j, F (E j) = 0)
    (dr : ∀ i l, (R (D i)).1 l = if i = l then 1 else 0)
    (er : ∀ j, (R (E j)).1 = 0)
    (et : ∀ j l, (R (E j)).2 l = if j = l then 1 else 0)
    (u : (I → ℚ) × (J → ℚ)) :
    ∃ b : A, F b = 0 ∧ R b = u := by
  let a := ∑ i, u.1 i • D i
  let w := u.2 - (R a).2
  let b := ∑ j, w j • E j
  have ha : (R a).1 = u.1 := by
    funext i
    simp only [a,map_sum,map_smul,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,
      Pi.smul_apply,dr,smul_eq_mul]
    simp [mul_ite]
  have hb : (R b).1 = 0 := by
    simp only [b,map_sum,map_smul,Prod.fst_sum,Prod.smul_fst,er,smul_zero,Finset.sum_const_zero]
  have ht : (R b).2 = w := by
    funext j
    simp only [b,map_sum,map_smul,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,
      Pi.smul_apply,et,smul_eq_mul]
    simp [mul_ite]
  refine ⟨a+b,?_,?_⟩
  · simp [a,b,map_sum,d0,e0]
  · rw [map_add]
    apply Prod.ext
    · change (R a).1 + (R b).1 = u.1
      rw [ha,hb,add_zero]
    · change (R a).2 + (R b).2 = u.2
      rw [ht]
      change (R a).2 + (u.2 - (R a).2) = u.2
      rw [add_comm,sub_add_cancel]

end Block

/-- DOT's mixed physical read on the original chart. The only remaining
debt is the class term modulo the image of the measurement M. -/
theorem incidence_payment [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (H : HodgeBigradedBettiData k.1)
    {K : Type*} [AddCommGroup K] [Module ℚ K]
    (B : PermanentSigma →ₗ[ℚ] K)
    (M : ((I → ℚ) × (J → ℚ)) →ₗ[ℚ] K)
    (L : RationalSingularCohomology H.analytification (2*k.2) →ₗ[ℚ] K)
    (measure : ∀ a, B (encode k a) = M (incidence k Z q a) + L (H.cycleClass k.2 a))
    (D : I → codimensionCycles k.1.X k.2) (E : J → codimensionCycles k.1.X k.2)
    (d0 : ∀ i, H.cycleClass k.2 (D i) = 0)
    (e0 : ∀ j, H.cycleClass k.2 (E j) = 0)
    (dr : ∀ i l, (incidence k Z q (D i)).1 l = if i = l then 1 else 0)
    (er : ∀ j, (incidence k Z q (E j)).1 = 0)
    (et : ∀ j l, (incidence k Z q (E j)).2 l = if j = l then 1 else 0)
    (a : codimensionCycles k.1.X k.2) :
    (∃ z, H.cycleClass k.2 z = H.cycleClass k.2 a ∧ B (encode k z) = 0) ↔
      -L (H.cycleClass k.2 a) ∈ LinearMap.range M := by
  constructor
  · rintro ⟨z,he,hz⟩
    rw [measure,he] at hz
    exact ⟨incidence k Z q z,eq_neg_of_add_eq_zero_left hz⟩
  · rintro ⟨u,hu⟩
    obtain ⟨b,hb,rb⟩ := block_payment (H.cycleClass k.2) (incidence k Z q)
      D E d0 e0 dr er et (u - incidence k Z q a)
    have he : H.cycleClass k.2 (a+b) = H.cycleClass k.2 a := by rw [map_add,hb,add_zero]
    exact ⟨a+b,he,by rw [measure,he,map_add,rb,add_comm (incidence k Z q a),sub_add_cancel,hu,neg_add_cancel]⟩

#print axioms incidence_prime
#print axioms block_payment
#print axioms incidence_payment
end GSTPermanentDivision.S
end
