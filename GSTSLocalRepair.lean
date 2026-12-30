module
public import GSTSReverseFold
import all GSTSReverseFold
import all GSTSPhysicalRepair
import all GSTPermanentDivision

/-! Pay only with class-silent cycles from the current chart. The
unpaid read is a measured obstruction constant on each class. -/
public noncomputable section
namespace GSTPermanentDivision.S
variable {A H I : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup H] [Module ℚ H]
  [Fintype I] (F : A →ₗ[ℚ] H) (B : A →ₗ[ℚ] (I → ℚ))

structure LocalRepair (P : A →ₗ[ℚ] A) : Prop where
  keep : ∀ a, F (P a) = F a
  fixed : ∀ a, B a = 0 → P a = a
  twice : ∀ a, P (P a) = P a
  residual : ∀ a b, F a = F b → B (P a) = B (P b)
  exact_read : ∀ a, B (P a) = 0 ↔ ∃ z, F z = F a ∧ B z = 0

/-- All candidate payments live in the original carrier. The budget
depends only on the finite number of measured charges. -/
theorem local_repair :
    ∃ P : A →ₗ[ℚ] A, LocalRepair F B P := by
  classical
  let D := {z : A // F z = 0}
  let G : Packet D →ₗ[ℚ] A := Finsupp.linearCombination ℚ (fun z : D => z.val)
  have silent (u : Packet D) : F (G u) = 0 := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
    | single z q => rw [show G (Finsupp.single z q) = q • z.val from
        by simp only [G,Finsupp.linearCombination_single],map_smul,z.property,smul_zero]
  let q : I → (I → ℚ) →ₗ[ℚ] ℚ := fun i =>
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sep : Separates q Finset.univ :=
    fun y hy => funext fun i => hy i (Finset.mem_univ _)
  obtain ⟨L,⟨t,u,h⟩,replay⟩ := replay_all (B.comp G) q Finset.univ sep 0
  obtain ⟨M,z,rev⟩ := reverse_run h.trace
  let P : A →ₗ[ℚ] A := LinearMap.id - G.comp (L.comp B)
  have formula (a : A) : P a = a - G (L (B a)) := rfl
  have keep (a : A) : F (P a) = F a := by rw [formula,map_sub,silent,sub_zero]
  have fixed (a : A) (ha : B a = 0) : P a = a := by
    rw [formula,ha,map_zero,map_zero,sub_zero]
  have twice (a : A) : P (P a) = P a := by
    have e : L (B (G (L (B a)))) = L (B a) := rev.replay _
    have h0 : L (B (P a)) = 0 := by rw [formula,map_sub,map_sub,e,sub_self]
    rw [formula (P a),h0,map_zero,sub_zero]
  have zero (a : A) (ha : F a = 0) : B (P a) = 0 := by
    let v : D := ⟨a,ha⟩
    have eg : G (Finsupp.single v 1) = a := by
      rw [show G (Finsupp.single v 1) = (1 : ℚ) • v.val from
        by simp only [G,Finsupp.linearCombination_single],one_smul]
    have e := replay (Finsupp.single v 1)
    simp only [LinearMap.comp_apply,eg] at e
    rw [formula,map_sub,e,sub_self]
  have residual (a b : A) (e : F a = F b) : B (P a) = B (P b) := by
    have h0 := zero (a-b) (by rw [map_sub,e,sub_self])
    rwa [map_sub,map_sub,sub_eq_zero] at h0
  refine ⟨P,keep,fixed,twice,residual,?_⟩
  intro a
  constructor
  · exact fun e => ⟨P a,keep a,e⟩
  · rintro ⟨b,e,hb⟩
    rw [residual a b e.symm,fixed b hb,hb]

/-- DOT's equal-class cuts pay each measured point independently. -/
theorem LocalRepair.paid [DecidableEq I] {P : A →ₗ[ℚ] A} (h : LocalRepair F B P)
    (through avoid : I → A) (same : ∀ i, F (through i) = F (avoid i))
    (read : ∀ i j, B (through i - avoid i) j = if i = j then 1 else 0)
    (a : A) : B (P a) = 0 := by
  classical
  let d := ∑ i : I, B a i • (through i - avoid i)
  have free : F d = 0 := by
    simp only [d,map_sum,map_smul,map_sub,same,sub_self,smul_zero,Finset.sum_const_zero]
  have exactB : B d = B a := by
    funext j
    simp only [d,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,read,smul_eq_mul]
    simp [mul_ite]
  exact (h.exact_read a).mpr ⟨a-d,by rw [map_sub,free,sub_zero],by rw [map_sub,exactB,sub_self]⟩

#print axioms local_repair
#print axioms LocalRepair.paid
end GSTPermanentDivision.S
end
