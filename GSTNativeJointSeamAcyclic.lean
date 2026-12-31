import GSTNativeJointSeamObstruction
import Mathlib.Tactic.Abel

/-! Actual relative seam acyclicity pays the joint complement-removal
condition: no need to guess simultaneous representatives. The actual
relative exactness receipt is explicit and is not asserted universally. -/
noncomputable section
namespace GSTNativeJointSeamAcyclic
open GSTNativeJointSeamObstruction
variable {C D E : Type*}
  [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
  [AddCommGroup E] [Module ℚ E]

theorem seam_comap_distributes (d:D→ₗ[ℚ] C) (next:E→ₗ[ℚ] D)
    (A1 A2:Submodule ℚ C) (B1 B2:Submodule ℚ D)
    (h1:B1≤A1.comap d) (h2:B2≤A2.comap d)
    (hzero:d.comp next=0)
    (hex:∀ b:D,d b∈A1⊔A2 → ∃ e:E, b-next e∈B1⊔B2) :
    (A1⊔A2).comap d = A1.comap d ⊔ A2.comap d := by
  apply le_antisymm
  · intro b hb
    obtain ⟨e,he⟩ := hex b hb
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp he
    have hz : d (next e)=0 := LinearMap.congr_fun hzero e
    change b∈A1.comap d ⊔ A2.comap d
    refine Submodule.mem_sup.mpr ⟨u+next e,?_,v,h2 hv,?_⟩
    · apply (A1.comap d).add_mem (h1 hu)
      change d (next e)∈A1
      rw [hz]
      exact A1.zero_mem
    · rw [add_assoc,add_comm (next e) v,←add_assoc,huv]
      abel
  · apply sup_le
    · exact Submodule.comap_mono le_sup_left
    · exact Submodule.comap_mono le_sup_right

theorem individual_avoidance_to_joint (d:D→ₗ[ℚ] C) (next:E→ₗ[ℚ] D)
    (A1 A2:Submodule ℚ C) (B1 B2:Submodule ℚ D)
    (h1:B1≤A1.comap d) (h2:B2≤A2.comap d)
    (hzero:d.comp next=0)
    (hex:∀ b:D,d b∈A1⊔A2 → ∃ e:E, b-next e∈B1⊔B2)
    (z:C) (hA:z∈A1⊔LinearMap.range d) (hB:z∈A2⊔LinearMap.range d) :
    z∈(A1⊓A2)⊔LinearMap.range d := by
  obtain ⟨c1,hc1,r1,hr1,he1⟩:=Submodule.mem_sup.mp hA
  obtain ⟨c2,hc2,r2,hr2,he2⟩:=Submodule.mem_sup.mp hB
  obtain ⟨u,hu⟩:=hr1
  obtain ⟨v,hv⟩:=hr2
  let b:=v-u
  have hb:d b=c1-c2 := by
    dsimp [b]
    rw [map_sub,hv,hu]
    have hh := congrArg (fun x:C=>x-c2-r1) (he1.trans he2.symm)
    calc
      r2-r1 = (c2+r2)-c2-r1 := by abel
      _ = (c1+r1)-c2-r1 := hh.symm
      _ = c1-c2 := by abel
  have hdz:z-c1∈LinearMap.range d := by
    refine ⟨u,?_⟩
    rw [hu,←he1]; abel
  apply (joint_avoidance_iff d A1 A2 z c1 c2 b hc1 hc2 hdz hb).mpr
  rw [←seam_comap_distributes d next A1 A2 B1 B2 h1 h2 hzero hex]
  change d b∈A1⊔A2
  rw [hb,sub_eq_add_neg]
  exact Submodule.mem_sup.mpr ⟨c1,hc1,-c2,A2.neg_mem hc2,rfl⟩

#print axioms seam_comap_distributes
#print axioms individual_avoidance_to_joint
end GSTNativeJointSeamAcyclic
