import GSTNativeDetectorBarrier
import Mathlib.Tactic.Abel

/-! Exact joint actual avoidance obstruction for separate complement
submodules. In the geometric specialization A1 and A2 are images of
real complement chains. Their intersection needs the actual common
simplex-coordinate comparison; no claim that an arbitrary pair of
subspaces is geometric. -/
noncomputable section
namespace GSTNativeJointSeamObstruction
variable {C D : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

theorem joint_avoidance_iff (d : D →ₗ[ℚ] C) (A1 A2 : Submodule ℚ C)
 (z c1 c2 : C) (b : D) (h1 : c1 ∈ A1) (h2 : c2 ∈ A2)
 (hz1 : z-c1 ∈ LinearMap.range d) (hb : d b = c1-c2) :
 z ∈ (A1 ⊓ A2) ⊔ LinearMap.range d ↔ b ∈ (A1.comap d ⊔ A2.comap d) := by
 constructor
 · intro hz
   obtain ⟨c,hc,r,hr,hcr⟩ := Submodule.mem_sup.mp hz
   obtain ⟨u,hu⟩ := hz1
   obtain ⟨v,hv⟩ := hr
   let w := v-u
   have hw : d w = c1-c := by
     dsimp [w]
     rw [map_sub,hv,hu,←hcr]
     abel
   have hbw : d (b-w)=c-c2 := by rw [map_sub,hb,hw]; abel
   refine Submodule.mem_sup.mpr ⟨w,?_,b-w,?_,?_⟩
   · change d w ∈ A1
     rw [hw]
     exact A1.sub_mem h1 hc.1
   · change d (b-w) ∈ A2
     rw [hbw]
     exact A2.sub_mem hc.2 h2
   · abel
 · intro hz
   obtain ⟨l1,hl1,l2,hl2,he⟩ := Submodule.mem_sup.mp hz
   have hd : d l1+d l2=c1-c2 := by rw [←map_add,he,hb]
   let c := c1-d l1
   have hc1 : c∈A1 := A1.sub_mem h1 hl1
   have hc2eq : c=c2+d l2 := by
     dsimp [c]
     have h := congrArg (fun x : C => x + c2 - d l1) hd
     calc
       c1-d l1 = (c1-c2)+c2-d l1 := by abel
       _ = (d l1+d l2)+c2-d l1 := h.symm
       _ = c2+d l2 := by abel
   have hc2 : c∈A2 := by rw [hc2eq]; exact A2.add_mem h2 hl2
   obtain ⟨u,hu⟩ := hz1
   have hrc : z-c ∈ LinearMap.range d := by
     refine ⟨u+l1,?_⟩
     rw [map_add,hu]
     dsimp [c]
     abel
   exact Submodule.mem_sup.mpr ⟨c,⟨hc1,hc2⟩,z-c,hrc,by abel⟩

/-- An entirely new seam quotient is required only if a genuine common
relative boundary cannot split between the two complement submodules. -/
theorem seam_quotient_zero_iff (d : D →ₗ[ℚ] C) (A1 A2 : Submodule ℚ C)
    (b : D) :
    (A1.comap d ⊔ A2.comap d).mkQ b=0 ↔ b∈(A1.comap d ⊔ A2.comap d) :=
  Submodule.Quotient.mk_eq_zero _

#print axioms joint_avoidance_iff
#print axioms seam_quotient_zero_iff
end GSTNativeJointSeamObstruction
