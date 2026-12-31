import GSTNativeCechStaircase
import GSTNativeDetectorCyclePairing

/-! Critical-degree orientation descent along genuine augmented relative
chain maps. Requires normalization on local closed chains and overlap
homology, not strict equality of chosen cochain representatives. -/
noncomputable section
namespace GSTNativeCechOrientationDescent
open GSTNativeCechStaircase GSTNativeDetectorCyclePairing
variable (C : ℕ→ℕ→Type*) [∀ r k,AddCommGroup (C r k)] [∀ r k,Module ℚ (C r k)]
variable (h : ∀ r k,C (r+1) k →ₗ[ℚ] C r k)
variable (d : ∀ r k,C r (k+1) →ₗ[ℚ] C r k)
variable (hh : ∀ r k (x:C (r+2) k), h r k (h (r+1) k x)=0)
variable (dd : ∀ r k (x:C r (k+2)), d r k (d r (k+1) x)=0)
variable (hd : ∀ r k (x:C (r+1) (k+1)), h r k (d (r+1) k x)=d r k (h r (k+1) x))
variable (hex : ∀ r k (x:C (r+1) k),h r k x=0→∃ a:C (r+2) k,h (r+1) k a=x)
variable (M : ℕ) (v0 : ∀ r, Function.Surjective (d r 0))
variable (vex : ∀ r k, k+1<M→∀ x:C r (k+1),d r k x=0→∃ a:C r (k+2),d r (k+1) a=x)
variable (A : ℕ→Type*) [∀ k,AddCommGroup (A k)] [∀ k,Module ℚ (A k)]
variable (aug : ∀ k,C 0 k→ₗ[ℚ] A k) (dA : ∀ k,A (k+1)→ₗ[ℚ] A k)
variable (haSurj : ∀ k,Function.Surjective (aug k))
variable (haComm : ∀ k (x:C 0 (k+1)),aug k (d 0 k x)=dA k (aug (k+1) x))
variable (haExact : ∀ k (x:C 0 k),aug k x=0→∃ z:C 1 k,h 0 k z=x)

include hh dd hd hex v0 vex haSurj haComm haExact in
theorem normalized_reads_descend (k:ℕ) (hk:k<M) (localRead : C 0 (k+1)→ₗ[ℚ] ℚ)
    (hLocal : ∀ B,localRead (d 0 (k+1) B)=0)
    (hOverlap : ∀ a,d 1 k a=0→localRead (h 0 (k+1) a)=0) :
    ∃ ψ : A (k+1)→ₗ[ℚ] ℚ, (∀ b,ψ (dA (k+1) b)=0) ∧
      ∀ z:C 0 (k+1),d 0 k z=0→ψ (aug (k+1) z)=localRead z := by
  let Z := LinearMap.ker (d 0 k)
  let Bq := LinearMap.range (dA (k+1))
  let Q := Bq.mkQ
  let f := Q.comp ((aug (k+1)).comp Z.subtype)
  let ell := localRead.comp Z.subtype
  have hz : ∀ z ∈ LinearMap.ker f, ell z=0 := by
    intro z hz
    have hz0 := LinearMap.mem_ker.mp hz
    change Q (aug (k+1) (z:C 0 (k+1)))=0 at hz0
    obtain ⟨b,hb⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero Bq).mp hz0)
    obtain ⟨B,a,ha,hr⟩ := critical_relations C h d hh dd hd hex M v0 vex A aug dA haSurj haComm haExact k hk z z.property b hb.symm
    change localRead (z:C 0 (k+1))=0
    rw [hr,map_add,hLocal B,hOverlap a ha,add_zero]
  obtain ⟨g,hg⟩ := factor_through_boundary f ell hz
  let ψ := g.comp Q
  refine ⟨ψ,?_,?_⟩
  · intro b
    change g (Q (dA (k+1) b))=0
    rw [show Q (dA (k+1) b)=0 from (Submodule.Quotient.mk_eq_zero Bq).mpr (LinearMap.mem_range_self _ b),map_zero]
  · intro z hzc
    exact LinearMap.congr_fun hg (⟨z,hzc⟩:Z)
#print axioms normalized_reads_descend
end GSTNativeCechOrientationDescent
