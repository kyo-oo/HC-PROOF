import GSTNativeUnionFundamentalRead
import GSTNativeTissueIntegration

/-! Construct and identify actual relative cocycles from the finite top
flag read. The native incidence presentation is used in both directions:
no arbitrary topological/class comparison is inferred from dimensions. -/
namespace GSTNativeUnionFundamentalCocycle
noncomputable section
open GSTNativeUnionFundamentalRead
variable {A B C D T S:Type*}
 [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
 [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
 [AddCommGroup T] [Module ℚ T] [AddCommGroup S] [Module ℚ S]

/-- An actual relative cocycle with an independently calibrated top
flag read exists exactly when the local oriented incidence is killed. -/
theorem calibrated_read_iff
    (e:A→ₗ[ℚ]B) (b:B→ₗ[ℚ]C) (f:T→ₗ[ℚ]C) (g:S→ₗ[ℚ]B)
    (m:S→ₗ[ℚ]T) (V:ℕ→Submodule ℚ B) (N:ℕ)
    (hVtop:V N=⊤) (hbe:b.comp e=0) (hf:Function.Injective f)
    (hcomm:b.comp g=f.comp m)
    (hbase:∀ y∈V 0,b y∈LinearMap.range f→∃ s:S,b y=b (g s))
    (hstep:∀ r y,y∈V (r+1)→b y∈LinearMap.range f→∃ a:A,y-e a∈V r)
    (v:T→ₗ[ℚ]ℚ) :
    (∃ ψ:C→ₗ[ℚ]ℚ,ψ.comp f=v ∧ ψ.comp b=0) ↔ v.comp m=0 := by
  constructor
  · rintro ⟨ψ,hψ,hb⟩
    ext s
    change v (m s)=0
    have h1:ψ (f (m s))=v (m s):=LinearMap.congr_fun hψ (m s)
    have h2:b (g s)=f (m s):=LinearMap.congr_fun hcomm s
    have h3:ψ (b (g s))=0:=LinearMap.congr_fun hb (g s)
    exact h1.symm.trans (h2 ▸ h3)
  · intro hv
    let R:=LinearMap.range b
    let q:=R.mkQ.comp f
    have hk:∀ t∈LinearMap.ker q,v t=0 := by
      intro t ht
      have hq:R.mkQ (f t)=0:=ht
      have ht':f t∈LinearMap.range b:=(Submodule.Quotient.mk_eq_zero R).mp hq
      obtain ⟨s,hs⟩:=(incidence_relation_iff e b f g m V N hVtop hbe hf
        hcomm hbase hstep t).mp ht'
      rw [←hs]
      exact LinearMap.congr_fun hv s
    obtain ⟨w,hw⟩:=GSTNativeTissueIntegration.factor_to q v hk
    refine ⟨w.comp R.mkQ,?_,?_⟩
    · ext t; exact LinearMap.congr_fun hw t
    · ext y
      change w (R.mkQ (b y))=0
      rw [show R.mkQ (b y)=0 from (Submodule.Quotient.mk_eq_zero R).mpr
        (LinearMap.mem_range_self b y),map_zero]

/-- Two actual cocycles agree as relative classes exactly when their
calibrations on every genuine first-grade dual flag agree. -/
theorem calibrated_read_unique
    (b:B→ₗ[ℚ]C) (d:C→ₗ[ℚ]D) (f:T→ₗ[ℚ]C)
    (U:ℕ→Submodule ℚ C) (N:ℕ)
    (hbase:∀ x∈U 0,d x=0→∃ t:T,f t=x) (htop:U N=⊤)
    (hdb:d.comp b=0) (hdf:d.comp f=0)
    (hstep:∀ r x,x∈U (r+1)→d x=0→∃ y:B,x-b y∈U r)
    (ψ φ:C→ₗ[ℚ]ℚ) (hψ:ψ.comp b=0) (hφ:φ.comp b=0) :
    ψ.comp f=φ.comp f ↔ ∃ θ:D→ₗ[ℚ]ℚ,θ.comp d=ψ-φ := by
  constructor
  · intro hread
    apply GSTNativeDetectorCyclePairing.factor_through_boundary d (ψ-φ)
    intro c hc
    have hcz : d c=0 := hc
    obtain ⟨t,y,hy⟩:=cycle_normal_form b d f U hbase hdb hstep
      N c (by rw [htop]; trivial) hcz
    have h1:ψ (f t)=φ (f t):=LinearMap.congr_fun hread t
    have h2:ψ (b y)=0:=LinearMap.congr_fun hψ y
    have h3:φ (b y)=0:=LinearMap.congr_fun hφ y
    rw [LinearMap.sub_apply,hy,map_add,map_add,h1,h2,h3,sub_self]
  · rintro ⟨θ,hθ⟩
    ext t
    have h1:θ (d (f t))=ψ (f t)-φ (f t):=LinearMap.congr_fun hθ (f t)
    have hz:d (f t)=0:=LinearMap.congr_fun hdf t
    rw [hz,map_zero] at h1
    exact sub_eq_zero.mp h1.symm

#print axioms calibrated_read_iff
#print axioms calibrated_read_unique
end
end GSTNativeUnionFundamentalCocycle
