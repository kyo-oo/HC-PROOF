import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
/-! Exact rational carrier lift through native independently calibrated
complex type projectors. The geometric polarized split and injectivity on
its complexification are explicit receipts, not conclusions about arbitrary
carriers. No Hodge source is assumed. -/
noncomputable section
namespace GSTNativePolarKernelCarrierLift
variable {V W VC WC : Type*}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup VC] [Module ℚ VC] [AddCommGroup WC] [Module ℚ WC]

theorem lift_to_polar_complement (f : V →ₗ[ℚ] W) (L : Submodule ℚ V)
    (hsplit : LinearMap.ker f ⊔ L = ⊤)
    {y : W} (hy : y ∈ LinearMap.range f) :
    ∃ x ∈ L, f x = y := by
  obtain ⟨v,hv⟩ := hy
  have hmem : v ∈ LinearMap.ker f ⊔ L := by rw [hsplit]; exact Submodule.mem_top
  obtain ⟨k,hk,l,hl,hkl⟩ := Submodule.mem_sup.mp hmem
  refine ⟨l,hl,?_⟩
  have hk0 : f k = 0 := hk
  rw [←hv,←hkl,map_add,hk0,zero_add]

theorem actual_tate_carrier_lift
    (f : V →ₗ[ℚ] W) (F : VC →ₗ[ℚ] WC)
    (iV : V →ₗ[ℚ] VC) (iW : W →ₗ[ℚ] WC)
    (P : VC →ₗ[ℚ] VC) (Q : WC →ₗ[ℚ] WC)
    (L : Submodule ℚ V) (LC : Submodule ℚ VC)
    (hsplit : LinearMap.ker f ⊔ L = ⊤)
    (hbase : ∀ x ∈ L, iV x ∈ LC)
    (hstable : ∀ z ∈ LC, P z ∈ LC)
    (hinj : ∀ z ∈ LC, F z = 0 → z = 0)
    (hgeom : F.comp iV = iW.comp f)
    (htype : F.comp P = Q.comp F)
    {y : W} (hy : y ∈ LinearMap.range f) (htate : Q (iW y) = iW y) :
    ∃ x ∈ L, f x = y ∧ P (iV x) = iV x := by
  obtain ⟨x,hx,hfx⟩ := lift_to_polar_complement f L hsplit hy
  have hv : iV x ∈ LC := hbase x hx
  have hdiff : P (iV x) - iV x ∈ LC := LC.sub_mem (hstable _ hv) hv
  have hF : F (iV x) = iW y := by
    have he := LinearMap.congr_fun hgeom x
    change F (iV x) = iW (f x) at he
    rw [hfx] at he
    exact he
  have hFP : F (P (iV x)) = Q (F (iV x)) :=
    LinearMap.congr_fun htype (iV x)
  have hz : F (P (iV x) - iV x) = 0 := by rw [map_sub,hFP,hF,htate,sub_self]
  exact ⟨x,hx,hfx,sub_eq_zero.mp (hinj _ hdiff hz)⟩

theorem carrier_detector_hit
    (f : V →ₗ[ℚ] W) (F : VC →ₗ[ℚ] WC)
    (iV : V →ₗ[ℚ] VC) (iW : W →ₗ[ℚ] WC)
    (P : VC →ₗ[ℚ] VC) (Q : WC →ₗ[ℚ] WC)
    (L : Submodule ℚ V) (LC : Submodule ℚ VC)
    (hsplit : LinearMap.ker f ⊔ L = ⊤)
    (hbase : ∀ x ∈ L, iV x ∈ LC)
    (hstable : ∀ z ∈ LC, P z ∈ LC)
    (hinj : ∀ z ∈ LC, F z = 0 → z = 0)
    (hgeom : F.comp iV = iW.comp f)
    (htype : F.comp P = Q.comp F)
    (q : W →ₗ[ℚ] ℚ)
    {y : W} (hy : y ∈ LinearMap.range f) (htate : Q (iW y) = iW y) (hq : q y ≠ 0) :
    ∃ x ∈ L, P (iV x) = iV x ∧ (q.comp f) x ≠ 0 := by
  obtain ⟨x,hx,hfx,hP⟩ := actual_tate_carrier_lift f F iV iW P Q L LC
    hsplit hbase hstable hinj hgeom htype hy htate
  exact ⟨x,hx,hP,by change q (f x) ≠ 0; rwa [hfx]⟩

theorem rational_tate_projection_commutes
    (f : V →ₗ[ℚ] W) (F : VC →ₗ[ℚ] WC)
    (iV : V →ₗ[ℚ] VC) (iW : W →ₗ[ℚ] WC)
    (P : VC →ₗ[ℚ] VC) (Q : WC →ₗ[ℚ] WC)
    (p : V →ₗ[ℚ] V) (r : W →ₗ[ℚ] W)
    (hiW : Function.Injective iW)
    (hgeom : F.comp iV = iW.comp f)
    (htype : F.comp P = Q.comp F)
    (hP : iV.comp p = P.comp iV) (hQ : iW.comp r = Q.comp iW) :
    f.comp p = r.comp f := by
  ext x
  apply hiW
  change iW (f (p x)) = iW (r (f x))
  calc
    iW (f (p x)) = F (iV (p x)) := (LinearMap.congr_fun hgeom (p x)).symm
    _ = F (P (iV x)) := congrArg F (LinearMap.congr_fun hP x)
    _ = Q (F (iV x)) := LinearMap.congr_fun htype (iV x)
    _ = Q (iW (f x)) := congrArg Q (LinearMap.congr_fun hgeom x)
    _ = iW (r (f x)) := (LinearMap.congr_fun hQ (f x)).symm

#print axioms lift_to_polar_complement
#print axioms actual_tate_carrier_lift
#print axioms carrier_detector_hit
#print axioms rational_tate_projection_commutes
end GSTNativePolarKernelCarrierLift
