import GSTNativeActualClosedCarrierExcision
import GSTNativeLocalSupportedCocycle
import Mathlib.Tactic.Abel

/-! Supported cochain manufacture from an authentic closed carrier chart.
All boundaries and complements here are literal rational singular chains.
The local calibration still needs genuine geometric component birth. -/
noncomputable section
namespace GSTNativeActualClosedCarrierCocycle
open CategoryTheory AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualChartRelativeExcision GSTNativeActualLocalRelativeComparison
open GSTNativeActualClosedCarrierExcision GSTNativeActualComplementIntersection

def chartCarrier (X:TopCat.{0}) (U:Set X) (n:ℕ) := UChain X Uᶜ n

def globalDiscard (X:TopCat.{0}) (R:Set X) (n:ℕ) :=
  LinearMap.range (d X n) ⊔ UChain X R n

def chartDiscard (X:TopCat.{0}) (U R:Set X) (n:ℕ) :=
  (UChain X Uᶜ (n+1)).map (d X n) ⊔ UChain X (Uᶜ∪R) n

theorem actual_d_squared (X:TopCat.{0}) (n:ℕ) (c:Ch X (n+2)) :
    d X n (d X (n+1) c)=0 := by
  change (((singularChainsOf X).d (n+2) (n+1) ≫
    (singularChainsOf X).d (n+1) n).hom c)=0
  rw [HomologicalComplex.d_comp_d]
  rfl

/-- Actual closed-carrier localization of every discarded chart chain.
No additional local relative-cycle assumption is needed. -/
theorem actual_discard_local (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U)
    (n:ℕ) (a:Ch X n) (ha:a∈chartCarrier X U n)
    (hb:a∈globalDiscard X R n) :
    a∈chartDiscard X U R n := by
  obtain ⟨r,hr,v,hv,he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨b,hb⟩ := hr
  have hh:a=d X n b+v := by rw [hb,he]
  cases n with
  | zero =>
    obtain ⟨t,ht,w,hw,hf⟩:=closed_relative_filling_zero X U hU R hR hRU a ha b v hv hh
    exact Submodule.mem_sup.mpr ⟨d X 0 t,⟨t,ht,rfl⟩,w,hw,hf.symm⟩
  | succ n =>
    have hrel:d X n a∈UChain X R n:=by
      rw [hh,map_add,actual_d_squared,zero_add]
      exact actual_complement_bd X R n v hv
    obtain ⟨t,ht,w,hw,hf⟩:=closed_relative_filling_local X U hU R hR hRU n a ha hrel b v hv hh
    exact Submodule.mem_sup.mpr ⟨d X (n+1) t,⟨t,ht,rfl⟩,w,hw,hf.symm⟩

/-- Extend a calibrated chart functional, vanishing on genuine local
boundaries and the actual complement, to a global supported cocycle
with exactly the original chart calibration. -/
theorem actual_closed_carrier_cocycle_extension (X:TopCat.{0}) (U:Set X)
    (hU:IsOpen U) (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ)
    (φ:chartCarrier X U n→ₗ[ℚ]ℚ)
    (hφ:∀ a:chartCarrier X U n,a.val∈chartDiscard X U R n→φ a=0) :
    ∃ ψ:Ch X n→ₗ[ℚ]ℚ, ψ.comp (chartCarrier X U n).subtype=φ ∧
      (∀ b:Ch X (n+1),ψ (d X n b)=0) ∧
      (∀ v∈UChain X R n,ψ v=0) := by
  obtain ⟨ψ,hψ,hzero⟩:=GSTNativeLocalSupportedCocycle.extend_small_cocycle
    (chartCarrier X U n) (globalDiscard X R n) φ
    (fun a ha=>hφ a (actual_discard_local X U hU R hR hRU n a a.property ha))
  refine ⟨ψ,hψ,?_,?_⟩
  · intro b
    apply hzero
    exact Submodule.mem_sup_left ⟨b,rfl⟩
  · intro v hv
    exact hzero v (Submodule.mem_sup_right hv)

/-- Any nonzero evaluation on a genuine ambient chart chain contained in the
chart remains nonzero under the global supported extension. -/
theorem actual_closed_carrier_detector_extension (X:TopCat.{0}) (U:Set X)
    (hU:IsOpen U) (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ)
    (φ:chartCarrier X U n→ₗ[ℚ]ℚ)
    (hφ:∀ a:chartCarrier X U n,a.val∈chartDiscard X U R n→φ a=0)
    (z:chartCarrier X U n) (hz:φ z≠0) :
    ∃ ψ:Ch X n→ₗ[ℚ]ℚ, ψ.comp (chartCarrier X U n).subtype=φ ∧
      (∀ b:Ch X (n+1),ψ (d X n b)=0) ∧
      (∀ v∈UChain X R n,ψ v=0) ∧ ψ z.val≠0 := by
  obtain ⟨ψ,hψ,hb,hv⟩:=actual_closed_carrier_cocycle_extension X U hU R hR hRU n φ hφ
  refine ⟨ψ,hψ,hb,hv,?_⟩
  exact fun h=>hz ((LinearMap.congr_fun hψ z).symm.trans h)


/-- The chart read is promoted to a genuine nonzero absolute cohomology
class, tested by the prescribed actual detector cycle. No algebraic
cycle-class identity is inferred from this topological extension alone. -/
theorem actual_closed_carrier_prescribed_class_read (X:TopCat.{0}) (U:Set X)
    (hU:IsOpen U) (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ)
    (φ:chartCarrier X U n→ₗ[ℚ]ℚ)
    (hφ:∀ a:chartCarrier X U n,a.val∈chartDiscard X U R n→φ a=0)
    (q:singularCohomologyOf X n→ₗ[ℚ]ℚ) (z:cycles X n)
    (hz:z.val∈chartCarrier X U n)
    (hdet:∀ ψ:cocycles X n,q (classOfCocycle X n ψ)=ψ.val.hom z)
    (hread:φ ⟨z.val,hz⟩≠0) :
    ∃ ψ:cocycles X n, q (classOfCocycle X n ψ)=φ ⟨z.val,hz⟩ ∧
      classOfCocycle X n ψ≠0 ∧
      (∀ v∈UChain X R n,ψ.val.hom v=0) := by
  obtain ⟨ψ,hψ,hb,hv⟩:=actual_closed_carrier_cocycle_extension X U hU R hR hRU n φ hφ
  let F:=wrapCochain X n ψ
  have hF:F∈cocycles X n := by
    change ModuleCat.Hom.hom ((dualShortComplex X n).g) F=0
    change (singularCochainsOf X).d n ((ComplexShape.up ℕ).next n) F=0
    rw [CochainComplex.next ℕ n]
    apply ModuleCat.hom_injective
    ext a
    change ModuleCat.Hom.hom ((singularCochainsOf X).d n (n+1) F) a=0
    exact (dual_eval X n (n+1) F a).trans (hb a)
  let θ:cocycles X n:=⟨F,hF⟩
  have hq:q (classOfCocycle X n θ)=φ ⟨z.val,hz⟩:=by
    rw [hdet]
    exact LinearMap.congr_fun hψ ⟨z.val,hz⟩
  refine ⟨θ,hq,?_,hv⟩
  intro h
  apply hread
  rw [←hq,h,map_zero]

#print axioms actual_closed_carrier_prescribed_class_read

#print axioms actual_discard_local
#print axioms actual_closed_carrier_cocycle_extension
#print axioms actual_closed_carrier_detector_extension
end GSTNativeActualClosedCarrierCocycle
