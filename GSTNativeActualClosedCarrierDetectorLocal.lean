import GSTNativeActualClosedCarrierCocycle
import GSTNativeDetectorBarrier
import Mathlib.Tactic.Abel

/-! Closed-carrier target navigation: localize the actual arbitrary
detector, not a chosen algebraic source, and preserve its exact global
supported read. The authenticity of the geometric carrier and its
cycle-class calibration are separate. -/
noncomputable section
namespace GSTNativeActualClosedCarrierDetectorLocal
open CategoryTheory AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualChartRelativeExcision GSTNativeActualLocalRelativeComparison
open GSTNativeActualClosedCarrierExcision GSTNativeActualComplementIntersection
open GSTNativeActualClosedCarrierCocycle

theorem chartDiscard_le_global (X:TopCat.{0}) (U R:Set X) (n:ℕ) :
    chartDiscard X U R n≤globalDiscard X R n := by
  apply sup_le
  · apply le_sup_of_le_left
    rintro y ⟨z,hz,rfl⟩
    exact ⟨z,rfl⟩
  · apply le_sup_of_le_right
    have he:=actual_complement_range_inf X n Uᶜ R
    change LinearMap.range (complementChain X (Uᶜ∪R) n).hom≤
      LinearMap.range (complementChain X R n).hom
    rw [←he]
    exact inf_le_right

/-- Every prescribed actual absolute detector cycle can be moved to the
relative chart modulo a literal boundary and complement chain. -/
theorem actual_detector_localize (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ) (z:cycles X n) :
    ∃ a:chartCarrier X U n,∃ b:Ch X (n+1),∃ v∈UChain X R n,
      z.val=a.val+d X n b+v := by
  cases n with
  | zero =>
    obtain ⟨a,ha,b,v,hv,he⟩:=closed_relative_cycle_zero X U hU R hR hRU z.val
    exact ⟨⟨a,ha⟩,b,v,hv,he⟩
  | succ n =>
    have hz:d X n z.val=0:=by
      have h:=z.property
      change (singularChainsOf X).d (n+1) ((ComplexShape.up ℕ).prev (n+1)) z.val=0 at h
      rw [CochainComplex.prev_nat_succ n] at h
      exact h
    have hrel:d X n z.val∈UChain X R n:=by rw [hz]; exact Submodule.zero_mem _
    obtain ⟨a,ha,hda,b,v,hv,he⟩:=closed_relative_cycle_local X U hU R hR hRU n z.val hrel
    exact ⟨⟨a,ha⟩,b,v,hv,he⟩

theorem localized_discard_iff (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ) (z:Ch X n)
    (a:chartCarrier X U n) (b:Ch X (n+1)) (v:Ch X n)
    (hv:v∈UChain X R n) (he:z=a.val+d X n b+v) :
    z∈globalDiscard X R n ↔ a.val∈chartDiscard X U R n := by
  have hd:d X n b∈globalDiscard X R n:=Submodule.mem_sup_left ⟨b,rfl⟩
  have hv':v∈globalDiscard X R n:=Submodule.mem_sup_right hv
  constructor
  · intro hz
    apply actual_discard_local X U hU R hR hRU n a.val a.property
    have ha:a.val=z-d X n b-v:=by rw [he]; abel
    rw [ha]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hz hd) hv'
  · intro ha
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ (chartDiscard_le_global X U R n ha) hd) hv'

/-- Target read 1 on a global actual cocycle supported on R is equivalent
to the localized chart detector surviving its genuine local discard.
This is an exact target reduction, not a claim that survival is automatic. -/
theorem localized_supported_unit_iff (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ) (z:cycles X n)
    (a:chartCarrier X U n) (b:Ch X (n+1)) (v:Ch X n)
    (hv:v∈UChain X R n) (he:z.val=a.val+d X n b+v) :
    (∃ ψ:cocycles X n,
      (∀ c,cochainRead X n ψ (complementChain X R n c)=0) ∧
      cochainRead X n ψ z.val=1) ↔ a.val∉chartDiscard X U R n := by
  rw [GSTNativeDetectorBarrier.supported_unit_read_iff]
  have hs:GSTNativeDetectorBarrier.obstructionSpace X R n=globalDiscard X R n:=sup_comm _ _
  rw [hs]
  exact not_congr (localized_discard_iff X U hU R hR hRU n z.val a b v hv he)

#print axioms actual_detector_localize
#print axioms localized_discard_iff
#print axioms localized_supported_unit_iff
end GSTNativeActualClosedCarrierDetectorLocal
