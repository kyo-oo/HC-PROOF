import GSTNativeDetectorCyclePairing
import Mathlib.LinearAlgebra.Isomorphisms

/-! Exact pairing of relative supported cocycles with actual relative
cycles. Only the owner's genuine boundary/complement chain submodules
are used. No algebraic carrier-class identification is assumed. -/
noncomputable section
namespace GSTNativeRelativeReadPairingCore

section Algebra
variable {C D:Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

def annihilator (V:Submodule ℚ C) : Submodule ℚ (C→ₗ[ℚ]ℚ) where
  carrier:={φ | ∀ a∈V,φ a=0}
  zero_mem':=by simp
  add_mem':=by
    intro f g hf hg a ha
    change f a+g a=0
    rw [hf a ha,hg a ha,add_zero]
  smul_mem':=by
    intro a f hf c hc
    change a • f c=0
    rw [hf c hc,smul_zero]

def relativeRead (Z V:Submodule ℚ C) :
    annihilator V→ₗ[ℚ]((Z ⧸ V.comap Z.subtype)→ₗ[ℚ]ℚ) where
  toFun φ := (V.comap Z.subtype).liftQ (φ.val.comp Z.subtype)
    (fun z hz=>φ.property z.val hz)
  map_add' φ ψ := by
    apply LinearMap.ext
    intro q
    obtain ⟨z,rfl⟩:=(V.comap Z.subtype).mkQ_surjective q
    rfl
  map_smul' a φ := by
    apply LinearMap.ext
    intro q
    obtain ⟨z,rfl⟩:=(V.comap Z.subtype).mkQ_surjective q
    rfl

theorem relativeRead_mk (Z V:Submodule ℚ C) (φ:annihilator V) (z:Z) :
    relativeRead Z V φ ((V.comap Z.subtype).mkQ z)=φ.val z.val := rfl

theorem relativeRead_surjective (Z V:Submodule ℚ C) :
    Function.Surjective (relativeRead Z V) := by
  intro χ
  let φZ:=χ.comp (V.comap Z.subtype).mkQ
  have hz:∀ z:Z,z.val∈V→φZ z=0:=by
    intro z hz
    change χ ((V.comap Z.subtype).mkQ z)=0
    rw [show (V.comap Z.subtype).mkQ z=0 from (Submodule.Quotient.mk_eq_zero (V.comap Z.subtype)).mpr hz,map_zero]
  have hker:∀ z∈LinearMap.ker (V.mkQ.comp Z.subtype),φZ z=0 := by
    intro z h
    exact hz z ((Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp h))
  obtain ⟨φ,hφ⟩:=GSTNativeDetectorCyclePairing.factor_through_boundary
    (V.mkQ.comp Z.subtype) φZ hker
  let ψ:=φ.comp V.mkQ
  have hvan:∀ v∈V,ψ v=0:=by
    intro v hv
    change φ (V.mkQ v)=0
    rw [show V.mkQ v=0 from (Submodule.Quotient.mk_eq_zero V).mpr hv,map_zero]
  refine ⟨⟨ψ,hvan⟩,?_⟩
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩:=(V.comap Z.subtype).mkQ_surjective q
  rw [relativeRead_mk]
  exact LinearMap.congr_fun hφ z

theorem relativeRead_kernel_iff (Z V:Submodule ℚ C) (φ:annihilator V) :
    φ∈LinearMap.ker (relativeRead Z V) ↔ ∀ z∈Z,φ.val z=0 := by
  constructor
  · intro h z hz
    have h0:=LinearMap.congr_fun (LinearMap.mem_ker.mp h) ((V.comap Z.subtype).mkQ ⟨z,hz⟩)
    simpa only [relativeRead_mk,LinearMap.zero_apply] using h0
  · intro h
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro q
    obtain ⟨z,rfl⟩:=(V.comap Z.subtype).mkQ_surjective q
    rw [relativeRead_mk,LinearMap.zero_apply]
    exact h z.val z.property

/-- Relative cohomology classes (supported cochains modulo precisely
their relative-cycle-blind subgroup) are all relative-cycle reads. -/
def relativePairingEquiv (Z V:Submodule ℚ C) :
    (annihilator V ⧸ LinearMap.ker (relativeRead Z V)) ≃ₗ[ℚ]
      ((Z ⧸ V.comap Z.subtype)→ₗ[ℚ]ℚ) :=
  (relativeRead Z V).quotKerEquivOfSurjective (relativeRead_surjective Z V)

/-- Blindness is EXACTLY a primitive which vanishes on the actual
complement in the preceding degree. -/
theorem relative_blind_iff_supported_primitive
    (d:C→ₗ[ℚ]D) (V:Submodule ℚ C) (W:Submodule ℚ D)
    (φ:annihilator V) :
    φ∈LinearMap.ker (relativeRead (W.comap d) V) ↔
      ∃ χ:D→ₗ[ℚ]ℚ,(∀ v∈W,χ v=0) ∧ χ.comp d=φ.val := by
  constructor
  · intro h
    have hz:∀ z∈LinearMap.ker (W.mkQ.comp d),φ.val z=0:=by
      intro z hz
      apply (relativeRead_kernel_iff _ _ _).mp h z
      exact (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hz)
    obtain ⟨χ,hχ⟩:=GSTNativeDetectorCyclePairing.factor_through_boundary
      (W.mkQ.comp d) φ.val hz
    refine ⟨χ.comp W.mkQ,?_,?_⟩
    · intro v hv
      change χ (W.mkQ v)=0
      rw [show W.mkQ v=0 from (Submodule.Quotient.mk_eq_zero W).mpr hv,map_zero]
    · ext a
      exact LinearMap.congr_fun hχ a
  · rintro ⟨χ,hχ,h⟩
    apply (relativeRead_kernel_iff _ _ _).mpr
    intro z hz
    exact (LinearMap.congr_fun h z).symm.trans (hχ _ hz)

end Algebra

#print axioms relativeRead_surjective
#print axioms relativePairingEquiv
#print axioms relative_blind_iff_supported_primitive
end GSTNativeRelativeReadPairingCore
