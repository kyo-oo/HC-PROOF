import GSTNativeDetectorCyclePairing
noncomputable section
namespace GSTNativeTissueIntegration
variable {A A' BA C D BC T : Type*}
 [AddCommGroup A] [Module ℚ A] [AddCommGroup A'] [Module ℚ A']
 [AddCommGroup BA] [Module ℚ BA] [AddCommGroup C] [Module ℚ C]
 [AddCommGroup D] [Module ℚ D] [AddCommGroup BC] [Module ℚ BC]
 [AddCommGroup T] [Module ℚ T]

/-- Cochain extension across an actual map of chain coordinates after
its kernel is independently paid. This works for complex-valued
integrals as rational-linear maps, as well as rational reads. -/
theorem factor_to (f:A→ₗ[ℚ]C) (I:A→ₗ[ℚ]T)
 (h:∀ a∈LinearMap.ker f,I a=0) : ∃ L:C→ₗ[ℚ]T,L.comp f=I := by
  let lift := (LinearMap.ker f).liftQ I h
  let r : LinearMap.range f→ₗ[ℚ]T := lift.comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L,hL⟩ := LinearMap.exists_extend r
  refine ⟨L,?_⟩
  ext a
  have he := LinearMap.congr_fun hL ⟨f a,LinearMap.mem_range_self f a⟩
  change L (f a)=r ⟨f a,LinearMap.mem_range_self f a⟩ at he
  rw [LinearMap.comp_apply,he]
  simp [r,lift]
  rfl

/-- Actual tissue integration satisfies Stokes on the native tissue.
The genuine tissue-to-singular comparison, not a desired Hodge read,
pays the kernel necessary to extend it to a closed singular cochain. -/
theorem actual_integration_extension
 (i:A→ₗ[ℚ]C) (j:A'→ₗ[ℚ]D) (da:A→ₗ[ℚ]A') (dc:C→ₗ[ℚ]D)
 (ba:BA→ₗ[ℚ]A) (bc:BC→ₗ[ℚ]C) (I:A→ₗ[ℚ]T)
 (hi:dc.comp i=j.comp da) (hj:Function.Injective j)
 (hd:dc.comp bc=0) (hStokes:I.comp ba=0)
 (hInj:∀ a:A,da a=0→i a∈LinearMap.range bc→a∈LinearMap.range ba) :
 ∃ φ:C→ₗ[ℚ]T, φ.comp i=I ∧ φ.comp bc=0 := by
  let B:=LinearMap.range bc
  let f:=B.mkQ.comp i
  have hk : ∀ a∈LinearMap.ker f,I a=0 := by
    intro a ha
    have he : B.mkQ (i a)=0 := ha
    have hb : i a∈B := (Submodule.Quotient.mk_eq_zero B).mp he
    obtain ⟨w,hw⟩ := hb
    have hc : dc (i a)=0 := by rw [←hw]; exact LinearMap.congr_fun hd w
    have hca : j (da a)=0 := (LinearMap.congr_fun hi a).symm.trans hc
    have hza : da a=0 := hj (by simpa using hca)
    obtain ⟨v,hv⟩ := hInj a hza ⟨w,hw⟩
    rw [←hv]
    exact LinearMap.congr_fun hStokes v
  obtain ⟨L,hL⟩:=factor_to f I hk
  refine ⟨L.comp B.mkQ,?_,?_⟩
  · ext a; exact LinearMap.congr_fun hL a
  · ext b
    change L (B.mkQ (bc b))=0
    have hb : B.mkQ (bc b)=0 := (Submodule.Quotient.mk_eq_zero B).mpr (LinearMap.mem_range_self bc b)
    rw [hb,map_zero]

/-- Two genuine integration extensions define the same class when
the native tissue sees all actual cycle representatives. -/
theorem integrated_class_unique (i:A→ₗ[ℚ]C) (d:C→ₗ[ℚ]D)
 (b:BC→ₗ[ℚ]C) (φ ψ:C→ₗ[ℚ]T)
 (hI:φ.comp i=ψ.comp i) (hφ:φ.comp b=0) (hψ:ψ.comp b=0)
 (hSurj:∀ z:C,d z=0→∃ a:A,∃ u:BC,z=i a+b u) :
 ∃ L:D→ₗ[ℚ]T,L.comp d=φ-ψ := by
  apply factor_to
  intro z hz
  obtain ⟨a,u,hu⟩:=hSurj z hz
  have h0 : φ (i a)=ψ (i a) := LinearMap.congr_fun hI a
  have h1 : φ (b u)=0 := LinearMap.congr_fun hφ u
  have h2 : ψ (b u)=0 := LinearMap.congr_fun hψ u
  rw [LinearMap.sub_apply,hu,map_add,map_add,h0,h1,h2,sub_self]
#print axioms actual_integration_extension
#print axioms integrated_class_unique
end GSTNativeTissueIntegration
