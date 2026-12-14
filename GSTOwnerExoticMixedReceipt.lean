import GSTOwnerExoticGluing

/-! # Exotic gluing with a mixed, possibly singular navigation receipt
Perfect tag orthogonality is not needed. A strict rank surplus in the
owner's mixed readback matrix is sufficient for explicit native birth.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticMixedReceipt
open GSTOwnerDefectAmplification

variable {X Y K A A0 I J : Type*}
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup K] [Module ℚ K] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup A0] [Module ℚ A0] [Fintype I] [DecidableEq I] [Fintype J]
  [FiniteDimensional ℚ K]

/-- General signed navigation matrix, including partial extinction,
non-orthogonal cross-channel returns, and rectangular readouts. -/
def receipt (M : J → I → ℚ) : (I → ℚ) →ₗ[ℚ] (J → ℚ) where
  toFun c j := ∑ i, M j i * c i
  map_add' a b := by
    ext j
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' q a := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem mixed_wave_read (M : J → I → ℚ)
    (e : I → X →ₗ[ℚ] Y) (r : J → Y →ₗ[ℚ] X)
    (hM : ∀ j i x, r j (e i x) = M j i • x)
    (x : X) (c : I → ℚ) (j : J) :
    r j (targetWave e x c) = receipt M c j • x := by
  simp only [targetWave,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,hM,smul_smul,
    receipt]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

/-- A higher-rank receipt cannot vanish throughout the interface kernel. -/
theorem collision_with_surviving_receipt
    (D : (I → ℚ) →ₗ[ℚ] K) (G : (I → ℚ) →ₗ[ℚ] (J → ℚ))
    (h : Module.finrank ℚ K < Module.finrank ℚ (LinearMap.range G)) :
    ∃ c : I → ℚ, D c = 0 ∧ G c ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hk : LinearMap.ker D ≤ LinearMap.ker G := by
    intro c hc
    exact LinearMap.mem_ker.mpr (hn c (LinearMap.mem_ker.mp hc))
  have hker := Submodule.finrank_mono hk
  have hD := D.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  have hb := (LinearMap.range D).finrank_le
  omega

/-- The general source law requires only a large-rank mixed receipt, not
independent orthogonal tags, nor even a square invertible read matrix.
F is formed from a genuine native cycle repair, so the resulting
original witness is an actual native cycle. -/
theorem native_source_of_mixed_receipt
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (nativeRepair : Y →ₗ[ℚ] A)
    (M : J → I → ℚ)
    (e : I → X →ₗ[ℚ] Y) (r : J → Y →ₗ[ℚ] X)
    (R : J → A →ₗ[ℚ] A0)
    (hnat : ∀ j a, cl0 (R j a) = r j (cl a))
    (hM : ∀ j i x, r j (e i x) = M j i • x)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hglue : ∀ y, y - E y = cl (nativeRepair y) + B (C y))
    (hret : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hwidth : Module.finrank ℚ K < Module.finrank ℚ (LinearMap.range (receipt M)))
    (x : X) :
    ∃ (c : I → ℚ) (j : J) (z : Y),
      receipt M c j ≠ 0 ∧ C z = 0 ∧
      cl0 ((receipt M c j)⁻¹ • R j (nativeRepair z)) = x := by
  classical
  obtain ⟨S,hS⟩ := (((LinearMap.id : Y →ₗ[ℚ] Y) - E)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hret)
  let D := C.comp (S.comp (targetWave e x))
  obtain ⟨c,hc,hMne⟩ := collision_with_surviving_receipt D (receipt M) hwidth
  have hj : ∃ j, receipt M c j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hMne (funext hn)
  obtain ⟨j,hj⟩ := hj
  let z := S (targetWave e x c)
  have hcz : C z = 0 := hc
  have hz : z - E z = targetWave e x c := DFunLike.congr_fun hS (targetWave e x c)
  have hF : cl (nativeRepair z) = targetWave e x c := by
    rw [hglue,hcz,map_zero,add_zero] at hz
    exact hz
  refine ⟨c,j,z,hj,hcz,?_⟩
  rw [map_smul,hnat,hF,mixed_wave_read M e r hM,smul_smul,inv_mul_cancel₀ hj,one_smul]

/-- The strongest finite-jet form: no invertible return is needed.
The terminal error has a genuine native repair, while the earlier
errors all pass through the SAME finite interface. Mixed receipt
rank, not perfect tag count, forces a nonzero native read. -/
theorem native_source_of_mixed_eventual_jet
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (nativeRepair terminalRepair : Y →ₗ[ℚ] A)
    (M : J → I → ℚ)
    (e : I → X →ₗ[ℚ] Y) (r : J → Y →ₗ[ℚ] X)
    (R : J → A →ₗ[ℚ] A0)
    (hnat : ∀ j a, cl0 (R j a) = r j (cl a))
    (hM : ∀ j i x, r j (e i x) = M j i • x)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hglue : ∀ y, y - E y = cl (nativeRepair y) + B (C y))
    (n : ℕ) (htail : ∀ y, cl (terminalRepair y) = (E ^ n) y)
    (hwidth : Module.finrank ℚ K < Module.finrank ℚ (LinearMap.range (receipt M)))
    (x : X) :
    ∃ (c : I → ℚ) (j : J) (z : Y),
      receipt M c j ≠ 0 ∧ C z = 0 ∧
      z = ∑ l ∈ Finset.range n, (E ^ l) (targetWave e x c) ∧
      cl0 ((receipt M c j)⁻¹ • R j
        (nativeRepair z + terminalRepair (targetWave e x c))) = x := by
  classical
  let S : Y →ₗ[ℚ] Y := ∑ l ∈ Finset.range n, E ^ l
  let D := C.comp (S.comp (targetWave e x))
  obtain ⟨c,hc,hMne⟩ := collision_with_surviving_receipt D (receipt M) hwidth
  have hj : ∃ j, receipt M c j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hMne (funext hn)
  obtain ⟨j,hj⟩ := hj
  let v := targetWave e x c
  let z := S v
  have hcz : C z=0 := hc
  have hz : z = ∑ l ∈ Finset.range n, (E ^ l) v := by simp [z,S,LinearMap.sum_apply]
  have ht := GSTOwnerExoticGluing.finite_jet_telescoping E n v
  rw [← hz,hglue,hcz,map_zero,add_zero] at ht
  have hF : cl (nativeRepair z + terminalRepair v) = v := by
    rw [map_add,ht,htail]
    abel
  refine ⟨c,j,z,hj,hcz,hz,?_⟩
  rw [map_smul,hnat,hF]
  change (receipt M c j)⁻¹ • r j (targetWave e x c) = x
  rw [mixed_wave_read M e r hM,smul_smul,inv_mul_cancel₀ hj,one_smul]

#print axioms collision_with_surviving_receipt
#print axioms native_source_of_mixed_receipt
#print axioms native_source_of_mixed_eventual_jet
end GSTOwnerExoticMixedReceipt
