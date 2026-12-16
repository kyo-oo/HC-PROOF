import GSTOwnerExoticPairCollision

/-!
# GST observable seam, native correction and joint-rank test

Only the boundary visible to the selected original-X read matters.
A repair may be supplied on the target's finite N-hole packet space,
not the whole auxiliary Hodge fiber. No ambient finite rank, global
native inverse, or surjectivity of the cycle-class map is presumed.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticObservableSeam
open GSTOwnerExoticMixedReceipt GSTOwnerDefectAmplification

section JointRank
variable {C K L : Type*}
  [AddCommGroup C] [Module ℚ C] [FiniteDimensional ℚ C]
  [AddCommGroup K] [Module ℚ K] [AddCommGroup L] [Module ℚ L]

/-- The exact finite packet test works even if the seam and readout
codomains have infinite dimension. It compares the joint observation,
not the width of an artificially chosen ambient boundary space. -/
theorem survives_iff_joint_rank
    (D : C →ₗ[ℚ] K) (G : C →ₗ[ℚ] L) :
    (∃ c, D c = 0 ∧ G c ≠ 0) ↔
      Module.finrank ℚ (LinearMap.range D) <
        Module.finrank ℚ (LinearMap.range (D.prod G)) := by
  classical
  have hd := D.finrank_range_add_finrank_ker
  have hp := (D.prod G).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (D.prod G) ≤ LinearMap.ker D := by
    intro c hc
    exact LinearMap.mem_ker.mpr
      (congrArg Prod.fst (LinearMap.mem_ker.mp hc))
  constructor
  · rintro ⟨c,hc,hg⟩
    have hneq : LinearMap.ker (D.prod G) ≠ LinearMap.ker D := by
      intro heq
      have hmem : c ∈ LinearMap.ker (D.prod G) := by
        rw [heq]
        exact LinearMap.mem_ker.mpr hc
      exact hg (congrArg Prod.snd (LinearMap.mem_ker.mp hmem))
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hk hneq)
    omega
  · intro h
    by_contra hn
    push Not at hn
    have hrev : LinearMap.ker D ≤ LinearMap.ker (D.prod G) := by
      intro c hc
      exact LinearMap.mem_ker.mpr (Prod.ext
        (LinearMap.mem_ker.mp hc) (hn c (LinearMap.mem_ker.mp hc)))
    have heq := le_antisymm hk hrev
    rw [heq] at hp
    omega

/-- This weaker sufficient condition uses actual seam rank, and
does not require a finite-dimensional ambient seam. -/
theorem survives_of_visible_rank
    (D : C →ₗ[ℚ] K) (G : C →ₗ[ℚ] L)
    (h : Module.finrank ℚ (LinearMap.range D) <
      Module.finrank ℚ (LinearMap.range G)) :
    ∃ c, D c = 0 ∧ G c ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hk : LinearMap.ker D ≤ LinearMap.ker G := by
    intro c hc
    exact LinearMap.mem_ker.mpr (hn c (LinearMap.mem_ker.mp hc))
  have hker := Submodule.finrank_mono hk
  have hd := D.finrank_range_add_finrank_ker
  have hg := G.finrank_range_add_finrank_ker
  omega
end JointRank

section Source
variable {X Y K A A0 I J : Type*}
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup K] [Module ℚ K] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup A0] [Module ℚ A0] [Fintype I] [DecidableEq I] [Fintype J]

/-- Packet-by-packet local gluing. A source on an accepted boundary
direction is needed only AFTER the selected native readback. The
auxiliary boundary class itself may remain unrepresented. -/
theorem native_birth_of_observable_collision
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (M : J → I → ℚ) (e : I → X →ₗ[ℚ] Y)
    (r : J → Y →ₗ[ℚ] X) (R : J → A →ₗ[ℚ] A0)
    (hnat : ∀ j a, cl0 (R j a) = r j (cl a))
    (hM : ∀ j i x, r j (e i x) = M j i • x)
    (x : X) (j : J)
    (F : (I → ℚ) → A) (B : K →ₗ[ℚ] Y)
    (D : (I → ℚ) →ₗ[ℚ] K) (W : Submodule ℚ K)
    (hglue : ∀ c, targetWave e x c = cl (F c) + B (D c))
    (hrepair : ∀ k ∈ W, ∃ z : A0, cl0 z = r j (B k))
    (c : I → ℚ) (hc : D c ∈ W) (hr : receipt M c j ≠ 0) :
    ∃ z : A0, cl0 z = r j (B (D c)) ∧
      cl0 ((receipt M c j)⁻¹ • (R j (F c) + z)) = x := by
  obtain ⟨z,hz⟩ := hrepair (D c) hc
  refine ⟨z,hz,?_⟩
  rw [map_smul,map_add,hnat,hz,← map_add,← hglue,
    mixed_wave_read M e r hM,smul_smul,inv_mul_cancel₀ hr,one_smul]

/-- Joint rank after quotienting only the already repairable boundary.
It suffices to find ONE read with a nonzero row on that quotient-kernel.
The boundary allowed here may have arbitrarily many other dimensions. -/
theorem native_birth_of_observable_joint_rank
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (M : J → I → ℚ) (e : I → X →ₗ[ℚ] Y)
    (r : J → Y →ₗ[ℚ] X) (R : J → A →ₗ[ℚ] A0)
    (hnat : ∀ j a, cl0 (R j a) = r j (cl a))
    (hM : ∀ j i x, r j (e i x) = M j i • x)
    (x : X) (j : J)
    (F : (I → ℚ) → A) (B : K →ₗ[ℚ] Y)
    (D : (I → ℚ) →ₗ[ℚ] K) (W : Submodule ℚ K)
    (hglue : ∀ c, targetWave e x c = cl (F c) + B (D c))
    (hrepair : ∀ k ∈ W, ∃ z : A0, cl0 z = r j (B k))
    (row : (I → ℚ) →ₗ[ℚ] ℚ)
    (hrow : ∀ c, row c = receipt M c j)
    (hrank : Module.finrank ℚ (LinearMap.range (W.mkQ.comp D)) <
      Module.finrank ℚ (LinearMap.range ((W.mkQ.comp D).prod row))) :
    ∃ (c : I → ℚ) (z : A0), D c ∈ W ∧ receipt M c j ≠ 0 ∧
      cl0 z = r j (B (D c)) ∧
      cl0 ((receipt M c j)⁻¹ • (R j (F c) + z)) = x := by
  obtain ⟨c,hc,hr⟩ := (survives_iff_joint_rank (W.mkQ.comp D) row).mpr hrank
  have hw : D c ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hc
  rw [hrow] at hr
  obtain ⟨z,hz,hx⟩ := native_birth_of_observable_collision
    cl cl0 M e r R hnat hM x j F B D W hglue hrepair c hw hr
  exact ⟨c,z,hw,hr,hz,hx⟩

/-- Exact rank obstruction after every available read-specific repair
has been removed. On a non-native target the remaining seam profile
has precisely the same kernel as the scalar receipt. This is a useful
adversarial check on any proposed geometric repair. -/
theorem missing_target_exact_observable_kernel
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (M : J → I → ℚ) (e : I → X →ₗ[ℚ] Y)
    (r : J → Y →ₗ[ℚ] X) (R : J → A →ₗ[ℚ] A0)
    (hnat : ∀ j a, cl0 (R j a) = r j (cl a))
    (hM : ∀ j i x, r j (e i x) = M j i • x)
    (x : X) (j : J)
    (F : (I → ℚ) → A) (B : K →ₗ[ℚ] Y) (D : (I → ℚ) →ₗ[ℚ] K)
    (hglue : ∀ c, targetWave e x c = cl (F c) + B (D c))
    (hx : x ∉ LinearMap.range cl0)
    (row : (I → ℚ) →ₗ[ℚ] ℚ)
    (hrow : ∀ c, row c = receipt M c j) :
    LinearMap.ker (((LinearMap.range cl0).comap (r j ∘ₗ B)).mkQ.comp D) =
      LinearMap.ker row := by
  ext c
  have heq : receipt M c j • x = cl0 (R j (F c)) + r j (B (D c)) := by
    rw [← mixed_wave_read M e r hM, hglue,map_add,hnat]
  constructor
  · intro hc
    by_contra hn
    have hn' : receipt M c j ≠ 0 := by
      intro hzero
      exact hn (LinearMap.mem_ker.mpr ((hrow c).trans hzero))
    have hboundary' : D c ∈ (LinearMap.range cl0).comap (r j ∘ₗ B) :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hc)
    have hboundary : r j (B (D c)) ∈ LinearMap.range cl0 := hboundary'
    have htotal : receipt M c j • x ∈ LinearMap.range cl0 := by
      rw [heq]
      exact Submodule.add_mem _ ⟨_,rfl⟩ hboundary
    apply hx
    have hh := (LinearMap.range cl0).smul_mem (receipt M c j)⁻¹ htotal
    simpa [smul_smul,inv_mul_cancel₀ hn'] using hh
  · intro hc
    have hz : receipt M c j = 0 := (hrow c).symm.trans (LinearMap.mem_ker.mp hc)
    rw [hz,zero_smul] at heq
    have hb : r j (B (D c)) = - cl0 (R j (F c)) := by
      rw [eq_neg_iff_add_eq_zero,add_comm]
      exact heq.symm
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change r j (B (D c)) ∈ LinearMap.range cl0
    rw [hb]
    exact Submodule.neg_mem _ ⟨_,rfl⟩
end Source

#print axioms survives_iff_joint_rank
#print axioms survives_of_visible_rank
#print axioms native_birth_of_observable_collision
#print axioms native_birth_of_observable_joint_rank
#print axioms missing_target_exact_observable_kernel
end GSTOwnerExoticObservableSeam
