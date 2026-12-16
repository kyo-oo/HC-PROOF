import GSTOwnerNumericalVisibleFold

/-!
# Permanent residual amplification through independent cardinal tags

The result uses the genuine source-stable embed/read maps. It amplifies
a nonzero original defect, rather than assuming its source exists.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerDefectAmplification

variable {X Y I : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Fintype I] [DecidableEq I]

/-- The algebraic-source subspaces are preserved by the independent
geometric embedding and readback maps. Their quotient maps retain
the root Kronecker-delta equations. -/
theorem quotient_tag_delta
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i))
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (i j : I) (x : X ⧸ U) :
    (W.mapQ U (r i) (hr i)) ((U.mapQ W (e j) (he j)) x) =
      if i=j then x else 0 := by
  obtain ⟨a,rfl⟩ := U.mkQ_surjective x
  change U.mkQ (r i (e j a)) = if i=j then U.mkQ a else 0
  rw [hδ]
  split <;> simp

/-- All separately readable native residual coordinates form a genuine
injective map into the auxiliary residual space. -/
def quotientEmbed
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (he : ∀ i, U ≤ W.comap (e i)) :
    (I → X ⧸ U) →ₗ[ℚ] (Y ⧸ W) where
  toFun x := ∑ i : I, (U.mapQ W (e i) (he i)) (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem quotientEmbed_read
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i))
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (x : I → X ⧸ U) (i : I) :
    (W.mapQ U (r i) (hr i)) (quotientEmbed U W e he x) = x i := by
  simp only [quotientEmbed, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    quotient_tag_delta U W e r he hr hδ]
  simp

theorem quotientEmbed_injective
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i))
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0) :
    Function.Injective (quotientEmbed U W e he) := by
  intro x y h
  funext i
  have hxy := congrArg (W.mapQ U (r i) (hr i)) h
  simpa only [quotientEmbed_read U W e r he hr hδ] using hxy

theorem defect_rank_amplification [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i))
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0) :
    Fintype.card I * Module.finrank ℚ (X ⧸ U) ≤
      Module.finrank ℚ (Y ⧸ W) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (quotientEmbed_injective U W e r he hr hδ)
  simpa [Module.finrank_pi_fintype] using h

/-- One coarse rank bound, smaller than the tag count, forces every
source on the original chart; no target-dependent witness is assumed. -/
theorem original_sources_of_coarse_defect [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i))
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (hsmall : Module.finrank ℚ (Y ⧸ W) < Fintype.card I) :
    U = ⊤ := by
  have h := defect_rank_amplification U W e r he hr hδ
  have hz : Module.finrank ℚ (X ⧸ U) = 0 := by
    by_contra hn
    have hp : 1 ≤ Module.finrank ℚ (X ⧸ U) := Nat.one_le_iff_ne_zero.mpr hn
    exact (lt_irrefl (Fintype.card I)) (calc
      Fintype.card I = Fintype.card I * 1 := by simp
      _ ≤ Fintype.card I * Module.finrank ℚ (X ⧸ U) := Nat.mul_le_mul_left _ hp
      _ < Fintype.card I := h.trans_lt hsmall)
  haveI : Subsingleton (X ⧸ U) := Module.finrank_zero_iff.mp hz
  ext x
  constructor
  · intro hx; trivial
  · intro hx
    exact (Submodule.Quotient.mk_eq_zero U).mp (Subsingleton.elim (U.mkQ x) 0)

/-- Complete independent tag charts give the exact quotient direct sum,
not just a lower bound on the defect. -/
theorem quotientEmbed_surjective
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i))
    (hr : ∀ i, W ≤ U.comap (r i))
    (hrec : ∀ y, (∑ i : I, e i (r i y))=y) :
    Function.Surjective (quotientEmbed U W e he) := by
  intro y
  obtain ⟨a,rfl⟩ := W.mkQ_surjective y
  refine ⟨fun i => (W.mapQ U (r i) (hr i)) (W.mkQ a),?_⟩
  change (∑ i : I, W.mkQ (e i (r i a))) = W.mkQ a
  rw [← map_sum, hrec]

theorem exact_defect_rank_of_complete_tags [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i))
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (hrec : ∀ y, (∑ i : I, e i (r i y))=y) :
    Module.finrank ℚ (Y ⧸ W) =
      Fintype.card I * Module.finrank ℚ (X ⧸ U) := by
  let E := LinearEquiv.ofBijective (quotientEmbed U W e he)
    ⟨quotientEmbed_injective U W e r he hr hδ,
      quotientEmbed_surjective U W e r he hr hrec⟩
  simpa [Module.finrank_pi_fintype] using E.finrank_eq.symm

section DirectBirth

/-- A target-specific cardinal wave, formed without assuming that the
original target has any algebraic source. -/
def targetWave (e : I → X →ₗ[ℚ] Y) (x : X) : (I → ℚ) →ₗ[ℚ] Y where
  toFun c := ∑ i, c i • e i x
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' q c := by simp [mul_smul, Finset.smul_sum]

theorem targetWave_read
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (x : X) (c : I → ℚ) (i : I) :
    r i (targetWave e x c) = c i • x := by
  simp only [targetWave, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hδ]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- Direct residual-wave collision: a global rank defect smaller than
the cardinal tag count forces a NONZERO signed combination of a
target's tags into the existing auxiliary algebraic source sector.
Its readout, divided by one nonzero coefficient, is the desired
original source. No original target source is used to form the wave. -/
theorem direct_source_birth_of_tag_collision [FiniteDimensional ℚ Y]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (hsmall : Module.finrank ℚ (Y ⧸ W) < Fintype.card I)
    (x : X) :
    ∃ (c : I → ℚ) (i : I),
      c i ≠ 0 ∧ targetWave e x c ∈ W ∧
        x = (c i)⁻¹ • r i (targetWave e x c) ∧ x ∈ U := by
  classical
  let F := W.mkQ.comp (targetWave e x)
  have hnoninj : ¬ Function.Injective F := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi] at hdim
    exact (not_lt_of_ge hdim) hsmall
  unfold Function.Injective at hnoninj
  push_neg at hnoninj
  obtain ⟨a,b,hab,habne⟩ := hnoninj
  let c := a-b
  have hc : c≠0 := sub_ne_zero.mpr habne
  have hi : ∃ i, c i≠0 := by
    by_contra hn
    push_neg at hn
    exact hc (funext hn)
  obtain ⟨i,hi⟩ := hi
  have hker : F c=0 := by
    change F (a-b)=0
    rw [map_sub,hab,sub_self]
  have hw : targetWave e x c ∈ W :=
    (Submodule.Quotient.mk_eq_zero W).mp hker
  have hret : x=(c i)⁻¹ • r i (targetWave e x c) := by
    rw [targetWave_read e r hδ,smul_smul,inv_mul_cancel₀ hi,one_smul]
  refine ⟨c,i,hi,hw,hret,?_⟩
  rw [hret]
  exact U.smul_mem _ (hr i hw)

end DirectBirth

section PolarizedReturn

/-- An actual tag embedding with a source-stable adjoint carries an
orthogonal residual to an orthogonal residual, rather than to an
unknown mixture with algebraic directions. -/
theorem residual_orthogonal_tag
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (QX : X →ₗ[ℚ] X →ₗ[ℚ] ℚ) (QY : Y →ₗ[ℚ] Y →ₗ[ℚ] ℚ)
    (e : X →ₗ[ℚ] Y) (r : Y →ₗ[ℚ] X)
    (hr : W ≤ U.comap r)
    (hadj : ∀ x y, QY (e x) y = QX x (r y))
    (x : X) (hx : ∀ u ∈ U, QX x u=0) :
    ∀ w ∈ W, QY (e x) w=0 := by
  intro w hw
  rw [hadj]
  exact hx _ (hr hw)

/-- Exact signed energy on the owner's independently readable cardinal
tags.  This law is a lower bound, not an assumption that the
auxiliary chart has a uniform energy budget. -/
theorem polarized_tag_energy_amplification
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (QX : X →ₗ[ℚ] X →ₗ[ℚ] ℚ) (QY : Y →ₗ[ℚ] Y →ₗ[ℚ] ℚ)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (c : I → ℚ) (C : ℚ)
    (hr : ∀ i, W ≤ U.comap (r i))
    (hadj : ∀ i x y, QY (e i x) y = QX x (r i y))
    (hdiag : ∀ i x, r i (e i x) = c i • x)
    (hoff : ∀ i j, i≠j → ∀ x, r i (e j x) = 0)
    (hc : ∀ i, C ≤ c i)
    (x : X) (hx : ∀ u ∈ U, QX x u=0)
    (hpos : 0 ≤ QX x x) :
    (∀ i w, w ∈ W → QY (e i x) w=0) ∧
    (∀ i j, i≠j → QY (e i x) (e j x)=0) ∧
    (Fintype.card I : ℚ)*C*(QX x x) ≤ ∑ i, QY (e i x) (e i x) := by
  refine ⟨fun i => residual_orthogonal_tag U W QX QY (e i) (r i)
    (hr i) (hadj i) x hx, ?_, ?_⟩
  · intro i j hij
    rw [hadj,hoff _ _ hij,map_zero]
  · have he (i : I) : QY (e i x) (e i x)=c i * QX x x := by
      rw [hadj,hdiag,map_smul,smul_eq_mul]
    calc
      _ = ∑ _i : I, C*(QX x x) := by simp [mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [he]
        exact mul_le_mul_of_nonneg_right (hc i) hpos

end PolarizedReturn

#print axioms defect_rank_amplification
#print axioms original_sources_of_coarse_defect
#print axioms exact_defect_rank_of_complete_tags
#print axioms polarized_tag_energy_amplification
#print axioms direct_source_birth_of_tag_collision

end GSTOwnerDefectAmplification
