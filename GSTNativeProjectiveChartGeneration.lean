import GSTNativeProjectiveJetPadding

/-! Exact generation of each projective degree-zero chart by its genuine
homogeneous coordinate ratios.  The ambient ring is not replaced by a
formal polynomial model: the evaluation map lands in the actual
homogeneous localization and is proved surjective. -/
namespace GSTNativeProjectiveChartGeneration
open MvPolynomial GSTNativeProjectiveJetPadding
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [CommRing K]

noncomputable def degreeZeroC : K →+* grade (σ:=σ) (K:=K) 0 where
  toFun k := ⟨C k, isHomogeneous_C σ k⟩
  map_one' := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

noncomputable def chartScalar (a : σ) : K →+* Chart (K:=K) a :=
  (HomogeneousLocalization.fromZeroRingHom _ (Submonoid.powers (X a))).comp degreeZeroC

noncomputable def ratio (a j : σ) : Chart (K:=K) a :=
  frac a 1 (X j) (isHomogeneous_X K j)

noncomputable def chartEval (a : σ) : MvPolynomial σ K →+* Chart (K:=K) a :=
  MvPolynomial.eval₂Hom (chartScalar a) (ratio a)

theorem chartScalar_val (a : σ) (k : K) :
    (chartScalar a k).val = algebraMap (MvPolynomial σ K) (Loc (K:=K) a) (C k) := by
  change (frac a 0 (C k) (isHomogeneous_C σ k)).val = _
  rw [frac_val,pow_zero,mul_one]

theorem ratio_val (a j : σ) :
    (ratio (K:=K) a j).val = invAxis (K:=K) a *
       algebraMap (MvPolynomial σ K) (Loc (K:=K) a) (X j) := by
  rw [ratio,frac_val,pow_one,mul_comm]

theorem chartEval_homogeneous (a : σ) (d : ℕ) (p : MvPolynomial σ K)
    (hp : p.IsHomogeneous d) :
    chartEval a p = frac a d p hp := by
  apply HomogeneousLocalization.val_injective
  let M := algebraMap (MvPolynomial σ K) (Loc (K:=K) a)
  let u := invAxis (K:=K) a
  let V := algebraMap (Chart (K:=K) a) (Loc (K:=K) a)
  change V (MvPolynomial.eval₂Hom (chartScalar a) (ratio a) p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hv : V.comp (chartScalar a) = M.comp C := by
    ext k
    exact chartScalar_val a k
  have hr : (fun j => V (ratio a j)) = fun j => u * M (X j) := by
    funext j
    exact ratio_val a j
  rw [hv,hr,homogeneous_scaled_eval p d hp]
  have he : MvPolynomial.eval₂Hom (M.comp C) (fun j => M (X j)) = M := by
    ext <;> simp
  rw [he,frac_val]
  exact mul_comm _ _

theorem chartEval_surjective (a : σ) :
    Function.Surjective (chartEval (K:=K) a) := by
  intro y
  obtain ⟨d,p,hp,hy⟩ := HomogeneousLocalization.Away.mk_surjective
    (grade (σ:=σ) (K:=K)) (isHomogeneous_X K a) y
  have h : p.IsHomogeneous d := by
    change p.IsHomogeneous (d • (1 : ℕ)) at hp
    simpa using hp
  refine ⟨p,?_⟩
  rw [chartEval_homogeneous a d p h]
  exact hy

end GSTNativeProjectiveChartGeneration

#print axioms GSTNativeProjectiveChartGeneration.chartEval_surjective
