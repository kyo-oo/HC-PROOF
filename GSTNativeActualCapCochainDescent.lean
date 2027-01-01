import GSTNativeActualCapDifferential
import Mathlib.Tactic.Ring
noncomputable section
namespace GSTNativeActualCapCochainDescent
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration GSTNativeActualCapPort GSTNativeActualCapDifferential

theorem capGen_add_cochain (X : TopCat) (n k r : ℕ) (h : k+r ≤ n)
    (β γ : (singularChainsOf X).X r →ₗ[ℚ] ℚ) (z : (singularChainsOf X).X n) :
    capGen X n k r h (β+γ) z = capGen X n k r h β z + capGen X n k r h γ z := by
  obtain ⟨b,hb⟩ := chain_expansion X n z
  rw [hb]
  simp only [map_sum,map_smul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [capGen_basis, LinearMap.add_apply, add_smul, smul_add]

theorem capCoboundary_on_cycle (X : TopCat) (k s : ℕ)
    (lc : (singularChainsOf X).X s →ₗ[ℚ] ℚ)
    (z : (singularChainsOf X).X (k+s+1))
    (hz : (singularChainsOf X).d (k+s+1) (k+s) z = 0) :
    capPort X k (s+1) (lc.comp ((singularChainsOf X).d (s+1) s).hom) z =
      (singularChainsOf X).d (k+1) k
        ((-((-1:ℚ)^k)) • capPort X (k+1) s lc (chainDegreeCast X (by omega) z)) := by
  have h := capPort_differential X k s lc z
  rw [hz,map_zero,zero_sub] at h
  rw [map_smul]
  have hs : ((-1:ℚ)^k)*((-1:ℚ)^k)=1 := by
    rw [← mul_pow]
    norm_num
  have hh := congrArg (fun w : (singularChainsOf X).X k => ((-1:ℚ)^k) • w) h
  rw [smul_neg,smul_smul,hs,one_smul] at hh
  rw [neg_smul]
  exact hh.symm

theorem capCohomologous_same_mod_boundary (X : TopCat) (k s : ℕ)
    (β γ : (singularChainsOf X).X (s+1) →ₗ[ℚ] ℚ)
    (lc : (singularChainsOf X).X s →ₗ[ℚ] ℚ)
    (hβ : β=γ+lc.comp ((singularChainsOf X).d (s+1) s).hom)
    (z : (singularChainsOf X).X (k+s+1))
    (hz : (singularChainsOf X).d (k+s+1) (k+s) z=0) :
    capPort X k (s+1) β z - capPort X k (s+1) γ z ∈
      LinearMap.range ((singularChainsOf X).d (k+1) k).hom := by
  subst β
  have h := capGen_add_cochain X (k+s+1) k (s+1) le_rfl γ
    (lc.comp ((singularChainsOf X).d (s+1) s).hom) z
  have ht (u : (singularChainsOf X).X (s+1) →ₗ[ℚ] ℚ) :
      capGen X (k+s+1) k (s+1) le_rfl u z = capPort X k (s+1) u z := by
    exact DFunLike.congr_fun (capGen_eq_capPort X k (s+1) u) z
  simp only [ht] at h
  rw [h,add_sub_cancel_left,capCoboundary_on_cycle X k s lc z hz]
  exact LinearMap.mem_range_self _ _

theorem equal_class_cap_mod_boundary (X : TopCat) (k s : ℕ)
    (β γ : cocycles X (s+1))
    (hβ : classOfCocycle X (s+1) β = classOfCocycle X (s+1) γ)
    (z : (singularChainsOf X).X (k+s+1))
    (hz : (singularChainsOf X).d (k+s+1) (k+s) z=0) :
    capPort X k (s+1) (cochainRead X (s+1) β) z -
      capPort X k (s+1) (cochainRead X (s+1) γ) z ∈
      LinearMap.range ((singularChainsOf X).d (k+1) k).hom := by
  have hzero : classOfCocycle X (s+1) (β-γ)=0 := by rw [map_sub,hβ,sub_self]
  obtain ⟨ψ,hψ⟩ := (class_zero_iff_boundary X (s+1) (β-γ)).mp hzero
  have he : ModuleCat.Hom.hom (dualShortComplex X (s+1)).f ψ = (β-γ).val :=
    congrArg Subtype.val hψ
  let ψ0 : (singularCochainsOf X).X ((ComplexShape.up ℕ).prev (s+1)) := ψ
  have he' : (singularCochainsOf X).d ((ComplexShape.up ℕ).prev (s+1)) (s+1) ψ0 = (β-γ).val := he
  have hex : ∃ lc : (singularChainsOf X).X s →ₗ[ℚ] ℚ,
      cochainRead X (s+1) (β-γ)=lc.comp ((singularChainsOf X).d (s+1) s).hom := by
    let lc : (singularChainsOf X).X ((ComplexShape.up ℕ).prev (s+1)) →ₗ[ℚ] ℚ := ψ0.hom
    have hc : cochainRead X (s+1) (β-γ)=lc.comp ((singularChainsOf X).d (s+1) ((ComplexShape.up ℕ).prev (s+1))).hom := by
      ext c
      rw [cochainRead_apply,←he']
      exact dual_eval X ((ComplexShape.up ℕ).prev (s+1)) (s+1) ψ0 c
    have hex' : ∃ u : (singularChainsOf X).X ((ComplexShape.up ℕ).prev (s+1)) →ₗ[ℚ] ℚ,
      cochainRead X (s+1) (β-γ)=u.comp ((singularChainsOf X).d (s+1) ((ComplexShape.up ℕ).prev (s+1))).hom := ⟨lc,hc⟩
    rw [CochainComplex.prev_nat_succ] at hex'
    exact hex' 
  obtain ⟨lc,hlc⟩:=hex
  have h := capCohomologous_same_mod_boundary X k s (cochainRead X (s+1) β) (cochainRead X (s+1) γ)
    lc (by rw [map_sub] at hlc; exact sub_eq_iff_eq_add'.mp hlc) z hz
  exact h

theorem equal_class_zero_degree (X : TopCat) (β γ : cocycles X 0)
    (hβ : classOfCocycle X 0 β = classOfCocycle X 0 γ) :
    cochainRead X 0 β=cochainRead X 0 γ := by
  have hzero : classOfCocycle X 0 (β-γ)=0 := by rw [map_sub,hβ,sub_self]
  have hprev : (ComplexShape.up ℕ).prev 0=0 := by simp
  have hdz : (singularChainsOf X).d 0 ((ComplexShape.up ℕ).prev 0)=0 := by
    rw [hprev]
    exact (singularChainsOf X).shape 0 0 (by decide)
  ext c
  let z : cycles X 0 := ⟨c,by change (singularChainsOf X).d 0 ((ComplexShape.up ℕ).prev 0) c=0; rw [hdz]; rfl⟩
  have h := boundary_blind X 0 (β-γ) hzero z
  rw [map_sub,LinearMap.sub_apply] at h
  exact sub_eq_zero.mp h

#print axioms equal_class_zero_degree
#print axioms equal_class_cap_mod_boundary
#print axioms capCoboundary_on_cycle
#print axioms capCohomologous_same_mod_boundary
end GSTNativeActualCapCochainDescent
