import GSTNativeActualCapNaturality

/-! Genuine boundary of each actual singular simplex expressed in the
same coproduct coordinates used by the new native cap port. No abstract
boundary oracle or independently supplied class map. -/
noncomputable section
namespace GSTNativeActualCapBoundaryBasis
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration
open GSTNativeActualCapNaturality
open scoped BigOperators

def actualFace (X : TopCat) (n : ℕ) (i : Fin (n+2))
    (s : Simplex X (n+1)) : Simplex X n :=
  (TopCat.toSSet.obj X).map (SimplexCategory.δ i).op s

def simplicialModule (X : TopCat) : SimplicialObject (ModuleCat ℚ) :=
  ((Limits.sigmaConst ⋙ SimplicialObject.whiskering (Type 0) (ModuleCat ℚ)).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.toSSet.obj X)

theorem actual_boundary_ι (X : TopCat) (n : ℕ) (s : Simplex X (n+1)) :
    Sigma.ι (fun _ : Simplex X (n+1) => ModuleCat.of ℚ ℚ) s ≫
        (singularChainsOf X).d (n+1) n =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val •
        Sigma.ι (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) (actualFace X n i s) := by
  rw [show (singularChainsOf X).d (n+1) n =
    (AlternatingFaceMapComplex.obj (simplicialModule X)).d (n+1) n from rfl,
    AlternatingFaceMapComplex.obj_d_eq]
  refine (Preadditive.comp_sum _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  have key : Sigma.ι (fun _ : Simplex X (n+1) => ModuleCat.of ℚ ℚ) s ≫ (simplicialModule X).δ i =
      Sigma.ι (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) (actualFace X n i s) := by
    simp [simplicialModule, SimplicialObject.whiskering,Limits.sigmaConst,actualFace,SimplicialObject.δ]
  exact (Preadditive.comp_zsmul _ _ _).trans (congrArg ((-1:ℤ)^i.val • ·) key)

theorem actual_boundary_basis (X : TopCat) (n : ℕ) (s : Simplex X (n+1)) :
    (singularChainsOf X).d (n+1) n (simplexChain X (n+1) s) =
      ∑ i : Fin (n+2), (-1:ℚ)^i.val • simplexChain X n (actualFace X n i s) := by
  simp_rw [simplexChain_ι]
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (actual_boundary_ι X n s)) (1:ℚ)
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply] at h
  refine h.trans ?_
  have hsum := ModuleCat.hom_sum (fun i : Fin (n+2) => (-1:ℤ)^i.val •
        Sigma.ι (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) (actualFace X n i s)) Finset.univ
  have step1 := congrArg (fun g => g (1:ℚ)) hsum
  have hsa := LinearMap.sum_apply Finset.univ (fun i : Fin (n+2) =>
      ((-1:ℤ)^i.val • Sigma.ι (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) (actualFace X n i s)).hom) (1:ℚ)
  refine step1.trans (hsa.trans ?_)
  apply Finset.sum_congr rfl
  intro i hi
  rw [ModuleCat.hom_zsmul,LinearMap.smul_apply]
  rw [← Int.cast_smul_eq_zsmul ℚ ((-1:ℤ)^i.val)]
  congr 1
  push_cast
  ring

#print axioms actual_boundary_basis
end GSTNativeActualCapBoundaryBasis
