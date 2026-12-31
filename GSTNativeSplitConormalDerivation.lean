import GSTNativeSquareZeroConormal
import GSTNativeConormalDerivations
import Mathlib.LinearAlgebra.Pi

/-! Actual split residue normal derivations: the square-zero native
residual and linear duals of the normal images determine genuine
derivations; these lift to actual full local rows through a Kähler basis. -/
namespace GSTNativeSplitConormalDerivation
open GSTNativeSquareZeroConormal
open scoped BigOperators

section Dual
variable {F Q I : Type*} [Field F] [AddCommGroup Q] [Module F Q]
 [Fintype I] [DecidableEq I]
theorem dual_rows (v : I → Q) (hv : LinearIndependent F v) :
    ∃ d : I → Q →ₗ[F] F, ∀ i j, d i (v j) = if i=j then 1 else 0 := by
  classical
  let f := Fintype.linearCombination F v
  have hf : Function.Injective f := linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  obtain ⟨G,hG⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun i => (LinearMap.proj i).comp G, ?_⟩
  intro i j
  have hj : f (Pi.single j 1)=v j := by simp [f,Fintype.linearCombination_apply]
  have he : G (v j)=Pi.single j 1 := by
    rw [← hj]
    exact congrArg (fun g : (I → F) →ₗ[F] (I → F) => g (Pi.single j 1)) hG
  change G (v j) i = _
  rw [he]
  simp [Pi.single_apply]
end Dual

section Split
variable {K R Q F : Type*} [CommRing K] [CommRing R] [CommRing Q] [Field F]
 [Algebra K R] [Algebra K Q] [Algebra K F] [Algebra F Q] [Algebra R F]
 [IsScalarTower K F Q] [IsScalarTower K R F]

noncomputable def splitResidualDerivation (q : R →ₐ[K] Q) (p : Q →ₐ[K] F)
    (hs : ∀ y, p (algebraMap F Q y)=y)
    (hread : ∀ x, p (q x)=algebraMap R F x)
    (hn : (RingHom.ker p.toRingHom)^2=⊥) (L : Q →ₗ[F] F) : Derivation K R F where
  toLinearMap := (L.restrictScalars K).comp
    (q.toLinearMap - (((IsScalarTower.toAlgHom K F Q).comp p).comp q).toLinearMap)
  map_one_eq_zero' := by
    change L (q 1 - algebraMap F Q (p (q 1))) = 0
    simp
  leibniz' a b := by
    change L (normalResidual q.toRingHom p.toRingHom (algebraMap F Q) (a*b)) =
      a • L (normalResidual q.toRingHom p.toRingHom (algebraMap F Q) b) +
      b • L (normalResidual q.toRingHom p.toRingHom (algebraMap F Q) a)
    rw [normalResidual_leibniz _ _ _ hs hn,map_add]
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul]
    change p (q a) • L (normalResidual q.toRingHom p.toRingHom (algebraMap F Q) b) +
      p (q b) • L (normalResidual q.toRingHom p.toRingHom (algebraMap F Q) a) = _
    rw [hread,hread]
    simp [Algebra.smul_def]

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem split_normal_derivations (q : R →ₐ[K] Q) (p : Q →ₐ[K] F)
    (hs : ∀ y, p (algebraMap F Q y)=y)
    (hread : ∀ x, p (q x)=algebraMap R F x)
    (hn : (RingHom.ker p.toRingHom)^2=⊥) (x : I → R)
    (hx : ∀ i, p (q (x i))=0)
    (hi : LinearIndependent F (fun i => q (x i))) :
    ∃ D : I → Derivation K R F, ∀ i j, D i (x j)=if i=j then 1 else 0 := by
  obtain ⟨L,hL⟩ := dual_rows _ hi
  refine ⟨fun i => splitResidualDerivation q p hs hread hn (L i),?_⟩
  intro i j
  change L i (q (x j) - algebraMap F Q (p (q (x j)))) = _
  rw [hx,map_zero,sub_zero]
  exact hL i j
end Split

section Local
variable {K R I J : Type*} [CommRing K] [CommRing R] [Algebra K R] [IsLocalRing R]
 [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem lift_reduced_normal_derivations
    (b : Module.Basis J R (KaehlerDifferential K R)) (x : I → R)
    (D : I → Derivation K R (IsLocalRing.ResidueField R))
    (hD : ∀ i k, D i (x k)=if i=k then 1 else 0) :
    ∃ δ : I → Derivation K R R, ∀ i k,
      IsLocalRing.residue R (δ i (x k))=if i=k then 1 else 0 := by
  apply GSTNativeConormalDerivations.native_conormal_derivations b x
    (fun i j => (D i).liftKaehlerDifferential (b j))
  intro i k
  let v := KaehlerDifferential.D K R (x k)
  have hv : (∑ j, b.coord j v • b j)=v := by
    simpa only [Module.Basis.coord_apply] using b.sum_repr v
  calc
    _ = ∑ j, (D i).liftKaehlerDifferential (b.coord j v • b j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
      change (D i).liftKaehlerDifferential (b j) * IsLocalRing.residue R (b.coord j v) =
        IsLocalRing.residue R (b.coord j v) * (D i).liftKaehlerDifferential (b j)
      exact mul_comm _ _
    _ = (D i).liftKaehlerDifferential (∑ j, b.coord j v • b j) := by rw [map_sum]
    _ = (D i).liftKaehlerDifferential v := by rw [hv]
    _ = _ := (Derivation.liftKaehlerDifferential_comp_D (D i) (x k)).trans (hD i k)
end Local
end GSTNativeSplitConormalDerivation
