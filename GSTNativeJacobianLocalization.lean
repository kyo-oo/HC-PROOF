import GSTNativeProjectiveOverlapJacobian
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.Projective

namespace GSTNativeJacobianLocalization
open GSTNativeJacobianPulse GSTNativeProjectiveOverlapJacobian
open scoped TensorProduct
variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
variable [Module.Projective A Ω[A⁄K]] [Module.Finite A Ω[A⁄K]]

theorem intrinsic_map_etale [Algebra.FormallyEtale A B] (f : A) :
    (intrinsicJacobian (K:=K) f).map (algebraMap A B) =
      intrinsicJacobian (K:=K) (algebraMap A B f) := by
  let ibc := KaehlerDifferential.isBaseChange_of_formallyEtale K A B
  let J := (intrinsicJacobian (K:=K) f).map (algebraMap A B)
  let L := intrinsicJacobian (K:=K) (algebraMap A B f)
  have hd (δ : Derivation K A A) : algebraMap A B (δ f) ∈ L := by
    let D' := (ibc.toDual δ.liftKaehlerDifferential).compDer (KaehlerDifferential.D K B)
    have h := row_mem (algebraMap A B f) (fun δ : Derivation K B B => δ (algebraMap A B f)) D'
    change D' (algebraMap A B f) ∈ L at h
    have e : D' (algebraMap A B f) = algebraMap A B (δ f) := by
      change ibc.toDual δ.liftKaehlerDifferential (KaehlerDifferential.D K B (algebraMap A B f)) = _
      rw [← KaehlerDifferential.map_D K K A B, ibc.toDual_comp_apply, Derivation.liftKaehlerDifferential_comp_D]
    exact e ▸ h
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff.mp hz]
      exact value_mem (algebraMap A B f) (fun δ : Derivation K B B => δ (algebraMap A B f))
    · obtain ⟨δ, rfl⟩ := hz
      exact hd δ
  · apply Ideal.span_le.mpr
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff.mp hz]
      exact Ideal.mem_map_of_mem _ (value_mem f (fun δ : Derivation K A A => δ f))
    · obtain ⟨δ, rfl⟩ := hz
      classical
      obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' A Ω[A⁄K]
      obtain ⟨G, hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
      let b := Pi.basisFun A (Fin n)
      let v := KaehlerDifferential.D K A f
      let j := KaehlerDifferential.map K K A B
      have hv : v = ∑ i, (b.repr (G v) i) • F (b i) := by
        have he : F (G v) = v := LinearMap.congr_fun hG v
        conv_lhs => rw [← he, ← b.sum_repr (G v), map_sum]
        simp only [map_smul]
      have hcomp : δ.liftKaehlerDifferential (j v) =
          ∑ i, algebraMap A B (b.repr (G v) i) * δ.liftKaehlerDifferential (j (F (b i))) := by
        conv_lhs => rw [hv, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul, ← IsScalarTower.algebraMap_smul B, map_smul, smul_eq_mul]
      have hm : δ.liftKaehlerDifferential (j v) ∈ J := by
        rw [hcomp]
        apply Ideal.sum_mem
        intro i hi
        rw [mul_comm]
        apply J.mul_mem_left
        let d := ((b.coord i).comp G).compDer (KaehlerDifferential.D K A)
        exact Ideal.mem_map_of_mem _ (row_mem f (fun δ : Derivation K A A => δ f) d)
      dsimp [j,v] at hm
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] at hm
      exact hm

end GSTNativeJacobianLocalization
#print axioms GSTNativeJacobianLocalization.intrinsic_map_etale
