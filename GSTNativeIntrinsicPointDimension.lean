import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.AlgebraicGeometry.Properties
open Cardinal Algebra
namespace GSTNativeIntrinsicPointDimension

theorem integral_dimension_lower (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro l
  obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective R S l.head
  letI : P.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hP).symm⟩
  obtain ⟨L,hl,_,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  exact le_iSup_of_le L (by rw [hl])

theorem finite_type_domain_trdeg_bound {k A : Type} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (d : ℕ) (hd : ringKrullDim A ≤ d) :
    trdeg k A ≤ (d : Cardinal) := by
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let S := MvPolynomial (Fin n) k
  letI : Algebra S A := g.toRingHom.toAlgebra
  letI : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).mpr hg
  letI : Algebra.IsIntegral S A := ⟨hi⟩
  letI : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have hn := integral_dimension_lower S A
  have hs : ringKrullDim S = n := by
    change ringKrullDim (MvPolynomial (Fin n) k) = _
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  have hnd : n ≤ d := by
    rw [hs] at hn
    exact_mod_cast hn.trans hd
  rw [← trdeg_add_eq k S (A := A), trdeg_eq_zero (R := S) (A := A),add_zero]
  have htr : trdeg k S = (n : Cardinal) := by
    change trdeg k (MvPolynomial (Fin n) k) = _
    simp [MvPolynomial.trdeg_of_isDomain]
  rw [htr]
  exact_mod_cast hnd

theorem actual_residue_trdeg_bound {k A : Type} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime]
    (d : ℕ) (hd : ringKrullDim A ≤ d) :
    trdeg k P.ResidueField ≤ (d : Cardinal) := by
  let B := A ⧸ P
  have hb : trdeg k B ≤ (d : Cardinal) := finite_type_domain_trdeg_bound d
      ((ringKrullDim_quotient_le P).trans hd)
  letI : Algebra.IsAlgebraic B B := ⟨fun x => isAlgebraic_algebraMap x⟩
  letI : Algebra.IsAlgebraic B P.ResidueField :=
    (IsFractionRing.isAlgebraic_iff' B B P.ResidueField).mp inferInstance
  rw [← trdeg_add_eq k B (A := P.ResidueField), trdeg_eq_zero (R := B) (A := P.ResidueField),
    add_zero]
  exact hb

open AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false in
theorem actual_affine_chart_dimension (X : Scheme) (U : X.affineOpens) :
    ringKrullDim Γ(X,U) ≤ topologicalKrullDim X := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact U.2.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
end GSTNativeIntrinsicPointDimension
