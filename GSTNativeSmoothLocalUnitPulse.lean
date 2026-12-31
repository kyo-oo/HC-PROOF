import GSTNativeNormalParameters
import GSTNativeResidueSection
import GSTNativeSplitConormalDerivation
import GSTNativeSmoothDifferentialBasis

/-! Unit-length native Jacobian pulse at an actual smooth local ring.
The reduced field section and normal parameter generators are constructed.
No further conormal-independence or residue derivative matrix hypothesis. -/
namespace GSTNativeSmoothLocalUnitPulse
open GSTNativeNormalParameters GSTNativeResidueSection
open GSTNativeSplitConormalDerivation GSTNativeSmoothDifferentialBasis
open GSTNativeNormalQuadraticPulse GSTNativeJacobianPulse IsLocalRing
open scoped BigOperators
universe u

variable {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [IsNoetherianRing R] [Algebra.EssFiniteType K R]
  [Algebra.FormallySmooth K R]

theorem native_normal_parameters_derivations :
    ∃ (x : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → R)
      (δ : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → Derivation K R R),
      Ideal.span (Set.range x) = maximalIdeal R ∧
      ∀ i k, residue R (δ i (x k)) = if i=k then 1 else 0 := by
  classical
  obtain ⟨s,hs⟩ := native_actual_local_residue_section K R
  have hsec : (reduced R).comp s.toRingHom = RingHom.id _ := by
    ext y
    exact congrArg (fun f : ResidueField R →ₐ[K] ResidueField R => f y) hs
  letI : Algebra (ResidueField R) (Q2 R) := s.toRingHom.toAlgebra
  letI : IsScalarTower K (ResidueField R) (Q2 R) :=
    IsScalarTower.of_algebraMap_eq fun k => (s.commutes k).symm
  obtain ⟨x,hx,hli⟩ := actual_normal_parameters_of_section R s.toRingHom hsec
  have hnormal : ∀ i, actualReducedQ2 K R (Ideal.Quotient.mkₐ K (maximalIdeal R ^ 2) (x i)) = 0 := by
    intro i
    change residue R (x i) = 0
    rw [residue_eq_zero_iff,← hx]
    exact Ideal.subset_span ⟨i,rfl⟩
  obtain ⟨D,hD⟩ := split_normal_derivations
      (Ideal.Quotient.mkₐ K (maximalIdeal R ^ 2)) (actualReducedQ2 K R)
      (fun y => congrArg (fun f : ResidueField R →ₐ[K] ResidueField R => f y) hs)
      (fun _ => rfl) (actualReducedQ2_kernel_square K R) x hnormal hli
  obtain ⟨m,a,b,hb⟩ := smooth_local_differential_basis (K := K) (R := R)
  obtain ⟨δ,hδ⟩ := lift_reduced_normal_derivations b x D hD
  exact ⟨x,δ,hx,hδ⟩

theorem native_smooth_local_unit_jacobian :
    ∃ x : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → R,
      Ideal.span (Set.range x) = maximalIdeal R ∧
      ∀ h ∈ (maximalIdeal R)^3,
        jacIdeal (∑ j,x j^2+h) (fun d : Derivation K R R => d (∑ j,x j^2+h)) =
          maximalIdeal R := by
  obtain ⟨x,δ,hx,hδ⟩ := native_normal_parameters_derivations (K := K) (R := R)
  refine ⟨x,hx,?_⟩
  intro h hh
  let I := Fin (Module.finrank (ResidueField R) (CotangentSpace R))
  letI : CharZero (ResidueField R) := Algebra.charZero_of_charZero K _
  have hdet : residue R (Matrix.of (fun i j : I => 2*δ i (x j))).det ≠ 0 := by
    rw [(residue R).map_det]
    have he : (residue R).mapMatrix (Matrix.of (fun i j : I => 2*δ i (x j))) =
        Matrix.diagonal (fun _ : I => (2 : ResidueField R)) := by
      ext i j
      change residue R (2*δ i (x j)) = _
      rw [map_mul,hδ,map_ofNat]
      by_cases hij : i=j <;> simp [hij]
    rw [he,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num
  exact normal_quadratic_unit x (fun d : Derivation K R R => d) δ h hx hh hdet

theorem native_smooth_local_unit_length :
    ∃ f : R, jacIdeal f (fun d : Derivation K R R => d f) = maximalIdeal R ∧
      Module.length R (R ⧸ jacIdeal f (fun d : Derivation K R R => d f)) = 1 := by
  obtain ⟨x,hx,h⟩ := native_smooth_local_unit_jacobian (K := K) (R := R)
  have hh := h 0 (Ideal.zero_mem _)
  exact ⟨_,hh,jacobian_length_one_of_maximal _ _ hh⟩

end GSTNativeSmoothLocalUnitPulse

#print axioms GSTNativeSmoothLocalUnitPulse.native_normal_parameters_derivations
#print axioms GSTNativeSmoothLocalUnitPulse.native_smooth_local_unit_jacobian
#print axioms GSTNativeSmoothLocalUnitPulse.native_smooth_local_unit_length
