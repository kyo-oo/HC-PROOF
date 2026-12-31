import GSTNativeConormalDerivations
import GSTNativeNormalQuadraticPulse

/-! Genuine normal-square source: from an actual Kähler basis and
independent conormal classes, construct the normal derivations and prove
the full local Jacobian ideal equals the maximal ideal, with length one. -/
namespace GSTNativeConormalUnitPulse
open GSTNativeConormalDerivations GSTNativeNormalQuadraticPulse GSTNativeJacobianPulse
open scoped BigOperators
variable {K R I J : Type*} [CommRing K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem conormal_unit_full_jacobian
    (b : Module.Basis J R (KaehlerDifferential K R)) (x : I → R) (h : R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hh : h ∈ (IsLocalRing.maximalIdeal R)^3)
    (hi : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i j => IsLocalRing.residue R (b.coord j (KaehlerDifferential.D K R (x i)))))
    (hchar : (2 : IsLocalRing.ResidueField R) ≠ 0) :
    jacIdeal (∑ j, x j^2+h) (fun d : Derivation K R R => d (∑ j, x j^2+h)) =
      IsLocalRing.maximalIdeal R := by
  obtain ⟨sel,hs⟩ := native_conormal_derivations_of_independent b x hi
  have hdet : IsLocalRing.residue R (Matrix.of (fun i j : I => 2*sel i (x j))).det ≠ 0 := by
    rw [(IsLocalRing.residue R).map_det]
    have he : (IsLocalRing.residue R).mapMatrix (Matrix.of (fun i j : I => 2*sel i (x j))) =
        Matrix.diagonal (fun _ : I => (2 : IsLocalRing.ResidueField R)) := by
      ext i j
      change IsLocalRing.residue R (2*sel i (x j)) = _
      rw [map_mul,hs, map_ofNat]
      by_cases hij : i=j <;> simp [Matrix.diagonal_apply,hij]
    rw [he,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => hchar
  exact normal_quadratic_unit x (fun d : Derivation K R R => d) sel h hx hh hdet

theorem conormal_unit_length
    (b : Module.Basis J R (KaehlerDifferential K R)) (x : I → R) (h : R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hh : h ∈ (IsLocalRing.maximalIdeal R)^3)
    (hi : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i j => IsLocalRing.residue R (b.coord j (KaehlerDifferential.D K R (x i)))))
    (hchar : (2 : IsLocalRing.ResidueField R) ≠ 0) :
    Module.length R (R ⧸ jacIdeal (∑ j, x j^2+h)
      (fun d : Derivation K R R => d (∑ j,x j^2+h))) = 1 :=
  jacobian_length_one_of_maximal _ _ (conormal_unit_full_jacobian b x h hx hh hi hchar)

end GSTNativeConormalUnitPulse
