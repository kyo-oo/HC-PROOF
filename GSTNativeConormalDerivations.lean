import GSTNativeAffineDerivationJets
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Genuine normal derivation rows from an actual Kähler basis and
independent conormal columns after residue. Lift the finite left-inverse
coefficients, not a prescribed Hodge class. -/
namespace GSTNativeConormalDerivations
open scoped BigOperators

theorem independent_columns_left_rows {F I J : Type*} [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : I → J → F) (hv : LinearIndependent F v) :
    ∃ L : I → J → F, ∀ i k, ∑ j, L i j * v k j = if i = k then 1 else 0 := by
  classical
  let f := Fintype.linearCombination F v
  have hf : Function.Injective f :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  obtain ⟨G,hG⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun i j => G (Pi.single j 1) i,?_⟩
  intro i k
  have hvk : f (Pi.single k 1) = v k := by
    simp [f,Fintype.linearCombination_apply]
  have hGk : G (v k) = Pi.single k 1 := by
    rw [← hvk]
    exact congrArg (fun g : (I → F) →ₗ[F] (I → F) => g (Pi.single k 1)) hG
  have he : v k = ∑ j : J, (v k j) • Pi.single j (1 : F) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,eq_comm]
  have h : G (v k) i = if i = k then 1 else 0 := by
    rw [hGk]
    simp [Pi.single_apply,eq_comm]
  rw [he,map_sum,Finset.sum_apply] at h
  simpa only [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using h

variable {K R I J : Type*} [CommRing K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem native_conormal_derivations
    (b : Module.Basis J R (KaehlerDifferential K R)) (x : I → R)
    (L : I → J → IsLocalRing.ResidueField R)
    (hL : ∀ i k, ∑ j, L i j * IsLocalRing.residue R
      (b.coord j (KaehlerDifferential.D K R (x k))) = if i=k then 1 else 0) :
    ∃ δ : I → Derivation K R R, ∀ i k,
      IsLocalRing.residue R (δ i (x k)) = if i=k then 1 else 0 := by
  classical
  have hlift : ∀ i j, ∃ a : R, IsLocalRing.residue R a = L i j :=
    fun i j => IsLocalRing.residue_surjective (L i j)
  choose a ha using hlift
  let δ : I → Derivation K R R := fun i =>
    ∑ j, a i j • (b.coord j).compDer (KaehlerDifferential.D K R)
  refine ⟨δ,?_⟩
  intro i k
  let ev : Derivation K R R →+ R := {
    toFun d := d (x k)
    map_zero' := rfl
    map_add' _ _ := rfl }
  change IsLocalRing.residue R (ev (∑ j, a i j • (b.coord j).compDer
    (KaehlerDifferential.D K R))) = _
  rw [map_sum,map_sum]
  calc
    _ = ∑ j, L i j * IsLocalRing.residue R
          (b.coord j (KaehlerDifferential.D K R (x k))) := by
      apply Finset.sum_congr rfl
      intro j hj
      change IsLocalRing.residue R (a i j * b.coord j (KaehlerDifferential.D K R (x k))) = _
      rw [map_mul,ha]
    _ = _ := hL i k

theorem native_conormal_derivations_of_independent
    (b : Module.Basis J R (KaehlerDifferential K R)) (x : I → R)
    (hi : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i j => IsLocalRing.residue R (b.coord j (KaehlerDifferential.D K R (x i))))) :
    ∃ δ : I → Derivation K R R, ∀ i k,
      IsLocalRing.residue R (δ i (x k)) = if i=k then 1 else 0 := by
  obtain ⟨L,hL⟩ := independent_columns_left_rows _ hi
  exact native_conormal_derivations b x L hL

end GSTNativeConormalDerivations
