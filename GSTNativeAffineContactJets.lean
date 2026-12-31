import GSTNativeAffineDerivationJets
import GSTNativePoweredCRT
import Mathlib.RingTheory.FiniteType

/-! # Actual simultaneous finite contact jets

The chosen points are genuine rational points of one original projective
scheme. The prescribed value and tangent covector are simultaneous at all
points, in one normalized homogeneous polynomial at every sufficiently
large degree. The interpolation is ordinary affine evaluation, not a
unit-rescaled local germ. Contact at the chosen points is not a statement
about all intersections with a global analytic chain. -/
noncomputable section
namespace GSTNativeFiniteContactJets
open scoped BigOperators

section Affine
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Tangent directions with the actual evaluation module structure. -/
abbrev PointTangent (e : A →ₐ[K] K) :=
  letI : Algebra A K := e.toRingHom.toAlgebra
  Derivation K A K

theorem point_value_tangent (e : A →ₐ[K] K) (v : K)
    (φ : PointTangent e →ₗ[K] K) [Algebra.FiniteType K A] :
    ∃ f : A, e f = v ∧ ∀ D : PointTangent e, D f = φ D := by
  classical
  letI : Algebra A K := e.toRingHom.toAlgebra
  letI : IsScalarTower K A K :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R:=K) (A:=A)
  let z : S → A := fun i => i
  have hr : Set.range z = (S : Set A) := by
    ext x
    simp [z]
  have hz : Algebra.adjoin K (Set.range z) = ⊤ := by rw [hr]; exact hS
  obtain ⟨c₀,c,hv,hφ⟩ := GSTNativeAffineDerivationJets.full_affine_jets z hz e v φ
  refine ⟨algebraMap K A c₀ + ∑ j, c j • z j, ?_, ?_⟩
  · simpa [map_add, map_sum, AlgHom.commutes, map_smul, smul_eq_mul] using hv
  · intro D
    simpa [map_add,map_sum,Derivation.map_algebraMap,zero_add,Derivation.map_smul,smul_eq_mul] using (hφ D).symm

/-- Second powers of the exact evaluation ideal vanish in every first jet. -/
theorem square_jet_zero (e : A →ₐ[K] K)
    (D : PointTangent e) {x : A}
    (hx : x ∈ RingHom.ker e.toRingHom ^ 2) :
    e x = 0 ∧ D x = 0 := by
  letI : Algebra A K := e.toRingHom.toAlgebra
  letI : IsScalarTower K A K :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  let L : Ideal A :=
    { carrier := {y | e y = 0 ∧ D y = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change e x = 0 ∧ D x = 0 at hx
        change e y = 0 ∧ D y = 0 at hy
        change e (x+y) = 0 ∧ D (x+y) = 0
        simp [hx.1,hx.2,hy.1,hy.2]
      smul_mem' := by
        intro a b hb
        change e b = 0 ∧ D b = 0 at hb
        change e (a*b) = 0 ∧ D (a*b) = 0
        rw [map_mul,D.leibniz]
        change e a * e b = 0 ∧ e a * D b + e b * D a = 0
        simp [hb.1,hb.2] }
  have hl : RingHom.ker e.toRingHom ^ 2 ≤ L := by
    rw [pow_two,Ideal.mul_le]
    intro x hx y hy
    change e x = 0 at hx
    change e y = 0 at hy
    change e (x*y) = 0 ∧ D (x*y) = 0
    rw [map_mul,D.leibniz]
    change e x * e y = 0 ∧ e x * D y + e y * D x = 0
    simp [hx,hy]
  exact hl hx

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The powered CRT receipt is deduced from distinct maximal evaluation
kernels; algebra homomorphisms to the base field are surjective. -/
theorem simultaneous_affine_jets [Algebra.FiniteType K A]
    (e : I → A →ₐ[K] K)
    (hne : Function.Injective fun i => RingHom.ker (e i).toRingHom)
    (v : I → K) (φ : ∀ i, PointTangent (e i) →ₗ[K] K) :
    ∃ F : A, ∀ i, e i F = v i ∧
      ∀ D : PointTangent (e i), D F = φ i D := by
  classical
  let m : I → Ideal A := fun i => RingHom.ker (e i).toRingHom
  have hmax : ∀ i, (m i).IsMaximal := fun i =>
    RingHom.ker_isMaximal_of_surjective (e i).toRingHom
      (fun t => ⟨algebraMap K A t, (e i).commutes t⟩)
  have hcom : ∀ i j, i ≠ j → m i ⊔ m j = ⊤ := by
    intro i j hij
    by_contra hb
    have hi : m i = m i ⊔ m j := (hmax i).eq_of_le hb le_sup_left
    have hj : m j = m i ⊔ m j := (hmax j).eq_of_le hb le_sup_right
    exact hij (hne (hi.trans hj.symm))
  choose f hf using fun i => point_value_tangent (e i) (v i) (φ i)
  obtain ⟨F,hF⟩ := GSTNativePoweredCRT.powered_crt m hcom (fun _ => 2) f
  refine ⟨F,?_⟩
  intro i
  have hv : e i (F - f i) = 0 := by
    have h := (Ideal.pow_le_self (n := 2) (by decide : 2 ≠ 0) : m i ^ 2 ≤ m i) (hF i)
    exact h
  refine ⟨(sub_eq_zero.mp (by simpa only [map_sub] using hv)).trans (hf i).1,?_⟩
  intro D
  have ha := (square_jet_zero (e i) D (hF i)).2
  exact (sub_eq_zero.mp (by simpa only [map_sub] using ha)).trans ((hf i).2 D)

end Affine


#print axioms simultaneous_affine_jets
end GSTNativeFiniteContactJets
