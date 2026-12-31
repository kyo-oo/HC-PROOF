import GSTNativeHomogeneousCutGeneration
import GSTNativePrimeJetBank

noncomputable section
namespace GSTNativeHomogeneousBranchMask
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeLinearAxisHomogenization
open GSTNativeEmbeddedLinearAxisPencil GSTNativeActualPrimeBank
open GSTNativeHomogeneousCutGeneration GSTNativePrimeJetBank
attribute [local instance] MvPolynomial.gradedAlgebra

theorem affine_subset_mask {R B : Type*} [CommRing R] [Fintype B] [DecidableEq B]
    (P : B → Ideal R) (hp : ∀ i,(P i).IsPrime)
    (hi : ∀ i j, i ≠ j → ¬ P j ≤ P i) (T : Finset B) :
    ∃ F : R, ∀ i, F ∈ P i ↔ i ∉ T := by
  obtain ⟨F,u,hu,hjet⟩ := independent_prime_jet_bank P hp hi
    (fun i => if i ∈ T then (1 : R) else 0) 1
  refine ⟨F,?_⟩
  intro i
  have hj : F-u i*(if i ∈ T then (1 : R) else 0) ∈ P i := by simpa using hjet i
  by_cases h : i ∈ T
  · rw [if_pos h,mul_one] at hj
    have hF : F ∉ P i := by
      intro hf
      have hh := (P i).sub_mem hf hj
      rw [sub_sub_cancel] at hh
      exact hu i hh
    exact ⟨fun hm => False.elim (hF hm),fun hm => False.elim (hm h)⟩
  · rw [if_neg h,mul_zero,sub_zero] at hj
    exact ⟨fun _ => h,fun _ => hj⟩

universe u
variable {σ K : Type u} [Field K] [Infinite K] {X : Scheme.{u}}
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

theorem actual_homogeneous_subset_mask {B : Type*} [Fintype B] [DecidableEq B]
    (p : ℕ) (hp : 0 < p) (x : B → X) (hx : Function.Injective x)
    (hgrade : ∀ i, Order.coheight (x i) = p) (T : Finset B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ F : MvPolynomial σ K, F.IsHomogeneous N ∧
      ∀ i, F ∈ (e (x i)).asHomogeneousIdeal ↔ i ∉ T := by
  obtain ⟨a,ha,hmem,hr⟩ := actual_projective_common_prime_bank X e p hp x hx hgrade
  let hU : IsAffineOpen (embeddedU X e a) :=
    (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let P : B → Ideal (embeddedA X e a) := fun i => chartPrime hU ⟨x i,hmem i⟩
  obtain ⟨v,hv⟩ := affine_subset_mask P (show ∀ i,(P i).IsPrime from hr.1)
    (show ∀ i j, i ≠ j → ¬ P j ≤ P i from hr.2.2.1) T
  obtain ⟨N₀,hN₀⟩ := actual_homogeneous_family e a ha (fun _ : Unit => v)
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨F,hF,he⟩ := hN₀ N hN
  refine ⟨F (),hF (),?_⟩
  intro i
  have hh : actualFrac X e a ha N (F ()) (hF ()) ∈ P i ↔
      F () ∈ (e (x i)).asHomogeneousIdeal :=
    GSTNativeNormalizedGenerator.actual_frac_mem_prime_iff X e a ha hU (x i) (hmem i) N (F ()) (hF ())
  rw [he ()] at hh
  exact hh.symm.trans (hv i)

#print axioms affine_subset_mask
#print axioms actual_homogeneous_subset_mask
end GSTNativeHomogeneousBranchMask
