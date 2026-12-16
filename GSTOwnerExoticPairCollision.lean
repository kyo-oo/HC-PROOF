import GSTOwnerExoticMixedReceipt

/-! # Local exotic seam collision: two equal boundary profiles
The global interface can be arbitrarily large or infinite-dimensional.
A single pair of equal boundary responses and distinct native receipts
suffices, even when the terminal error has a SECOND boundary component.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticPairCollision
open GSTOwnerExoticMixedReceipt

variable {X Y K L A A0 : Type*}
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup K] [Module ℚ K] [AddCommGroup L] [Module ℚ L]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup A0] [Module ℚ A0]

def jetReturn (E : Y →ₗ[ℚ] Y) (n : ℕ) : Y →ₗ[ℚ] Y :=
  ∑ l ∈ Finset.range n, E ^ l

theorem jetReturn_exact (E : Y →ₗ[ℚ] Y) (n : ℕ) (y : Y) :
    jetReturn E n y - E (jetReturn E n y) = y - (E ^ n) y := by
  simpa [jetReturn,LinearMap.sum_apply] using
    GSTOwnerExoticGluing.finite_jet_telescoping E n y

/-- Rank-free, two-address version. Neither the interface nor the
ambient chart is required finite-dimensional. Boundary equality is
needed only for the two tagged copies of the prescribed input.
The two repairs are genuine native sums. -/
theorem native_source_of_two_equal_seams
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (repair terminalRepair : Y →ₗ[ℚ] A)
    (e f : X →ₗ[ℚ] Y) (r : Y →ₗ[ℚ] X) (R : A →ₗ[ℚ] A0)
    (hnat : ∀ a, cl0 (R a) = r (cl a))
    (u v : ℚ) (hne : u ≠ v)
    (he : ∀ x, r (e x) = u • x) (hf : ∀ x, r (f x) = v • x)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (B' : L →ₗ[ℚ] Y) (C' : Y →ₗ[ℚ] L)
    (n : ℕ)
    (hglue : ∀ y, y - E y = cl (repair y) + B (C y))
    (htail : ∀ y, (E ^ n) y = cl (terminalRepair y) + B' (C' y))
    (x : X)
    (hs : C (jetReturn E n (e x)) = C (jetReturn E n (f x)))
    (hs' : C' (e x) = C' (f x)) :
    cl0 ((u-v)⁻¹ • R (repair (jetReturn E n (e x-f x)) +
      terminalRepair (e x-f x))) = x := by
  let w := e x-f x
  let z := jetReturn E n w
  have hC : C z=0 := by
    change C (jetReturn E n (e x-f x)) = 0
    rw [map_sub,map_sub,hs,sub_self]
  have hC' : C' w=0 := by
    change C' (e x-f x) = 0
    rw [map_sub,hs',sub_self]
  have ht := jetReturn_exact E n w
  change z - E z = w - (E ^ n) w at ht
  rw [hglue,hC,map_zero,add_zero,htail,hC',map_zero,add_zero] at ht
  have hF : cl (repair z + terminalRepair w) = w := by
    rw [map_add,ht]
    abel
  change cl0 ((u-v)⁻¹ • R (repair z + terminalRepair w)) = x
  rw [map_smul,hnat,hF]
  change (u-v)⁻¹ • r (e x-f x) = x
  rw [map_sub,he,hf,← sub_smul,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul]

/-- A uniform seam coincidence such as invariance under swapping two
cardinal addresses closes every original target simultaneously. This
is a genuine alternative to any finite whole-chart defect estimate. -/
theorem surjective_of_uniform_equal_seams
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (repair terminalRepair : Y →ₗ[ℚ] A)
    (e f : X →ₗ[ℚ] Y) (r : Y →ₗ[ℚ] X) (R : A →ₗ[ℚ] A0)
    (hnat : ∀ a, cl0 (R a) = r (cl a))
    (u v : ℚ) (hne : u ≠ v)
    (he : ∀ x, r (e x) = u • x) (hf : ∀ x, r (f x) = v • x)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (B' : L →ₗ[ℚ] Y) (C' : Y →ₗ[ℚ] L)
    (n : ℕ)
    (hglue : ∀ y, y - E y = cl (repair y) + B (C y))
    (htail : ∀ y, (E ^ n) y = cl (terminalRepair y) + B' (C' y))
    (hs : C.comp ((jetReturn E n).comp e) = C.comp ((jetReturn E n).comp f))
    (hs' : C'.comp e = C'.comp f) :
    Function.Surjective cl0 := by
  intro x
  exact ⟨_,native_source_of_two_equal_seams cl cl0 repair terminalRepair
    e f r R hnat u v hne he hf E B C B' C' n hglue htail x
      (DFunLike.congr_fun hs x) (DFunLike.congr_fun hs' x)⟩

/-- A boundary-invariant exotic gluing symmetry commutes through every
finite jet step. This is the owner D-fold's exact cancellation law,
not a smooth-topological assumption about the original variety. -/
theorem jet_commutes_with_fold (E T : Y →ₗ[ℚ] Y) (hcomm : Commute E T)
    (n : ℕ) (y : Y) :
    jetReturn E n (T y) = T (jetReturn E n y) := by
  simp only [jetReturn,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact DFunLike.congr_fun (hcomm.pow_left l).eq y

/-- The two-seam condition follows from a single actual fold symmetry
that is invisible at both boundaries, commutes with the jet error,
and has distinguishable native read receipts. No rank bound is needed. -/
theorem surjective_of_boundary_invisible_fold
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (repair terminalRepair : Y →ₗ[ℚ] A)
    (e : X →ₗ[ℚ] Y) (T : Y →ₗ[ℚ] Y) (r : Y →ₗ[ℚ] X) (R : A →ₗ[ℚ] A0)
    (hnat : ∀ a, cl0 (R a) = r (cl a))
    (u v : ℚ) (hne : u ≠ v)
    (he : ∀ x, r (e x) = u • x) (hf : ∀ x, r (T (e x)) = v • x)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (B' : L →ₗ[ℚ] Y) (C' : Y →ₗ[ℚ] L)
    (n : ℕ)
    (hglue : ∀ y, y - E y = cl (repair y) + B (C y))
    (htail : ∀ y, (E ^ n) y = cl (terminalRepair y) + B' (C' y))
    (hcomm : Commute E T)
    (hC : ∀ y, C (T y) = C y)
    (hC' : ∀ y, C' (T y) = C' y) :
    Function.Surjective cl0 := by
  apply surjective_of_uniform_equal_seams cl cl0 repair terminalRepair
    e (T.comp e) r R hnat u v hne he hf E B C B' C' n hglue htail
  · ext x
    change C (jetReturn E n (e x)) = C (jetReturn E n (T (e x)))
    rw [jet_commutes_with_fold E T hcomm,hC]
  · ext x
    change C' (e x) = C' (T (e x))
    rw [hC']

#print axioms native_source_of_two_equal_seams
#print axioms surjective_of_uniform_equal_seams
#print axioms surjective_of_boundary_invisible_fold
end GSTOwnerExoticPairCollision
