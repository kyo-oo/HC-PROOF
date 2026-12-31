import GSTNativePrimeJetBank
import Mathlib.Tactic

/-! Owner's independent genuine generic-prime jet bank, extended from
a two-coefficient pencil to arbitrary finite families with ONE common
unit at each actual localization, independent of all scalar controls.
This constructs coherent nonlinear polynomial-control families, not
a prescribed Hodge-class source. -/
namespace GSTNativeSharedUnitMultijet
open GSTNativePrimeJetBank
open scoped BigOperators
noncomputable section
variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- All genuine local coefficient functions can be cleared by one actual
denominator at the same prime, including four bilinear coefficients. -/
theorem clear_finite_denominators (P : Ideal R) [P.IsPrime]
    (f : J → Localization.AtPrime P) :
    ∃ (A : J → R) (v : Localization.AtPrime P), IsUnit v ∧
      ∀ j, algebraMap R (Localization.AtPrime P) (A j) = v*f j := by
  classical
  let φ := algebraMap R (Localization.AtPrime P)
  have hex : ∀ j, ∃ (a:R) (s:P.primeCompl), φ a = φ s * f j := by
    intro j
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj P.primeCompl (f j)
    exact ⟨a,s,by simpa only [mul_comm] using hs.symm⟩
  choose a s hs using hex
  let T : R := ∏ j, (s j:R)
  let A : J → R := fun j => a j * ∏ k ∈ Finset.univ.erase j,(s k:R)
  refine ⟨A,φ T,?_,?_⟩
  · dsimp [T]
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun j _ => IsLocalization.map_units (M:=P.primeCompl)
      (Localization.AtPrime P) (s j)
  · intro j
    have he := Finset.prod_erase_mul Finset.univ (fun k => (s k:R)) (Finset.mem_univ j)
    change (∏ k ∈ Finset.univ.erase j,(s k:R)) * (s j:R)=T at he
    have hh := congrArg φ he
    rw [map_mul] at hh
    change φ (a j * ∏ k ∈ Finset.univ.erase j,(s k:R)) = φ T * f j
    rw [map_mul,hs j,← hh]
    ring

/-- Genuine bank interpolation with the SAME local unit across the
entire finite coefficient family. No surrogate geometric addresses. -/
theorem independent_shared_unit_bank (P : I → Ideal R) [∀ i,(P i).IsPrime]
    (hincomp : ∀ i k,i≠k → ¬ P k ≤ P i)
    (f : ∀ i, J → Localization.AtPrime (P i)) (D:Nat) :
    ∃ F:J→R, ∀ i, ∃ v:Localization.AtPrime (P i), IsUnit v ∧
      ∀ j, algebraMap R (Localization.AtPrime (P i)) (F j)-v*f i j ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D := by
  classical
  choose a v hv using fun i => clear_finite_denominators (P i) (f i)
  obtain ⟨u,hu,hcross⟩ := finite_prime_separators P (fun i => inferInstance) hincomp
  let F : J→R := fun j => jetBank u (fun i=>a i j) D
  refine ⟨F,fun i=>?_⟩
  let φ := algebraMap R (Localization.AtPrime (P i))
  let V := (φ (u i))^D * v i
  have hu' : IsUnit ((φ (u i))^D) :=
    (IsLocalization.map_units (M:=(P i).primeCompl)
      (Localization.AtPrime (P i)) ⟨u i,hu i⟩).pow D
  refine ⟨V,hu'.mul (hv i).1,fun j=>?_⟩
  obtain ⟨_,hh⟩ := localized_prime_jet (P i) (F j) (u i) (a i j) D (hu i)
    (jetBank_residual P u (fun k=>a k j) D hcross i)
  rw [(hv i).2 j,← mul_assoc] at hh
  exact hh

/-- All scalar-weighted combinations preserve the same unit and all
the specified finite local jets, not merely selected samples. -/
theorem independent_weighted_jet_family (P : I → Ideal R) [∀ i,(P i).IsPrime]
    (hincomp : ∀ i k,i≠k → ¬ P k ≤ P i)
    (f : ∀ i, J → Localization.AtPrime (P i)) (D:Nat) :
    ∃ F:J→R, ∀ i, ∃ v:Localization.AtPrime (P i), IsUnit v ∧
      ∀ w:J→R,
        algebraMap R (Localization.AtPrime (P i)) (∑ j,w j*F j) -
          v*(∑ j,algebraMap R (Localization.AtPrime (P i)) (w j)*f i j) ∈
            (IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D := by
  obtain ⟨F,hF⟩:=independent_shared_unit_bank P hincomp f D
  refine ⟨F,fun i=>?_⟩
  obtain ⟨v,hv,h⟩:=hF i
  refine ⟨v,hv,fun w=>?_⟩
  let φ := algebraMap R (Localization.AtPrime (P i))
  have he : φ (∑ j,w j*F j)-v*(∑ j,φ (w j)*f i j) =
      ∑ j,φ (w j)*(φ (F j)-v*f i j) := by
    rw [map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul]
    ring
  rw [he]
  apply Submodule.sum_mem
  intro j _
  exact ((IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D).mul_mem_left _ (h j)

/-- The owner's bilinear control coordinates, explicitly one coherent
four-coefficient affine family. -/
def bilinearWeights (a b:R) (j:Fin 4) : R :=
  if j.val=0 then 1 else if j.val=1 then a else if j.val=2 then b else a*b

theorem actual_bilinear_jet_family (P : I → Ideal R) [∀ i,(P i).IsPrime]
    (hincomp : ∀ i k,i≠k → ¬ P k ≤ P i)
    (f : ∀ i, Fin 4 → Localization.AtPrime (P i)) (D:Nat) :
    ∃ F:Fin 4→R, ∀ i, ∃ v:Localization.AtPrime (P i), IsUnit v ∧
      ∀ a b:R,
        algebraMap R (Localization.AtPrime (P i)) (∑ j,bilinearWeights a b j*F j) -
          v*(∑ j,algebraMap R (Localization.AtPrime (P i)) (bilinearWeights a b j)*f i j) ∈
            (IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D := by
  obtain ⟨F,hF⟩:=independent_weighted_jet_family P hincomp f D
  refine ⟨F,fun i=>?_⟩
  obtain ⟨v,hv,h⟩:=hF i
  exact ⟨v,hv,fun a b=>h (bilinearWeights a b)⟩

#print axioms clear_finite_denominators
#print axioms independent_shared_unit_bank
#print axioms independent_weighted_jet_family
#print axioms actual_bilinear_jet_family
end
end GSTNativeSharedUnitMultijet
