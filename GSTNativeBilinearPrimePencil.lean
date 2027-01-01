import GSTNativeSharedUnitMultijet
import GSTNativeSmoothPrimePencil

/-! One coherent nonlinear two-parameter affine Jacobian pencil at
actual incomparable generic primes. The marked local branch lengths
switch along s=1, t=1, or st=1, with one common unit in each actual
stalk. This is not arbitrary Hodge-direction coverage. -/
noncomputable section
namespace GSTNativeBilinearPrimePencil
open GSTNativeSharedUnitMultijet GSTNativeSmoothLocalUnitPulse
open GSTNativeWeightedPencil GSTNativeJacobianPulse IsLocalRing
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

universe u
variable {K A B : Type u} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [Fintype B] [DecidableEq B]

def control (r : Fin 3) (s t : K) : K :=
  if r.val=0 then s else if r.val=1 then t else s*t

def affineFamily (F : Fin 4 → A) (s t : K) : A :=
  ∑ j, algebraMap K A (bilinearWeights s t j) * F j

/-- All normal counts may differ between branch stalks. The coefficient
slots 1,2,3 are selected by the local geometric branch role. -/
def modelCoefficients {R I : Type*} [CommRing R] [Algebra K R]
    [IsLocalRing R] [Fintype I] [DecidableEq I]
    (x:I→R) (i₀:I) (r:Fin 3) (j:Fin 4) : R :=
  if j.val=0 then pencilModel x i₀ (0:K) 1
  else if j.val=r.val+1 then -(x i₀)^2 else 0

theorem modelCoefficients_read {R I : Type*} [CommRing R] [Algebra K R]
    [IsLocalRing R] [Fintype I] [DecidableEq I]
    (x:I→R) (i₀:I) (r:Fin 3) (s t:K) :
    (∑ j:Fin 4, algebraMap K R (bilinearWeights s t j)*modelCoefficients (K:=K) x i₀ r j) =
      pencilModel x i₀ (0:K) (1-control r s t) := by
  fin_cases r <;>
    simp [Fin.sum_univ_four,modelCoefficients,bilinearWeights,control,pencilModel] <;> ring

/-- The genuinely actual local length law for the whole nonlinear
parameter plane, stable under arbitrary fourth-order stalk perturbations. -/
theorem smooth_bilinear_prime_stable (P : B → Ideal A) [∀ b,(P b).IsPrime]
    [∀ b,IsNoetherianRing (Localization.AtPrime (P b))]
    [∀ b,Algebra.EssFiniteType K (Localization.AtPrime (P b))]
    [∀ b,Algebra.FormallySmooth K (Localization.AtPrime (P b))]
    (hincomp : ∀ i j,i≠j → ¬P j ≤ P i)
    (hpos : ∀ b,maximalIdeal (Localization.AtPrime (P b))≠⊥)
    (role : B→Fin 3) :
    ∃ F : Fin 4 → A, ∀ (b:B) (s t:K) (h:Localization.AtPrime (P b)),
      h∈(maximalIdeal (Localization.AtPrime (P b)))^4 →
      Module.length (Localization.AtPrime (P b))
        ((Localization.AtPrime (P b)) ⧸
          jacIdeal (algebraMap A (Localization.AtPrime (P b)) (affineFamily F s t)+h)
            (fun d:Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
              d (algebraMap A (Localization.AtPrime (P b)) (affineFamily F s t)+h))) =
      if control (role b) s t=1 then 2 else 1 := by
  classical
  let R := fun b => Localization.AtPrime (P b)
  let I := fun b => Fin (Module.finrank (ResidueField (R b)) (CotangentSpace (R b)))
  have hpar : ∀ b,∃ (x:I b→R b) (δ:I b→Derivation K (R b) (R b)),
      Ideal.span (Set.range x)=maximalIdeal (R b) ∧
      ∀ i j,residue (R b) (δ i (x j))=if i=j then 1 else 0 :=
    fun b => native_normal_parameters_derivations (K:=K) (R:=R b)
  choose x δ hx hδ using hpar
  have hI : ∀ b,Nonempty (I b) := by
    intro b
    by_contra h
    have he : Set.range (x b)=∅ := by
      ext y
      constructor
      · rintro ⟨i,hi⟩
        exact False.elim (h ⟨i⟩)
      · simp
    exact hpos b (by rw [←hx b,he,Ideal.span_empty])
  let i₀ : ∀ b,I b := fun b => Classical.choice (hI b)
  have h₂ : ∀ b,(2:ResidueField (R b))≠0 := by
    intro b
    letI : CharZero (ResidueField (R b)) := Algebra.charZero_of_charZero K _
    norm_num
  have h₃ : ∀ b,(3:ResidueField (R b))≠0 := by
    intro b
    letI : CharZero (ResidueField (R b)) := Algebra.charZero_of_charZero K _
    norm_num
  let model : ∀ b,Fin 4→R b := fun b => modelCoefficients (K:=K) (x b) (i₀ b) (role b)
  obtain ⟨F,hF⟩ := independent_weighted_jet_family P hincomp model 4
  refine ⟨F,fun b s t h hh=>?_⟩
  obtain ⟨u,hu,hmem⟩ := hF b
  have hm := hmem (fun j=>algebraMap K A (bilinearWeights s t j))
  have hread : (∑ j, algebraMap A (R b) (algebraMap K A (bilinearWeights s t j))*model b j) =
      pencilModel (x b) (i₀ b) (0:K) (1-control (role b) s t) := by
    simp_rw [←IsScalarTower.algebraMap_apply K A (R b)]
    exact modelCoefficients_read (x b) (i₀ b) (role b) s t
  rw [hread] at hm
  have hm' : algebraMap A (R b) (affineFamily F s t)+h -
        u*pencilModel (x b) (i₀ b) (0:K) (1-control (role b) s t) ∈
        (maximalIdeal (R b))^4 := by
    unfold affineFamily
    have he : algebraMap A (R b) (∑ j,algebraMap K A (bilinearWeights s t j)*F j)+h-
        u*pencilModel (x b) (i₀ b) (0:K) (1-control (role b) s t) =
        (algebraMap A (R b) (∑ j,algebraMap K A (bilinearWeights s t j)*F j)-
          u*pencilModel (x b) (i₀ b) (0:K) (1-control (role b) s t))+h := by ring
    rw [he]
    exact ((maximalIdeal (R b))^4).add_mem hm hh
  have he := pencil_sample_length (x b) (i₀ b) (0:K) (1-control (role b) s t)
      (fun d=>d) (δ b) (hx b) (hδ b) (h₂ b) (h₃ b) _ u hu hm'
  rw [show (1-control (role b) s t=0) ↔ control (role b) s t=1 by
    rw [sub_eq_zero]; exact eq_comm] at he
  exact he

#print axioms modelCoefficients_read
#print axioms smooth_bilinear_prime_stable
end GSTNativeBilinearPrimePencil
