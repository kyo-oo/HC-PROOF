import GSTNativeDependentWeightedPencil
import GSTNativeSmoothLocalUnitPulse
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Field

/-! Genuine one affine pencil at a finite positive-grade smooth local
prime bank. Every normal parameter and normal derivative is produced
from the actual local algebra, with no cotangent-rank input or equality
of normal counts among primes. -/
noncomputable section
namespace GSTNativeSmoothPrimePencil
attribute [local instance] Classical.decEq
open GSTNativeDependentWeightedPencil GSTNativeSmoothLocalUnitPulse GSTNativeWeightedPencil
open GSTNativeJacobianPulse IsLocalRing
universe u
variable {K A B : Type u} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [Fintype B] [DecidableEq B]
theorem smooth_actual_prime_pencil_lengths (P : B → Ideal A) [∀ b, (P b).IsPrime]
    [∀ b, IsNoetherianRing (Localization.AtPrime (P b))]
    [∀ b, Algebra.EssFiniteType K (Localization.AtPrime (P b))]
    [∀ b, Algebra.FormallySmooth K (Localization.AtPrime (P b))]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (hpos : ∀ b, maximalIdeal (Localization.AtPrime (P b)) ≠ ⊥)
    (c : B → K) :
    ∃ U V : A, ∀ b t, Module.length (Localization.AtPrime (P b))
      ((Localization.AtPrime (P b)) ⧸
        jacIdeal (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V))
          (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
              d (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V)))) =
      if t=c b then 2 else 1 := by
  classical
  let R := fun b => Localization.AtPrime (P b)
  let I := fun b => Fin (Module.finrank (ResidueField (R b)) (CotangentSpace (R b)))
  have hpar : ∀ b, ∃ (x : I b → R b) (δ : I b → Derivation K (R b) (R b)),
      Ideal.span (Set.range x) = maximalIdeal (R b) ∧
      ∀ i k, residue (R b) (δ i (x k)) = if i=k then 1 else 0 :=
    fun b => native_normal_parameters_derivations (K := K) (R := R b)
  choose x δ hx hδ using hpar
  have hI : ∀ b, Nonempty (I b) := by
    intro b
    by_contra h
    have he : Set.range (x b) = ∅ := by
      ext y
      constructor
      · rintro ⟨i,hi⟩
        exact False.elim (h ⟨i⟩)
      · simp
    exact hpos b (by rw [← hx b,he,Ideal.span_empty])
  let i₀ : ∀ b,I b := fun b => Classical.choice (hI b)
  have h₂ : ∀ b, (2 : ResidueField (R b)) ≠ 0 := by
    intro b
    letI : CharZero (ResidueField (R b)) := Algebra.charZero_of_charZero K _
    norm_num
  have h₃ : ∀ b, (3 : ResidueField (R b)) ≠ 0 := by
    intro b
    letI : CharZero (ResidueField (R b)) := Algebra.charZero_of_charZero K _
    norm_num
  exact actual_dependent_prime_pencil_lengths P hincomp x i₀ c
    (fun _ d => d) δ hx hδ h₂ h₃

theorem smooth_actual_prime_pencil_stable (P : B → Ideal A) [∀ b, (P b).IsPrime]
    [∀ b, IsNoetherianRing (Localization.AtPrime (P b))]
    [∀ b, Algebra.EssFiniteType K (Localization.AtPrime (P b))]
    [∀ b, Algebra.FormallySmooth K (Localization.AtPrime (P b))]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (hpos : ∀ b, maximalIdeal (Localization.AtPrime (P b)) ≠ ⊥)
    (c : B → K) :
    ∃ U V : A, ∀ b t (h : Localization.AtPrime (P b)),
      h ∈ (maximalIdeal (Localization.AtPrime (P b)))^4 → Module.length (Localization.AtPrime (P b))
      ((Localization.AtPrime (P b)) ⧸
        jacIdeal (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V)+h)
          (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
              d (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V)+h))) =
      if t=c b then 2 else 1 := by
  classical
  let R := fun b => Localization.AtPrime (P b)
  let I := fun b => Fin (Module.finrank (ResidueField (R b)) (CotangentSpace (R b)))
  have hpar : ∀ b, ∃ (x : I b → R b) (δ : I b → Derivation K (R b) (R b)),
      Ideal.span (Set.range x) = maximalIdeal (R b) ∧
      ∀ i k, residue (R b) (δ i (x k)) = if i=k then 1 else 0 :=
    fun b => native_normal_parameters_derivations (K := K) (R := R b)
  choose x δ hx hδ using hpar
  have hI : ∀ b, Nonempty (I b) := by
    intro b
    by_contra h
    have he : Set.range (x b) = ∅ := by
      ext y
      constructor
      · rintro ⟨i,hi⟩
        exact False.elim (h ⟨i⟩)
      · simp
    exact hpos b (by rw [← hx b,he,Ideal.span_empty])
  let i₀ : ∀ b,I b := fun b => Classical.choice (hI b)
  have h₂ : ∀ b, (2 : ResidueField (R b)) ≠ 0 := by
    intro b
    letI : CharZero (ResidueField (R b)) := Algebra.charZero_of_charZero K _
    norm_num
  have h₃ : ∀ b, (3 : ResidueField (R b)) ≠ 0 := by
    intro b
    letI : CharZero (ResidueField (R b)) := Algebra.charZero_of_charZero K _
    norm_num
  obtain ⟨U,V,hUV⟩ := actual_dependent_prime_pencil P hincomp x i₀ c
    (fun _ d => d) δ hx hδ h₂ h₃
  refine ⟨U,V,?_⟩
  intro b t h hh
  obtain ⟨u,hu,hmem⟩ := hUV b
  have he : (algebraMap A (R b) (U+algebraMap K A t*V)+h)-u*pencilModel (x b) (i₀ b) (c b) t =
      (algebraMap A (R b) (U+algebraMap K A t*V)-u*pencilModel (x b) (i₀ b) (c b) t)+h := by ring
  have hs : (algebraMap A (R b) (U+algebraMap K A t*V)+h)-u*pencilModel (x b) (i₀ b) (c b) t ∈
      (maximalIdeal (R b))^4 := by
    rw [he]
    exact ((maximalIdeal (R b))^4).add_mem (hmem t).1 hh
  exact pencil_sample_length (x b) (i₀ b) (c b) t (fun d => d) (δ b) (hx b)
    (hδ b) (h₂ b) (h₃ b) _ u hu hs

/-- Actual positive-height local prime has nonzero maximal ideal. -/
theorem positive_height_maximal_ne_bot (P : Ideal A) [P.IsPrime]
    (hp : P.height ≠ 0) :
    maximalIdeal (Localization.AtPrime P) ≠ ⊥ := by
  intro he
  have hf : IsField (Localization.AtPrime P) := (isField_iff_maximalIdeal_eq).mpr he
  have hd := ringKrullDim_eq_zero_of_isField hf
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)] at hd
  exact hp (by exact_mod_cast hd)

end GSTNativeSmoothPrimePencil
