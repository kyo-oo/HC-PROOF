import GSTNativeScreenedPencilEncoder
import GSTNativeCommonCoefficientModel

/-! A finite coefficient model for the genuine fixed projective pencil.
Every actual affine chart has a finite presentation obtained from its
smooth structure morphism, and every sampled section descends over a
single countable field.  This field is chosen before the perturbation or
bad support point. -/
noncomputable section
namespace GSTNativePencilCoefficientModel
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeJacobianSmoothGlue GSTNativeLinearAxisJacobianSheaf
open GSTNativeCommonCoefficientModel
open GSTNativeFiniteCoefficientChart
open GSTNativeScreenedPencilEncoder GSTNativeAugmentedAxisCover
open GSTNativeGlobalPerturbBank
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq

variable {E I J : Type} [Field E] [CharZero E] [Finite I] [Finite J]
variable {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra E (A i)]

/-- Simultaneous presentations and actual section representatives, with
the evaluation equality certified for every section in every chart. -/
structure SectionModel (s : ∀ i, J → A i) where
  n : I → ℕ
  m : I → ℕ
  P : ∀ i, Algebra.Presentation E (A i) (Fin (n i)) (Fin (m i))
  r : ∀ i, J → MvPolynomial (Fin (n i)) E
  repr : ∀ i j, MvPolynomial.aeval (P i).val (r i j) = s i j

variable {s : ∀ i, J → A i}

def SectionModel.field (M : SectionModel (E:=E) s) : IntermediateField ℚ E :=
  commonField M.P M.r ∅

instance SectionModel.countable (M : SectionModel (E:=E) s) : Countable M.field :=
  commonField_countable M.P M.r ∅ Set.finite_empty

instance SectionModel.hasCoeffs (M : SectionModel (E:=E) s) (i : I) :
    (M.P i).HasCoeffs M.field :=
  commonHasCoeffs M.P M.r ∅ i

open scoped TensorProduct in
theorem SectionModel.actual_section_lifts (M : SectionModel (E:=E) s) (i : I) (j : J) :
    ∃ q : (M.P i).ModelOfHasCoeffs M.field,
      (M.P i).tensorModelOfHasCoeffsEquiv M.field (1 ⊗ₜ q) = s i j := by
  obtain ⟨q,hq⟩ := actual_sections_lift M.P M.r ∅ i j
  exact ⟨q,hq.trans (M.repr i j)⟩

/-- No independently supplied chart model is needed. -/
theorem exists_section_model [∀ i, Algebra.FiniteType E (A i)]
    (s : ∀ i, J → A i) : Nonempty (SectionModel (E:=E) s) := by
  classical
  choose n m hP using fun i => exists_finite_chart_presentation (E:=E) (A:=A i)
  let P (i : I) := (hP i).some
  obtain ⟨r,hr⟩ := exists_common_section_representatives P s
  exact ⟨⟨n,m,P,r,hr⟩⟩

variable {X : Scheme.{0}} (g : X ⟶ Spec (.of E)) [Smooth g]
    (U : I → X.affineOpens)

theorem exists_actual_section_model (s : ∀ i, J → Γ(X,(U i).1)) :
    letI : ∀ i, Algebra E Γ(X,(U i).1) := fun i => sectionAlgebra (baseScalar g) (U i).1
    Nonempty (SectionModel (E:=E) s) := by
  letI : ∀ i, Algebra E Γ(X,(U i).1) := fun i => sectionAlgebra (baseScalar g) (U i).1
  letI : ∀ i, Algebra.Smooth E Γ(X,(U i).1) := fun i => (scalarMap_smooth g (U i)).toAlgebra
  letI : ∀ i, Algebra.FiniteType E Γ(X,(U i).1) := fun i => inferInstance
  exact exists_section_model s

section Pencil

variable {σ : Type} [Fintype σ] [Infinite E]
variable [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=E))} [IsClosedImmersion e]
variable {S : Finset X} {c : S → E}

/-- We list the baseline and all selected scalar samples and every
individual perturbation section. No scalar coefficient depending on a
bad point or the ultimate screened parameter enters this list. -/
abbrev PencilIndex (P : PaddedBankPencil e g S c) :=
  Option S ⊕ BankIdx (I:=P.generators) (σ:=σ)

def sample (c : S → E) (t₀ : E) : Option S → E
  | none => t₀
  | some b => c b

theorem sample_range (c : S → E) (t₀ : E) :
    Set.range (sample c t₀) = Set.insert t₀ (Set.range c) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | none => exact Set.mem_insert _ _
    | some b => exact Set.mem_insert_of_mem _ ⟨b,rfl⟩
  · intro hx
    rcases Set.mem_insert_iff.mp hx with h | ⟨b,hb⟩
    · exact ⟨none,h.symm⟩
    · exact ⟨some b,hb⟩

def sampledPolynomial (P : PaddedBankPencil e g S c) (t₀ : E)
    (j : PencilIndex g P) : MvPolynomial σ E :=
  match j with
  | Sum.inl a => P.F + C (sample c t₀ a) * P.G
  | Sum.inr b => sectionAt (fun i : P.generators => (i : MvPolynomial σ E)) P.degrees P.N b

theorem sampledPolynomial_hom (P : PaddedBankPencil e g S c) (t₀ : E)
    (j : PencilIndex g P) : (sampledPolynomial g P t₀ j).IsHomogeneous P.N := by
  cases j with
  | inl a =>
    exact P.homogeneousF.add (by simpa using (isHomogeneous_C σ (sample c t₀ a)).mul P.homogeneousG)
  | inr b => exact sectionAt_homogeneous _ _ _ P.homogeneous P.large b

/-- Use all axes, including the common bank chart, to obtain a genuinely
finite common field covering every required sample and perturbation. -/
def pencilSections (P : PaddedBankPencil e g S c) (t₀ : E)
    (i : Option σ) (j : PencilIndex g P) :
    Γ(X,(chart e (axes P.ell) (axes_homogeneous P.ell P.hell) i).1) :=
  localSection e (axes P.ell) (axes_homogeneous P.ell P.hell) i P.N
    (sampledPolynomial g P t₀ j) (sampledPolynomial_hom g P t₀ j)

theorem exists_pencil_coefficient_model (P : PaddedBankPencil e g S c) (t₀ : E) :
    let U := chart e (axes P.ell) (axes_homogeneous P.ell P.hell)
    letI : ∀ i, Algebra E Γ(X,(U i).1) := fun i => sectionAlgebra (baseScalar g) (U i).1
    Nonempty (SectionModel (E:=E) (pencilSections g P t₀)) := by
  dsimp only
  exact exists_actual_section_model g _ (pencilSections g P t₀)

end Pencil

end GSTNativePencilCoefficientModel
#print axioms GSTNativePencilCoefficientModel.exists_actual_section_model
#print axioms GSTNativePencilCoefficientModel.exists_pencil_coefficient_model
