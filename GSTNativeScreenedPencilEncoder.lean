import GSTNativeActualPrimeBank
import GSTNativeAugmentedAxisCover
import GSTNativeGeometricPerturbBank
import GSTNativePulseCycleAssembly
import GSTNativeActualHomogeneousLength

/-! Assemble the actual homogeneous native pulse encoder for a finite
bank of positive-codimension points. The same fourth-order perturbation
bank serves every sample, and the only remaining existence receipt is
simultaneous global support screening. No class-surjectivity premise. -/
noncomputable section
namespace GSTNativeScreenedPencilEncoder
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeLinearAxisJacobianSheaf GSTNativeProjectiveScalar
open GSTNativeActualPrimeBank GSTNativeAugmentedAxisCover
open GSTNativeGlobalPerturbBank GSTNativeNormalizedGenerator
open GSTNativeProjectiveBankGenerators GSTNativePulseCycleAssembly
open GSTNativeActualHomogeneousLength
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{u}} [X.IsSeparated]
variable (e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
variable (f : X ⟶ Spec (.of K)) [Smooth f]

def pencilPolynomial (F G H : MvPolynomial σ K) (t : K) := F + C t * G + H

theorem pencilPolynomial_hom {N : ℕ} {F G H : MvPolynomial σ K}
    (hF : F.IsHomogeneous N) (hG : G.IsHomogeneous N)
    (hH : H.IsHomogeneous N) (t : K) : (pencilPolynomial F G H t).IsHomogeneous N := by
  unfold pencilPolynomial
  exact (hF.add (by simpa using (isHomogeneous_C σ t).mul hG)).add hH

/-- Actual pulse sections and a single bank of fourth-order perturbations
whose coefficients are not yet chosen. Every bank-length receipt holds
for all perturbations and all sample levels. -/
structure PaddedBankPencil (S : Finset X) (c : S → K) where
  ell : MvPolynomial σ K
  hell : ell.IsHomogeneous 1
  bankInAxis : ∀ b : S, (b : X) ∈ embeddedU X e ell
  generators : Finset (MvPolynomial σ K)
  degrees : generators → ℕ
  homogeneous : ∀ i : generators, (i : MvPolynomial σ K).IsHomogeneous (degrees i)
  vanishing : ∀ x ∈ (⋃ w ∈ S, closure ({w} : Set X)), ∀ i : generators,
      (i : MvPolynomial σ K) ∈ (e x).asHomogeneousIdeal
  offBank : ∀ x ∉ (⋃ w ∈ S, closure ({w} : Set X)), ∃ i : generators,
      (i : MvPolynomial σ K) ∉ (e x).asHomogeneousIdeal
  N : ℕ
  large : ∀ i : generators, 4 * degrees i + 1 ≤ N
  F : MvPolynomial σ K
  G : MvPolynomial σ K
  homogeneousF : F.IsHomogeneous N
  homogeneousG : G.IsHomogeneous N
  weights : ∀ (θ : GSTNativeGlobalPerturbBank.BankIdx (I:=generators) (σ:=σ) → K) (t : K) (b : S),
      stalkLength (nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) f N
        (pencilPolynomial F G (perturb (fun i : generators => (i : MvPolynomial σ K)) degrees N θ) t)
        (pencilPolynomial_hom homogeneousF homogeneousG
          (perturb_homogeneous _ _ _ homogeneous large θ) t)) (b : X) =
      if t = c b then 2 else 1

variable {e f}
variable {S : Finset X} {c : S → K}

abbrev PaddedBankPencil.Params (P : PaddedBankPencil e f S c) :=
  GSTNativeGlobalPerturbBank.BankIdx (I:=P.generators) (σ:=σ) → K

def PaddedBankPencil.pulse (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t : K) : X.IdealSheafData :=
  nativeJacobianSheaf e (axes P.ell) (axes_homogeneous P.ell P.hell) f P.N
    (pencilPolynomial P.F P.G (perturb (fun i : P.generators => (i : MvPolynomial σ K)) P.degrees P.N θ) t)
    (pencilPolynomial_hom P.homogeneousF P.homogeneousG
      (perturb_homogeneous _ _ _ P.homogeneous P.large θ) t)

theorem PaddedBankPencil.stalk_weights (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t : K) (b : S) :
    stalkLength (P.pulse θ t) (b : X) = if t = c b then 2 else 1 :=
  P.weights θ t b

/-- Only global support must still be screened. No class or atom
coefficient is assumed here. -/
def PaddedBankPencil.Screened (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t₀ : K) : Prop :=
  (∀ t ∈ Set.insert t₀ (Set.range c),
    ((P.pulse θ t).support : Set X) ⊆ ⋃ w ∈ S, closure ({w} : Set X))

/-- The simultaneous screened samples differentiate to actual individual
native atoms, and all coefficients are genuine canonical stalk lengths. -/
theorem PaddedBankPencil.screened_exact (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t₀ : K) (hp : ℕ)
    (hgrade : ∀ x ∈ S, Order.coheight x = hp)
    (hc : Function.Injective c) (hbase : ∀ b, t₀ ≠ c b)
    (hScreen : P.Screened θ t₀) :
    (∀ t ∈ Set.insert t₀ (Set.range c),
      (pulseCycle (P.pulse θ t) S).support ⊆ {x : X | Order.coheight x = hp} ∧
      ∀ x, Order.coheight x = hp →
        stalkLength (P.pulse θ t) x ≠ ⊤ ∧
        (pulseCycle (P.pulse θ t) S) x = (stalkLength (P.pulse θ t) x).toNat) ∧
    (∀ b : S, pulseCycle (P.pulse θ (c b)) S - pulseCycle (P.pulse θ t₀) S =
      Function.locallyFinsuppWithin.single (b : X) (1 : ℚ)) := by
  constructor
  · intro t ht
    apply pulseCycle_exact _ _ _ hgrade (hScreen t ht)
    intro x hx
    rw [P.stalk_weights θ t ⟨x,hx⟩]
    split <;> simp
  · intro b
    apply pulseCycle_difference _ _ hp S b b.2 hgrade
      (hScreen t₀ (Set.mem_insert _ _))
      (hScreen (c b) (Set.mem_insert_of_mem _ ⟨b,rfl⟩))
    · intro x hx
      rw [P.stalk_weights θ t₀ ⟨x,hx⟩, if_neg (hbase _)]
    · intro x hx
      rw [P.stalk_weights θ (c b) ⟨x,hx⟩]
      have he : c b = c ⟨x,hx⟩ ↔ x = (b : X) := by
        constructor
        · intro h
          exact congrArg Subtype.val (hc h).symm
        · intro h
          exact congrArg c (Subtype.ext h.symm)
      by_cases hh : x = (b : X)
      · simp [hh,he.mpr hh]
      · have hn : c b ≠ c ⟨x,hx⟩ := fun h => hh (he.mp h)
        simp [hh,hn]


open GSTNativeGeometricPerturbBank

/-- Exact actual bank and stable pencil, on the original smooth
projective scheme. Distinct equal-coheight points supply all the prime
incomparability and positive-height requirements automatically. -/
theorem exists_padded_bank_pencil (p : ℕ) (hp : 0 < p)
    (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hover : e ≫ projectiveBase = f) : Nonempty (PaddedBankPencil e f S c) := by
  obtain ⟨ell,hell,hmem,hr⟩ :=
    actual_projective_common_prime_bank X e p hp (fun b : S => (b : X))
      Subtype.val_injective (fun b => hgrade b b.2)
  let a := axes ell
  let ha := axes_homogeneous ell hell
  let U := embeddedU X e ell
  let hU : IsAffineOpen U :=
    (Proj.isAffineOpen_basicOpen _ _ hell zero_lt_one).preimage e
  let P : S → PrimeSpectrum (embeddedA X e ell) := fun b => hU.primeIdealOf ⟨b,hmem b⟩
  have hpos : ∀ b, (P b).asIdeal.height ≠ 0 := by
    intro b
    exact hr.2.2.2 b
  have hinc : ∀ b j, b ≠ j → ¬ (P j).asIdeal ≤ (P b).asIdeal := by
    intro b j hb
    exact hr.2.2.1 b j hb
  let Q : S → PrimeSpectrum (embeddedA X e (a none)) := P
  obtain ⟨N₁,hN₁⟩ :=
    actual_homogeneous_sheaf_pencil_stable e a ha f hover none Q hinc hpos c
  obtain ⟨B⟩ := exists_geometric_bank X e S
  obtain ⟨N₂,hN₂⟩ := exists_common_degree B.d
  let N := max N₁ N₂
  have hlarge : ∀ i : B.equations, 4 * B.d i + 1 ≤ N :=
    hN₂ N (le_max_right _ _)
  obtain ⟨F,G,hF,hG,hstable⟩ := hN₁ N (le_max_left _ _)
  refine ⟨⟨ell,hell,hmem,B.equations,B.d,B.homogeneous,
    B.vanishes,B.separates,N,hlarge,F,G,hF,hG,?_⟩⟩
  intro θ t b
  let H := perturb B.g B.d N θ
  let hH := perturb_homogeneous B.g B.d N B.homogeneous hlarge θ
  have hvan : ∀ b : S, algebraMap (embeddedA X e (a none)) (Localization.AtPrime (Q b).asIdeal)
        (actualFrac X e (a none) (ha none) N H hH) ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime (Q b).asIdeal))^4 := by
    intro w
    have hB : (w : X) ∈ ⋃ x ∈ S, closure ({x} : Set X) := by
      exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨w.2,subset_closure (by simp)⟩⟩
    exact B.preserve N hlarge ell hell hU w (hmem w) hB θ
  obtain ⟨hQ,hweights⟩ := hstable t H hH hvan
  have hpoint : (chart e a ha none).2.fromSpec (Q b) = (b : X) :=
    hU.fromSpec_primeIdealOf ⟨b,hmem b⟩
  have hweight := hweights b
  rw [hpoint] at hweight
  exact hweight

/-- A simultaneous support screen now suffices for the complete exact
finite native pulse encoder. This screen is not a Hodge-direction receipt. -/
theorem actual_screened_bank_encoder (p : ℕ) (hp : 0 < p)
    (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hover : e ≫ projectiveBase = f)
    (t₀ : K) (hc : Function.Injective c) (hbase : ∀ b, t₀ ≠ c b)
    (screen : ∀ P : PaddedBankPencil e f S c, ∃ θ : P.Params, P.Screened θ t₀) :
    ∃ P : PaddedBankPencil e f S c, ∃ θ : P.Params,
      P.Screened θ t₀ ∧
      (∀ t ∈ Set.insert t₀ (Set.range c),
        (pulseCycle (P.pulse θ t) S).support ⊆ {x : X | Order.coheight x = p} ∧
        ∀ x, Order.coheight x = p →
          stalkLength (P.pulse θ t) x ≠ ⊤ ∧
          (pulseCycle (P.pulse θ t) S) x = (stalkLength (P.pulse θ t) x).toNat) ∧
      (∀ b : S, pulseCycle (P.pulse θ (c b)) S - pulseCycle (P.pulse θ t₀) S =
        Function.locallyFinsuppWithin.single (b : X) (1 : ℚ)) := by
  obtain ⟨P⟩ := exists_padded_bank_pencil p hp hgrade hover
  obtain ⟨θ,hθ⟩ := screen P
  exact ⟨P,θ,hθ,P.screened_exact θ t₀ p hgrade hc hbase hθ⟩

#print axioms exists_padded_bank_pencil
#print axioms PaddedBankPencil.screened_exact
#print axioms actual_screened_bank_encoder
end GSTNativeScreenedPencilEncoder
