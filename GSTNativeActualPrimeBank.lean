import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.Height
import GSTNativeEmbeddedLinearAxisPencil
import GSTNativeSchemeLocalUnitPulse

/-! # Genuine finite prime banks on the original scheme
Actual scheme coheight is prime-ideal height on every affine chart
that contains the point. Equal finite coheight and distinct points
therefore give incomparable chart primes. The local quotient belongs
to the original scheme stalk, not an abstract model ring. -/
noncomputable section
namespace GSTNativeActualPrimeBank
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeEmbeddedLinearAxisPencil GSTNativeLinearAxisChart
open GSTNativeSchemeLocalUnitPulse
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

def chartPrime (x : U) : Ideal Γ(X,U) := (hU.primeIdealOf x).asIdeal

instance (x : U) : (chartPrime hU x).IsPrime :=
  (hU.primeIdealOf x).isPrime

theorem chartPrime_height (x : U) :
    (chartPrime hU x).height = Order.coheight (x : X) := by
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) (chartPrime hU x) := hU.isLocalization_stalk x
  exact WithBot.coe_eq_coe.mp
    ((IsLocalization.AtPrime.ringKrullDim_eq_height (chartPrime hU x) (X.presheaf.stalk x)).symm.trans
      (ringKrullDim_stalk_eq_coheight (x : X)))

theorem chartPrime_injective : Function.Injective (chartPrime hU) := by
  intro x y h
  have he : hU.primeIdealOf x = hU.primeIdealOf y := PrimeSpectrum.ext h
  apply Subtype.ext
  rw [← hU.fromSpec_primeIdealOf x, ← hU.fromSpec_primeIdealOf y, he]

theorem chartPrime_incomparable {p : ℕ} (x y : U)
    (hx : Order.coheight (x : X) = p) (hy : Order.coheight (y : X) = p)
    (hne : x ≠ y) : ¬ chartPrime hU x ≤ chartPrime hU y := by
  intro h
  letI : (chartPrime hU x).FiniteHeight :=
    (chartPrime hU x).finiteHeight_iff.mpr (Or.inr (by rw [chartPrime_height hU x, hx]; exact ENat.natCast_ne_top p))
  have hxy : chartPrime hU x = chartPrime hU y :=
    Ideal.eq_of_le_of_height_le (chartPrime hU x) h (by rw [chartPrime_height hU x, chartPrime_height hU y,hx,hy])
  exact hne (chartPrime_injective hU hxy)

theorem chartPrime_height_pos {p : ℕ} (hp : 0 < p) (x : U)
    (hx : Order.coheight (x : X) = p) : (chartPrime hU x).height ≠ 0 := by
  rw [chartPrime_height hU x, hx]
  exact_mod_cast hp.ne'

/-- Canonical actual-stalk localization isomorphism, respecting all
chart germs (and hence their actual quotient/Jacobian ideals). -/
def primeStalkEquiv (x : U) :
    Localization.AtPrime (chartPrime hU x) ≃ₐ[Γ(X,U)] X.presheaf.stalk x := by
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) (chartPrime hU x) :=
    hU.isLocalization_stalk x
  exact IsLocalization.algEquiv (chartPrime hU x).primeCompl _ _

theorem primeStalkEquiv_germ (x : U) (s : Γ(X,U)) :
    primeStalkEquiv hU x (algebraMap Γ(X,U) (Localization.AtPrime (chartPrime hU x)) s) =
      X.presheaf.germ U x x.2 s :=
  (primeStalkEquiv hU x).commutes s

variable {σ K : Type u} [Field K] [Infinite K] {B : Type*} [Finite B]

/-- All the genuine points of equal positive codimension lie on a common
linear axis and their chart primes satisfy the exact independent-pencil
input, with no height or incomparability hypothesis remaining. -/
theorem actual_projective_common_prime_bank (X : Scheme.{u})
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (p : ℕ) (hp : 0 < p) (x : B → X) (hx : Function.Injective x)
    (hcodim : ∀ b, Order.coheight (x b) = p) :
    ∃ a : MvPolynomial σ K, ∃ ha : a.IsHomogeneous 1,
    ∃ hmem : ∀ b, x b ∈ embeddedU X e a,
      let hU : IsAffineOpen (embeddedU X e a) :=
        (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
      let P : B → Ideal (embeddedA X e a) := fun b => chartPrime hU ⟨x b,hmem b⟩
      (∀ b, (P b).IsPrime) ∧ (∀ b, (P b).height = p) ∧
        (∀ i j, i ≠ j → ¬ P j ≤ P i) ∧ (∀ b, (P b).height ≠ 0) := by
  obtain ⟨a,ha,hmem⟩ := actual_bank_common_axis X e x
  refine ⟨a,ha,hmem,?_⟩
  dsimp only
  let hU : IsAffineOpen (embeddedU X e a) :=
    (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let y : B → embeddedU X e a := fun b => ⟨x b,hmem b⟩
  refine ⟨fun b => inferInstanceAs ((chartPrime hU (y b)).IsPrime), ?_, ?_, ?_⟩
  · intro b
    exact (chartPrime_height hU (y b)).trans (hcodim b)
  · intro i j hij
    exact chartPrime_incomparable hU (y j) (y i) (hcodim j) (hcodim i)
      (fun h => hij ((hx (congrArg Subtype.val h)).symm))
  · intro b
    exact chartPrime_height_pos hU hp (y b) (hcodim b)

#print axioms chartPrime_height
#print axioms chartPrime_incomparable
#print axioms primeStalkEquiv_germ
#print axioms actual_projective_common_prime_bank
end GSTNativeActualPrimeBank
