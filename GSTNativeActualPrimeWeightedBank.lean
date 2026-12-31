import GSTNativePrimeJetBank
import GSTNativeWeightedNormalPulse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! One affine function realizes independently chosen weights at every
actual incomparable prime in a finite bank, up to genuine local units.
The conormal, regular local coordinate and derivative receipts are
explicit. This is independent of a requested Hodge class. -/
noncomputable section
namespace GSTNativeActualPrimeWeightedBank
open GSTNativePrimeJetBank GSTNativeWeightedNormalPulse GSTNativeJacobianPulse
open scoped BigOperators
variable {K A B I : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

theorem weighted_prime_bank (P : B → Ideal A) [∀ i, (P i).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (x : ∀ b, I → Localization.AtPrime (P b)) (w : B → I → ℕ)
    {D : B → Type*} (δ : ∀ b, D b → Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)))
    (sel : ∀ b, I → D b)
    (hx : ∀ b, Ideal.span (Set.range (x b)) = IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))
    (hdet : ∀ b, IsLocalRing.residue (Localization.AtPrime (P b))
      (Matrix.of (fun i j : I => ((w b j+1 : ℕ) : Localization.AtPrime (P b)) *
        δ b (sel b i) (x b j))).det ≠ 0)
    (N : ℕ) (hN : ∀ b, 1+∑ i,(w b i-1)+2 ≤ N) :
    ∃ F : A, ∀ b,
      jacIdeal (algebraMap A (Localization.AtPrime (P b)) F)
        (fun d => δ b d (algebraMap A (Localization.AtPrime (P b)) F)) =
      Ideal.span (Set.range fun j => x b j ^ w b j) := by
  classical
  let f₀ : ∀ b, Localization.AtPrime (P b) := fun b => ∑ j, x b j^(w b j+1)
  obtain ⟨F,hF⟩ := independent_localized_jet_bank P hincomp f₀ N
  refine ⟨F,?_⟩
  intro b
  obtain ⟨v,hv,hh⟩ := hF b
  let R := Localization.AtPrime (P b)
  let g := algebraMap A R F - v*f₀ b
  have hg : g ∈ (IsLocalRing.maximalIdeal R)^(1+∑ i,(w b i-1)+2) :=
    (Ideal.pow_le_pow_right (hN b)) hh
  have hscaled : IsLocalRing.residue R
      (Matrix.of (fun i j : I => v*((w b j+1 : ℕ) : R) * δ b (sel b i) (x b j))).det ≠ 0 := by
    let M : Matrix I I R := Matrix.of (fun i j : I =>
      ((w b j+1 : ℕ) : R) * δ b (sel b i) (x b j))
    have em : Matrix.of (fun i j : I => v*((w b j+1 : ℕ) : R) * δ b (sel b i) (x b j)) =
        v • M := by
      ext i j
      change v*((w b j+1 : ℕ) : R) * δ b (sel b i) (x b j) =
        v*(((w b j+1 : ℕ) : R)*δ b (sel b i) (x b j))
      ring
    rw [em,Matrix.det_smul,map_mul,map_pow]
    have hvr : IsLocalRing.residue R v ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit v).mpr hv
    exact mul_ne_zero (pow_ne_zero _ hvr) (hdet b)
  have he := weighted_normal_pulse (x b) (fun _ => v) (w b) (δ b) (sel b) g (hx b) hg hscaled
  have hf : (∑ j, v*x b j^(w b j+1)) + g = algebraMap A R F := by
    rw [←Finset.mul_sum]
    change v*f₀ b + (algebraMap A R F-v*f₀ b) = _
    ring
  rw [hf] at he
  exact he

end GSTNativeActualPrimeWeightedBank
