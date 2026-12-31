import GSTNativeWeightedNormalPulse
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Actual simultaneous local weighted source from a finite jet bank.
The joint quotient-surjectivity receipt is a genuine semilocal/CRT
condition. No desired Hodge class is input to the source construction. -/
noncomputable section
namespace GSTNativeBankJetRealization
open scoped BigOperators
open GSTNativeJacobianPulse GSTNativeWeightedNormalPulse

variable {K A B I : Type*} [CommRing K] [CommRing A]

theorem simultaneous_jet_lift
    {R : B → Type*} [∀ b, CommRing (R b)]
    (φ : ∀ b, A →+* R b) (Q : ∀ b, Ideal (R b))
    (hs : Function.Surjective (fun f : A => fun b => Ideal.Quotient.mk (Q b) (φ b f)))
    (f₀ : ∀ b, R b) : ∃ f : A, ∀ b, φ b f - f₀ b ∈ Q b := by
  obtain ⟨f,hf⟩ := hs (fun b => Ideal.Quotient.mk (Q b) (f₀ b))
  refine ⟨f,?_⟩
  intro b
  exact Ideal.Quotient.eq.mp (congrFun hf b)

theorem simultaneous_weighted_normal_pulse
    {R : B → Type*} [∀ b, CommRing (R b)] [∀ b, Algebra K (R b)]
    [∀ b, IsLocalRing (R b)] [Fintype I] [DecidableEq I]
    {D : B → Type*}
    (φ : ∀ b, A →+* R b) (x a : ∀ b, I → R b)
    (w : B → I → ℕ)
    (δ : ∀ b, D b → Derivation K (R b) (R b)) (sel : ∀ b, I → D b)
    (hx : ∀ b, Ideal.span (Set.range (x b)) = IsLocalRing.maximalIdeal (R b))
    (hdet : ∀ b, IsLocalRing.residue (R b)
      (Matrix.of (fun i j : I => a b j * ((w b j+1 : ℕ) : R b) * δ b (sel b i) (x b j))).det ≠ 0)
    (hs : Function.Surjective (fun f : A => fun b =>
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (R b))^(1+∑ i,(w b i-1)+2)) (φ b f))) :
    ∃ f : A, ∀ b, jacIdeal (φ b f) (fun d => δ b d (φ b f)) =
      Ideal.span (Set.range fun j => x b j ^ w b j) := by
  let f₀ : ∀ b, R b := fun b => ∑ j, a b j * x b j^(w b j+1)
  obtain ⟨f,hf⟩ := simultaneous_jet_lift φ
      (fun b => (IsLocalRing.maximalIdeal (R b))^(1+∑ i,(w b i-1)+2)) hs f₀
  refine ⟨f,?_⟩
  intro b
  have h := weighted_normal_pulse (x b) (a b) (w b) (δ b) (sel b)
    (φ b f - f₀ b) (hx b) (hf b) (hdet b)
  have he : (∑ j, a b j * x b j^(w b j+1)) + (φ b f-f₀ b) = φ b f := by
    change f₀ b + (φ b f-f₀ b) = φ b f
    ring
  rw [he] at h
  exact h

end GSTNativeBankJetRealization
