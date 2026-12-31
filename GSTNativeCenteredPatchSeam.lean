import GSTNativeCenteredPatchBirth

/-! Exact cancellation for all independent incoming measured patch charges.
The quotient reads are actual affine ideal-power jets. No assertion that
a global Hodge detector or physical charge factors through them. -/
noncomputable section
namespace GSTNativeCenteredPatchSeam
open GSTNativeCenteredPatchBirth
variable {R K : Type*} [CommRing R] [Field K]

def localSeam (P Q : Ideal R) (m : Nat)
    (L : R ⧸ P^m → ℚ) (Rr : R ⧸ Q^m → ℚ) (baseline : ℚ) (x : R) : ℚ :=
  L (Ideal.Quotient.mk (P^m) x) + Rr (Ideal.Quotient.mk (Q^m) x) + baseline

def centeredCharge (charge : R→ℚ) (H f g a b : R) : ℚ :=
  charge (sectionAt H f g a b) - charge (sectionAt H f g a 0) -
    charge (sectionAt H f g 0 b) + charge (sectionAt H f g 0 0)

/-- Arbitrary nonlinear independent incoming patch charges cancel exactly
on the actual centered geometric section family. -/
theorem exact_centered_seam (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x,ev i (c x)=x)
    (hsep : ∀ i j,i≠j→∃ v:R,ev i v≠ev j v)
    (m : Nat) :
    ∃ f g:R, ∀ (H a b:R)
      (L : R ⧸ (RingHom.ker (ev 0))^m → ℚ)
      (Rr : R ⧸ (RingHom.ker (ev 1))^m → ℚ)
      (base : ℚ),
      centeredCharge (localSeam (RingHom.ker (ev 0)) (RingHom.ker (ev 1)) m L Rr base)
        H f g a b = 0 ∧
      sectionAt H f g a b-(H+a+b+a*b) ∈ (RingHom.ker (ev 2))^m := by
  obtain ⟨f,g,h⟩ := exact_interaction ev c hc hsep m
  refine ⟨f,g,fun H a b L Rr base=>⟨?_,(h H a b).2.2⟩⟩
  have hL (a b:R) :
      Ideal.Quotient.mk ((RingHom.ker (ev 0))^m) (sectionAt H f g a b) =
      Ideal.Quotient.mk ((RingHom.ker (ev 0))^m) (H+a) :=
    Ideal.Quotient.eq.mpr (h H a b).1
  have hR (a b:R) :
      Ideal.Quotient.mk ((RingHom.ker (ev 1))^m) (sectionAt H f g a b) =
      Ideal.Quotient.mk ((RingHom.ker (ev 1))^m) (H+b) :=
    Ideal.Quotient.eq.mpr (h H a b).2.1
  simp only [centeredCharge,localSeam,hL,hR,add_zero]
  ring

/-- The seven-return weighted charge also cancels, with one fixed
independent incoming measurement law for all returns. -/
theorem exact_seven_return_seam (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x,ev i (c x)=x)
    (hsep : ∀ i j,i≠j→∃ v:R,ev i v≠ev j v)
    (m : Nat) :
    ∃ f g:R, ∀ H:R,
      ∀ (L : R ⧸ (RingHom.ker (ev 0))^m → ℚ)
      (Rr : R ⧸ (RingHom.ker (ev 1))^m → ℚ) (base:ℚ),
      4*centeredCharge (localSeam (RingHom.ker (ev 0)) (RingHom.ker (ev 1)) m L Rr base) H f g 2 1 +
      3*centeredCharge (localSeam (RingHom.ker (ev 0)) (RingHom.ker (ev 1)) m L Rr base) H f g 1 2 = 0 := by
  obtain ⟨f,g,h⟩:=exact_centered_seam ev c hc hsep m
  refine ⟨f,g,fun H L Rr base=>?_⟩
  rw [(h H 2 1 L Rr base).1,(h H 1 2 L Rr base).1]
  norm_num

#print axioms exact_centered_seam
#print axioms exact_seven_return_seam
end GSTNativeCenteredPatchSeam
