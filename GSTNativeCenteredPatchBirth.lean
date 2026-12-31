import GSTNativeMarkedFiniteJet

/-! Centered nonlinear patch interaction on genuine affine evaluations.
The theorem concerns actual sections/finite jets, not Hodge-class coverage. -/
noncomputable section
namespace GSTNativeCenteredPatchBirth
open GSTNativeMarkedFiniteJet

variable {R K : Type*} [CommRing R] [Field K]

def sectionAt (H f g a b : R) : R := H+a*f+b*g+a*b*f*g
def centered (H f g a b : R) : R :=
  sectionAt H f g a b - sectionAt H f g a 0 -
    sectionAt H f g 0 b + sectionAt H f g 0 0

theorem centered_eq (H f g a b : R) : centered H f g a b = a*b*f*g := by
  unfold centered sectionAt
  ring

theorem incoming_left (P : Ideal R) (m : Nat) (H f g a b : R)
    (hf : f-1 ∈ P^m) (hg : g ∈ P^m) :
    sectionAt H f g a b - (H+a) ∈ P^m := by
  have h1 : a*(f-1) ∈ P^m := (P^m).mul_mem_left _ hf
  have h2 : b*g ∈ P^m := (P^m).mul_mem_left _ hg
  have h3 : a*b*f*g ∈ P^m := (P^m).mul_mem_left _ hg
  have he : sectionAt H f g a b-(H+a)=a*(f-1)+b*g+a*b*f*g := by
    unfold sectionAt
    ring
  rw [he]
  exact (P^m).add_mem ((P^m).add_mem h1 h2) h3

theorem incoming_right (P : Ideal R) (m : Nat) (H f g a b : R)
    (hf : f ∈ P^m) (hg : g-1 ∈ P^m) :
    sectionAt H f g a b - (H+b) ∈ P^m := by
  have h : sectionAt H f g a b = sectionAt H g f b a := by unfold sectionAt; ring
  rw [h]
  exact incoming_left P m H g f b a hg hf

theorem interior (P : Ideal R) (m : Nat) (H f g a b : R)
    (hf : f-1 ∈ P^m) (hg : g-1 ∈ P^m) :
    sectionAt H f g a b - (H+a+b+a*b) ∈ P^m := by
  have h1 : a*(f-1) ∈ P^m := (P^m).mul_mem_left _ hf
  have h2 : b*(g-1) ∈ P^m := (P^m).mul_mem_left _ hg
  have hfg : f*g-1 ∈ P^m := by
    have he : f*g-1=(f-1)*g+(g-1) := by ring
    rw [he]
    exact (P^m).add_mem ((P^m).mul_mem_right _ hf) hg
  have h3 : a*b*(f*g-1) ∈ P^m := (P^m).mul_mem_left _ hfg
  have he : sectionAt H f g a b-(H+a+b+a*b) =
      a*(f-1)+b*(g-1)+a*b*(f*g-1) := by unfold sectionAt; ring
  rw [he]
  exact (P^m).add_mem ((P^m).add_mem h1 h2) h3

/-- Both incoming jets are exactly independent, while the center measures
the mixed product on the same affine ring and three genuine evaluations. -/
theorem exact_interaction (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x)=x)
    (hsep : ∀ i j, i≠j → ∃ v:R, ev i v≠ev j v)
    (m : Nat) :
    ∃ f g:R, ∀ H a b:R,
      sectionAt H f g a b-(H+a) ∈ (RingHom.ker (ev 0))^m ∧
      sectionAt H f g a b-(H+b) ∈ (RingHom.ker (ev 1))^m ∧
      sectionAt H f g a b-(H+a+b+a*b) ∈ (RingHom.ker (ev 2))^m := by
  classical
  obtain ⟨f,hf⟩:=exact_evaluated_jets ev c hc hsep m (fun i=>if i=1 then 0 else 1)
  obtain ⟨g,hg⟩:=exact_evaluated_jets ev c hc hsep m (fun i=>if i=0 then 0 else 1)
  refine ⟨f,g,fun H a b=>⟨?_,?_,?_⟩⟩
  · exact incoming_left _ m H f g a b (by simpa using hf 0) (by simpa using hg 0)
  · exact incoming_right _ m H f g a b (by simpa using hf 1) (by simpa using hg 1)
  · exact interior _ m H f g a b (by simpa using hf 2) (by simpa using hg 2)

/-- Centered geometric section contrast, including the zero-return baseline. -/
def sevenReturn (H f g : R) : R :=
  4*centered H f g 2 1 + 3*centered H f g 1 2

theorem sevenReturn_eq (H f g : R) : sevenReturn H f g = 14*f*g := by
  unfold sevenReturn
  rw [centered_eq,centered_eq]
  ring

theorem sevenReturn_jets (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x,ev i (c x)=x)
    (hsep : ∀ i j,i≠j→∃ v:R,ev i v≠ev j v)
    (m : Nat) :
    ∃ f g:R, ∀ H:R,
      sevenReturn H f g ∈ (RingHom.ker (ev 0))^m ∧
      sevenReturn H f g ∈ (RingHom.ker (ev 1))^m ∧
      sevenReturn H f g - 14 ∈ (RingHom.ker (ev 2))^m := by
  classical
  obtain ⟨f,hf⟩:=exact_evaluated_jets ev c hc hsep m (fun i=>if i=1 then 0 else 1)
  obtain ⟨g,hg⟩:=exact_evaluated_jets ev c hc hsep m (fun i=>if i=0 then 0 else 1)
  refine ⟨f,g,fun H=>⟨?_,?_,?_⟩⟩
  · rw [sevenReturn_eq]
    exact ((RingHom.ker (ev 0))^m).mul_mem_left _ (by simpa using hg 0)
  · rw [sevenReturn_eq, mul_assoc, mul_comm f g, ← mul_assoc]
    exact ((RingHom.ker (ev 1))^m).mul_mem_left _ (by simpa using hf 1)
  · have hx : f*g-1 ∈ (RingHom.ker (ev 2))^m := by
      have he : f*g-1=(f-1)*g+(g-1) := by ring
      rw [he]
      exact ((RingHom.ker (ev 2))^m).add_mem
        (((RingHom.ker (ev 2))^m).mul_mem_right _ (by simpa using hf 2)) (by simpa using hg 2)
    rw [sevenReturn_eq, show (14:R)*f*g-14=14*(f*g-1) by ring]
    exact ((RingHom.ker (ev 2))^m).mul_mem_left _ hx

#print axioms exact_interaction
#print axioms sevenReturn_eq
#print axioms sevenReturn_jets
end GSTNativeCenteredPatchBirth
