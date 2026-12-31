import GSTNativeCenteredPatchBirth
import GSTNativeHomogeneousCutGeneration

/-! Realize the seven centered local GST return sections by a common
homogeneous degree on the original projective carrier. This is an
actual section-side admission, not a Hodge-class comparison. -/
noncomputable section
namespace GSTNativeCenteredHomogeneousPatch
open GSTNativeCenteredPatchBirth GSTNativeHomogeneousCutGeneration
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeLinearAxisHomogenization
open GSTNativeEmbeddedLinearAxisPencil

universe u
variable {σ K : Type u} [Field K] {X : Scheme.{u}}
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

/-- Centered seven labels: 00,20,01,21,10,02,12. -/
def params {R : Type*} [Semiring R] (i : Fin 7) : R×R :=
  if i.val=0 then (0,0) else if i.val=1 then (2,0)
  else if i.val=2 then (0,1) else if i.val=3 then (2,1)
  else if i.val=4 then (1,0) else if i.val=5 then (0,2) else (1,2)

/-- One common homogeneous degree on the actual original X for all
seven local centered-interaction sections. Each normalized section has
the independently controlled exact incoming jets and the interacting
center jet. The local separating evaluations are genuine input marks. -/
theorem original_X_homogeneous_patch (a : MvPolynomial σ K)
    (ha : a.IsHomogeneous 1)
    (ev : Fin 3 → embeddedA X e a →+* K)
    (c : K →+* embeddedA X e a)
    (hc : ∀ i x, ev i (c x)=x)
    (hsep : ∀ i j,i≠j → ∃ v,ev i v≠ev j v)
    (m : ℕ) :
    ∃ f g : embeddedA X e a, ∀ H : embeddedA X e a,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ P : Fin 7 → MvPolynomial σ K,
          ∃ hp : ∀ i, (P i).IsHomogeneous N,
          ∀ i, let ab := params (R:=embeddedA X e a) i
               let w := actualFrac X e a ha N (P i) (hp i)
               w = sectionAt H f g ab.1 ab.2 ∧
               w-(H+ab.1) ∈ (RingHom.ker (ev 0))^m ∧
               w-(H+ab.2) ∈ (RingHom.ker (ev 1))^m ∧
               w-(H+ab.1+ab.2+ab.1*ab.2) ∈ (RingHom.ker (ev 2))^m := by
  obtain ⟨f,g,hfg⟩:=exact_interaction ev c hc hsep m
  refine ⟨f,g,fun H=>?_⟩
  let v : Fin 7 → embeddedA X e a := fun i =>
    sectionAt H f g (params (R:=embeddedA X e a) i).1 (params (R:=embeddedA X e a) i).2
  obtain ⟨N₀,hh⟩ := actual_homogeneous_family e a ha v
  refine ⟨N₀,fun N hN=>?_⟩
  obtain ⟨P,hp,hP⟩:=hh N hN
  refine ⟨P,hp,fun i=>?_⟩
  dsimp only
  rw [hP i]
  exact ⟨rfl,hfg H _ _⟩

#print axioms original_X_homogeneous_patch
end GSTNativeCenteredHomogeneousPatch
