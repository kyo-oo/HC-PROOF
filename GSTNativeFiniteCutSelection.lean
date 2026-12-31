import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Genuine determinant-style selection of minimal normal cut columns.
A finite family already generating the maximal ideal admits an actual
subfamily whose cotangent columns form a basis. Nakayama pays the original
local ideal, not only its radical. Hence the selected cut has true unit
length. No target cohomological direction is used to select columns. -/
noncomputable section
namespace GSTNativeFiniteCutSelection
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem spanning_subfamily {ι : Type*} [Finite ι]
    (f : ι → R) (hf : Ideal.span (Set.range f) = maximalIdeal R) :
    ∃ (a : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → ι),
      Function.Injective a ∧
      Ideal.span (Set.range (f ∘ a)) = maximalIdeal R := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let g : ι → maximalIdeal R := fun i => ⟨f i,hf ▸ Ideal.subset_span ⟨i,rfl⟩⟩
  have hgtop : Submodule.span R (Set.range g) = ⊤ := by
    apply (Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype)
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hf
  let c : ι → CotangentSpace R := (maximalIdeal R).toCotangent ∘ g
  have hctop : Submodule.span (ResidueField R) (Set.range c) = ⊤ := by
    rw [show Set.range c = (maximalIdeal R).toCotangent '' Set.range g from Set.range_comp _ _]
    exact (CotangentSpace.span_image_eq_top_iff (R := R)).mpr hgtop
  obtain ⟨κ,b,hb,hsp,hli⟩ := exists_linearIndependent' (ResidueField R) c
  rw [hctop] at hsp
  letI : Fintype κ := Fintype.ofInjective b hb
  have hcard := finrank_span_eq_card hli
  rw [hsp,finrank_top] at hcard
  let e : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) ≃ κ :=
    Fintype.equivOfCardEq (by simpa using hcard)
  let a := b ∘ e
  have hsub : Submodule.span (ResidueField R) (Set.range (c ∘ a)) = ⊤ := by
    rw [show c ∘ a = (c ∘ b) ∘ e from rfl,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
    exact hsp
  have hgsub : Submodule.span R (Set.range (g ∘ a)) = ⊤ := by
    apply (CotangentSpace.span_image_eq_top_iff (R:=R)).mp
    rw [← Set.range_comp]
    exact hsub
  refine ⟨a,hb.comp e.injective,?_⟩
  have h := congrArg (Submodule.map (maximalIdeal R).subtype) hgsub
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp] at h
  exact h

#print axioms spanning_subfamily
end GSTNativeFiniteCutSelection
