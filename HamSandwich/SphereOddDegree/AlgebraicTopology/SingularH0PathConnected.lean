import HamSandwich.SphereOddDegree.AlgebraicTopology.SingularH0
import HamSandwich.SphereOddDegree.AlgebraicTopology.SubChainSubspaceBridge
import HamSandwich.SphereOddDegree.AlgebraicTopology.SingularHomologyFunctorAPI
import Mathlib

/-!
# Zeroth homology of path-connected spaces, via the augmentation

We descend the augmentation `ε : C₀(X) → ℤ` to a natural map on degree-0 homology
`H0aug X : H₀(X; ℤ) → ℤ`, and prove it is an isomorphism for nonempty
path-connected spaces.  We also package its subspace variant `subH0aug` and the
naturality needed for the Mayer–Vietoris base-case computation `H₁(S¹) ≅ ℤ`.
-/

open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision

noncomputable section
namespace SphereOddDegree

variable {X : TopCat.{0}}

theorem prev_zero : (ComplexShape.down ℕ).prev 0 = 1 := by
  simp [ComplexShape.prev]

/-
The boundary `∂₁` composed with the augmentation is zero (as a morphism).
-/
theorem aug_comp_boundary_eq_zero (Y : TopCat.{0}) :
    (singularChainComplex ℤ Y).d 1 0 ≫ aug Y = 0 := by
  -- STRIKE 97 (run 46518335023 receipt): singularBoundary is by definition
  -- the differential (Operator:215), so the ext goal is aug_boundary verbatim
  -- at default transparency.
  ext c
  exact aug_boundary c

/-- The augmentation descended to degree-0 homology `H₀(Y;ℤ) → ℤ`. -/
def H0aug (Y : TopCat.{0}) : (singularChainComplex ℤ Y).homology 0 ⟶ ModuleCat.of ℤ ℤ :=
  (singularChainComplex ℤ Y).homologyι 0 ≫
    (singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)

/-
**Naturality of the augmentation.** For a continuous map `f : Y ⟶ Z`, the
augmentation commutes with the induced map on `H₀`.
-/
theorem H0aug_natural {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    (singularHomologyℤ 0).map f ≫ H0aug Z = H0aug Y := by
  unfold H0aug;
  have h_comm : (singularChainℤ.map f).f 0 ≫ aug Z = aug Y := by
    -- STRIKE 97: the aug_boundary span-induction template (SingularH0:163-177,
    -- green) transplanted: both sides are ℤ-linear on the generator span,
    -- and on generators it is singularChainMap_generator + aug_generator.
    ext c
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hc : c ∈ Submodule.span ℤ
        (Set.range (chainGenerator ℤ Y 0)) := by
      rw [chainGenerator_span_top]
      exact Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨τ, rfl⟩ := hy
        rw [show ((singularChainℤ.map f).f 0) = singularChainMap ℤ f 0 from rfl,
            singularChainMap_generator, aug_generator, aug_generator]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul r x _ hx =>
        rw [show ((singularChainℤ.map f).f 0) = singularChainMap ℤ f 0 from rfl]
        simp only [map_smul]
        rw [hx]
  simp +decide [ ← h_comm, ← CategoryTheory.Category.assoc, HomologicalComplex.homologyι, HomologicalComplex.descOpcycles ];
  simp +decide [ HomologicalComplex.sc, HomologicalComplex.homologyι ];
  erw [ CategoryTheory.ShortComplex.homologyι_naturality_assoc ];
  simp +decide [ HomologicalComplex.shortComplexFunctor, HomologicalComplex.descOpcycles ]

/-- `homologyι` at degree `0` of a chain complex is an isomorphism (no outgoing
differential at the bottom). -/
instance isIso_homologyι_zero (Y : TopCat.{0}) :
    IsIso ((singularChainComplex ℤ Y).homologyι 0) :=
  HomologicalComplex.isIso_homologyι (singularChainComplex ℤ Y) 0 ((ComplexShape.down ℕ).next 0)
    rfl ((singularChainComplex ℤ Y).shape _ _ (by simp [ComplexShape.next]))

/-
The augmentation factored through the opcycles (cokernel of `∂₁`) is an
isomorphism, for a nonempty path-connected space.
-/
theorem isIso_descOpcycles_aug (Y : TopCat.{0}) [Nonempty Y] [PathConnectedSpace Y] :
    IsIso ((singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero
      (aug_comp_boundary_eq_zero Y)) := by
  have h_bijective : Function.Bijective (HomologicalComplex.descOpcycles (singularChainComplex ℤ Y) (aug Y) 1 prev_zero (by simp [aug_comp_boundary_eq_zero])).hom := by
    constructor;
    · intro x y hxy
      obtain ⟨c, hc⟩ : ∃ c : singularChainGroup ℤ Y 0, (singularChainComplex ℤ Y).pOpcycles 0 c = x := by
        exact ( ModuleCat.epi_iff_surjective _ ).mp ( by infer_instance ) x
      obtain ⟨d, hd⟩ : ∃ d : singularChainGroup ℤ Y 0, (singularChainComplex ℤ Y).pOpcycles 0 d = y := by
        have := ( ModuleCat.epi_iff_surjective ( HomologicalComplex.pOpcycles ( singularChainComplex ℤ Y ) 0 ) );
        exact this.mp ( by infer_instance ) y
      have h_eq : (aug Y).hom c = (aug Y).hom d := by
        have h_eq : (HomologicalComplex.descOpcycles (singularChainComplex ℤ Y) (aug Y) 1 prev_zero (by simp [aug_comp_boundary_eq_zero])).hom ((singularChainComplex ℤ Y).pOpcycles 0 c) = (aug Y).hom c ∧ (HomologicalComplex.descOpcycles (singularChainComplex ℤ Y) (aug Y) 1 prev_zero (by simp [aug_comp_boundary_eq_zero])).hom ((singularChainComplex ℤ Y).pOpcycles 0 d) = (aug Y).hom d := by
          exact ⟨ by exact congr_arg ( fun f => f c ) ( HomologicalComplex.p_descOpcycles ( singularChainComplex ℤ Y ) ( aug Y ) 1 prev_zero ( by simp [ aug_comp_boundary_eq_zero ] ) ), by exact congr_arg ( fun f => f d ) ( HomologicalComplex.p_descOpcycles ( singularChainComplex ℤ Y ) ( aug Y ) 1 prev_zero ( by simp [ aug_comp_boundary_eq_zero ] ) ) ⟩;
        grind +splitIndPred
      have h_diff : c - d ∈ LinearMap.range (singularBoundary ℤ Y 0).hom := by
        convert sub_aug_smul_basept_mem_range ( Classical.arbitrary Y ) ( c - d ) using 1 ; simp +decide [ h_eq ]
      have h_zero : (singularChainComplex ℤ Y).pOpcycles 0 c = (singularChainComplex ℤ Y).pOpcycles 0 d := by
        obtain ⟨ e, he ⟩ := h_diff;
        have h_zero : (singularChainComplex ℤ Y).pOpcycles 0 c - (singularChainComplex ℤ Y).pOpcycles 0 d = 0 := by
          convert congr_arg ( fun x => ( singularChainComplex ℤ Y ).pOpcycles 0 x ) he.symm using 1;
          · grind;
          · simp +decide [ ← CategoryTheory.comp_apply, singularBoundary ];
        exact eq_of_sub_eq_zero h_zero
      simp_all +decide [ Function.Injective ];
    · intro n
      obtain ⟨b⟩ : ∃ b : Y, True := by
        exact ⟨ Classical.arbitrary _, trivial ⟩
      -- STRIKE 99 (run 46523300675 receipt): the smul-instance disease (aug's
      -- functor-frozen Module vs every witness spelling) bypassed entirely —
      -- the witness is the coproduct ι-component itself (the aug_generator
      -- pattern, SingularH0:153-159), and aug on ι-components is ι_desc.
      have hcoe : ∀ (m : ℤ), (aug Y).hom ((Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom m)
          = m := by
        intro m
        have key : (Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)
            ≫ Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ))) = 𝟙 (ModuleCat.of ℤ ℤ) :=
          Sigma.ι_desc _ _
        have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) m
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
        exact h2
      refine ⟨(singularChainComplex ℤ Y).pOpcycles 0
        ((Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom (n : ℤ)), ?_⟩
      have hp := HomologicalComplex.p_descOpcycles (singularChainComplex ℤ Y)
        (aug Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)
      have hp' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hp)
        ((Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom (n : ℤ))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp'
      rw [hp', hcoe]
  convert ( ConcreteCategory.isIso_iff_bijective _ ).mpr h_bijective

/-- **The augmentation is an isomorphism on `H₀` of a nonempty path-connected
space.** -/
instance isIso_H0aug (Y : TopCat.{0}) [Nonempty Y] [PathConnectedSpace Y] :
    IsIso (H0aug Y) := by
  have := isIso_descOpcycles_aug Y
  unfold H0aug
  infer_instance

/-
The augmentation on `H₀` is surjective for any nonempty space.
-/
theorem surjective_H0aug (Y : TopCat.{0}) [Nonempty Y] :
    Function.Surjective (H0aug Y).hom := by
  have h_surjective : Function.Surjective (⇑(ModuleCat.Hom.hom ((singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)))) := by
    intro n
    obtain ⟨b⟩ := ‹Nonempty Y›
    -- STRIKE 99: ℤ-twin of the ι-component witness (see isIso_descOpcycles_aug).
    have hcoe : ∀ (m : ℤ), (aug Y).hom ((Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom m)
        = m := by
      intro m
      have key : (Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)
          ≫ Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ))) = 𝟙 (ModuleCat.of ℤ ℤ) :=
        Sigma.ι_desc _ _
      have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) m
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      exact h2
    refine ⟨(singularChainComplex ℤ Y).pOpcycles 0
      ((Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom (n : ℤ)), ?_⟩
    have hp := HomologicalComplex.p_descOpcycles (singularChainComplex ℤ Y)
      (aug Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)
    have hp' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hp)
      ((Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom (n : ℤ))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp'
    rw [hp', hcoe]
  -- STRIKE 99 (run 46523300675 receipt): NO unfold at all — H0aug is
  -- definitionally homologyι ≫ descOpcycles, the exact rides pure defeq,
  -- and the inferInstance sees the NICE homologyι spelling.
  exact h_surjective.comp
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).2

/-! ## The subspace augmentation -/

/-- The augmentation on the degree-0 homology of the subordinate-chain complex of
a subspace `S ⊆ X`, transported via the subspace bridge. -/
def subH0aug (X : TopCat.{0}) (S : Set X) :
    (subChainComplex ℤ X S).homology 0 ⟶ ModuleCat.of ℤ ℤ :=
  (subspaceHomologyIsoℤ X S 0).hom ≫ H0aug (TopCat.of S)

/-
`subH0aug` is an isomorphism for a nonempty path-connected subspace.
-/
theorem isIso_subH0aug (X : TopCat.{0}) (S : Set X) [Nonempty ↥S] [PathConnectedSpace ↥S] :
    IsIso (subH0aug X S) := by
  -- STRIKE 97 (run 46518335023 receipt): the `Nonempty S` binder elaborated
  -- as `Nonempty (Set X)` (no coe-insertion for a bare Sort argument), so
  -- the H0aug instance synthesis failed. Binders now explicit; the TopCat.of
  -- translations ride at default transparency via letI.
  letI : Nonempty ↥(TopCat.of ↥S) := ‹Nonempty ↥S›
  letI : PathConnectedSpace ↥(TopCat.of ↥S) := ‹PathConnectedSpace ↥S›
  -- STRIKE 99 (run 46523300675 receipt): the IsIso H0aug side provided as a
  -- local instance directly (synthesis could not combine the letI
  -- translations with the apply-form instance goals).
  letI h2 : IsIso (H0aug (TopCat.of ↥S)) := isIso_H0aug (TopCat.of ↥S)
  unfold subH0aug
  apply CategoryTheory.IsIso.comp_isIso

/-- The inclusion `S ⊆ T` of subspaces as a morphism of topological spaces. -/
def setInclusionTopCat (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom ⟨Set.inclusion h, by fun_prop⟩

/-
**Chain-level naturality square for the corestriction bridge under inclusion.**
The corestriction chain map intertwines the subspace inclusion `S ⊆ T` (at the
space level) with the chain inclusion `subChainInclusion`.
-/
theorem subChainCorestrict_inclusion_square (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    subChainCorestrict ℤ X S ≫ subChainInclusion S T h
      = singularChainℤ.map (setInclusionTopCat X S T h) ≫ subChainCorestrict ℤ X T := by
  ext n;
  convert Subtype.ext ?_;
  convert congr_arg ( fun f => f ‹_› ) ( singularChainMap_comp ℤ ( setInclusionTopCat X S T h ) ( sInclusion T ) n ) using 1

/-
**Naturality of the subspace augmentation under inclusion `S ⊆ T`.**
-/
theorem subH0aug_natural_inclusion (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    HomologicalComplex.homologyMap (subChainInclusion S T h) 0 ≫ subH0aug X T
      = subH0aug X S := by
  convert congr_arg _ ( H0aug_natural ( setInclusionTopCat X S T h ) ) using 1;
  unfold subH0aug;
  simp +decide [ subspaceHomologyIsoℤ, singularHomologyℤ ];
  simp +decide [ subspaceHomologyIso, singularHomologyFunctor ];
  simp +decide [ ← CategoryTheory.Category.assoc, ← HomologicalComplex.homologyMap_comp, subChainCorestrict_inclusion_square ];
  rw [ show subChainInclusion S T h ≫ inv ( subChainCorestrict ℤ X T ) = inv ( subChainCorestrict ℤ X S ) ≫ ( ( singularChainComplexFunctor ( ModuleCat ℤ ) ).obj ( ModuleCat.of ℤ ℤ ) ).map ( setInclusionTopCat X S T h ) from ?_ ];
  rw [ ← CategoryTheory.cancel_epi ( subChainCorestrict ℤ X S ), ← CategoryTheory.cancel_mono ( subChainCorestrict ℤ X T ) ];
  simp +decide [ CategoryTheory.Category.assoc, subChainCorestrict_inclusion_square ]

end SphereOddDegree