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
        -- STRIKE 100 (run 46525213617 receipt): the smul case rides the
        -- aug_boundary green template (SingularH0:177) — FULL simp in
        -- +contextual mode; the bridge re-spells the induction hypothesis
        -- first so the contextual rewrite sees the singularChainMap term
        -- (the `simp only [map_smul]` half-mode fired nothing: the
        -- instance-split goals are invisible to rw-mode smul lemmas).
        rw [show ((singularChainℤ.map f).f 0) = singularChainMap ℤ f 0 from rfl] at hx ⊢
        -- STRIKE 101 (run 46534054439 receipt): the full simp fires map_smul but
        -- degenerates the goal into the `hx-statement ∨ r = 0` disjunction
        -- (disease (iii), the recorded Int-smul split). The left disjunct IS
        -- the bridged induction hypothesis — close it directly.
        simp +contextual [map_smul]
        exact Or.inl hx
  -- STRIKE 103 (run 46538436359 receipt): the goal's Eq-type carried the
  -- functor-obj spelling ((singularHomologyℤ 0).obj Y) from the original
  -- elaboration, while the strike-102 rfl-bridge inserted homology-DEF-spelled
  -- terms — the mixed goal was type-incorrect at the implicit transparency
  -- level and the homologyι_naturality_assoc rebuild died. The ENTIRE goal
  -- is now restated first (pure-defeq show) at the uniform homology-DEF
  -- spelling: the inner ascription fixes homologyMap's implicit K/L at the
  -- singularChainComplex spelling (singularChainℤ/singularChainComplex are
  -- abbrevs — transparent at every level), so the naturality pattern's ?L
  -- unifies with the homologyι occurrence with no Functor.obj split. The
  -- descent square then closes by Mathlib's own reassoc simp lemma
  -- opcyclesMap_comp_descOpcycles (ShortComplex/HomologicalComplex.lean:448)
  -- and h_comm; the two descOpcycles proof-args ride proof irrelevance.
  show HomologicalComplex.homologyMap
      (show (singularChainComplex ℤ Y) ⟶ (singularChainComplex ℤ Z) from singularChainℤ.map f) 0
      ≫ ((singularChainComplex ℤ Z).homologyι 0
        ≫ (singularChainComplex ℤ Z).descOpcycles (aug Z) 1 prev_zero
          (aug_comp_boundary_eq_zero Z))
      = (singularChainComplex ℤ Y).homologyι 0
        ≫ (singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero
          (aug_comp_boundary_eq_zero Y)
  rw [HomologicalComplex.homologyι_naturality_assoc]
  refine congrArg (fun G =>
      (singularChainComplex ℤ Y).homologyι 0 ≫ G) ?_
  -- STRIKE 104 (run 46554744477 receipt): the direct rw of
  -- opcyclesMap_comp_descOpcycles then h_comm hit the dependent-rewrite
  -- trap — descOpcycles' hk proof-arg MENTIONS the rewritten k-term, so
  -- the motive is not type correct. The strike-100/101 tail was right:
  -- precompose with the pOpcycles-epi cancel first (Mathlib's own proof
  -- pattern for the descent square, RightHomology.lean:1367 /
  -- ShortComplex/HomologicalComplex.lean:449), which reduces the goal to
  -- h_comm's own statement — no dependency, exact rides pure defeq.
  simp only [← CategoryTheory.cancel_epi ((singularChainComplex ℤ Y).pOpcycles 0),
    HomologicalComplex.p_opcyclesMap_assoc, HomologicalComplex.p_descOpcycles]
  exact h_comm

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
      -- STRIKE 100 (run 46525213617 receipts): the ι-component witness is
      -- RETYPED at the chain-group carrier via an explicit `let` — the
      -- elaborated coproduct-ι application previously carried the
      -- `Int.instRing`-spelled coproduct Module structure, while every
      -- homology-API term (pOpcycles, descOpcycles, aug's domain) wants the
      -- functor-frozen `Int.instCommRing.toRing` spelling; the kabstract
      -- pattern match died on the split (the Application type mismatch
      -- receipts at :134/:170). One `let w : singularChainGroup ℤ Y 0`
      -- forces the whole computation into a single spelling.
      let w : singularChainGroup ℤ Y 0 :=
        (Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom (n : ℤ)
      have hcoe : (aug Y).hom w = n := by
        have key : (Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)
            ≫ Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ))) = 𝟙 (ModuleCat.of ℤ ℤ) :=
          Sigma.ι_desc _ _
        have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) (n : ℤ)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
        exact h2
      refine ⟨(singularChainComplex ℤ Y).pOpcycles 0 w, ?_⟩
      have hp := HomologicalComplex.p_descOpcycles (singularChainComplex ℤ Y)
        (aug Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)
      have hp' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hp) w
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
    -- STRIKE 100: ℤ-twin of the retyped ι-component witness (see
    -- isIso_descOpcycles_aug).
    let w : singularChainGroup ℤ Y 0 :=
      (Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)).hom (n : ℤ)
    have hcoe : (aug Y).hom w = n := by
      have key : (Sigma.ι (fun _ : singularSimplices Y 0 => ModuleCat.of ℤ ℤ) (pointSimplex Y b)
          ≫ Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ))) = 𝟙 (ModuleCat.of ℤ ℤ) :=
        Sigma.ι_desc _ _
      have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) (n : ℤ)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      exact h2
    refine ⟨(singularChainComplex ℤ Y).pOpcycles 0 w, ?_⟩
    have hp := HomologicalComplex.p_descOpcycles (singularChainComplex ℤ Y)
      (aug Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)
    have hp' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hp) w
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp'
    rw [hp', hcoe]
  -- STRIKE 100 (run 46525213617 receipt): the homologyι-juxt is stated as its
  -- own `have` at the CLEAN K spelling (the previous one-liner `exact
  -- h_surjective.comp ((...).1 inferInstance).2` forced the defeq unifier
  -- through homologyι's rightHomologyIso internals — the disease-(iv)
  -- over-unfolding — and the instance search died on the wreckage).
  have h_ι : Function.Surjective
      (⇑((singularChainComplex ℤ Y).homologyι 0).hom) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).2
  exact h_surjective.comp h_ι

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
  -- STRIKE 100 (run 46525213617 receipt): the apply-form instance goal never
  -- consulted the local instances (the :201:2 synthesis failure). The
  -- components are now assigned FIRST via named arguments, so the instance
  -- search sees fully elaborated terms; the H0aug side rides the plain
  -- unnamed haveI.
  haveI hHS : IsIso (H0aug (TopCat.of ↥S)) := isIso_H0aug (TopCat.of ↥S)
  -- STRIKE 105 (runs 46538436359/46554744477/46561169542 receipts): every
  -- instance-SEARCH route to the composite has died across strikes 97-104
  -- (bare asIso, apply-form, comp_isIso named-args, Iso.trans-built,
  -- infer_instance after unfold with both components as local haveI's —
  -- the search machinery chokes in the mixed functor-obj/homology-DEF
  -- zone). THE ESCALATION: eliminate the search entirely — both instances
  -- passed positionally to comp_isIso via @-application; the elaboration
  -- checks ride the default-transparency defeq (exact-mode), which handles
  -- the abbrev/functor unfolds that the search's restricted transparency
  -- cannot. Signature verified at the pinned rev (Iso.lean:72,306,312):
  -- {C} [Category C] {X Y Z} {f} {h} [IsIso f] [IsIso h] — 7 underscores,
  -- then the two instances explicitly.
  have hB : IsIso (subspaceHomologyIsoℤ X S 0).hom :=
    Iso.isIso_hom (subspaceHomologyIsoℤ X S 0)
  unfold subH0aug
  exact @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _ hB hHS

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
  -- STRIKE 100 (run 46525213617 receipt): the convert-chain (Subtype.ext +
  -- congr_arg with a `‹_›` hole) left the goal as an iff polluted with
  -- ?convert metavariables. Direct route: the space-level inclusion factors
  -- `sInclusion S = setInclusionTopCat ≫ sInclusion T` (rfl: both sides are
  -- the subtype-inclusion ContinuousMap), the components are split by
  -- `ext n x`, the subtype values by `Subtype.ext`, and the residual map
  -- equation is `singularChainMap_comp` verbatim.
  have h_incl : sInclusion S = setInclusionTopCat X S T h ≫ sInclusion T := by
    first
    | rfl
    | (ext x; rfl)
    | (refine ContinuousMap.ext fun x => ?_; rfl)
  ext n
  -- STRIKE 103 (run 46538436359 receipt): `ext n` descends TWO levels (the
  -- degree n AND the element — the receipt's context lists both n and the
  -- inaccessible element variable), so strike 102's
  -- ModuleCat.hom_ext/LinearMap.ext/intro chain over-applied past the
  -- element level and died on an element-level goal. Rename the element,
  -- land at the raw-chain boundary via Subtype.ext: both sides' `.val`s are
  -- rfl the pushed-forward chains (codRestrict and Submodule.inclusion are
  -- identity-on-values; the functor-map `.f` is rfl `singularChainMap` — the
  -- :61 bridge), so the residual is pushforward functoriality along the
  -- SAME inclusion.
  rename_i x
  apply Subtype.ext
  have h_eq : (singularChainMap ℤ (sInclusion S) n).hom x
      = (singularChainMap ℤ (setInclusionTopCat X S T h) n
        ≫ singularChainMap ℤ (sInclusion T) n).hom x := by
    rw [h_incl, singularChainMap_comp ℤ (setInclusionTopCat X S T h) (sInclusion T) n]
  exact h_eq

/-
**Naturality of the subspace augmentation under inclusion `S ⊆ T`.**
-/
theorem subH0aug_natural_inclusion (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    HomologicalComplex.homologyMap (subChainInclusion S T h) 0 ≫ subH0aug X T
      = subH0aug X S := by
  -- STRIKE 100: fully explicit K-level route. `subH0aug` is rfl-equal to
  -- `homologyMap (inv (subChainCorestrict …)) ≫ H0aug` (the bridge iso is
  -- `mapIso (asIso …) |>.symm`, whose hom is the functor image of the
  -- inverse — every step is a definitional projection). The inclusion is
  -- rewritten through the corestriction square, the middle
  -- `homologyMap cT ≫ homologyMap (inv cT)` collapses via
  -- `homologyMap_comp + hom_inv_id + homologyMap_id`, and the residual is
  -- `H0aug_natural` reached by the rfl functor-map bridge.
  have h_sub : ∀ (U : Set X), subH0aug X U
      = HomologicalComplex.homologyMap (inv (subChainCorestrict ℤ X U)) 0
        ≫ H0aug (TopCat.of U) := fun U => rfl
  have h_incl' : subChainInclusion S T h
      = inv (subChainCorestrict ℤ X S) ≫ singularChainℤ.map (setInclusionTopCat X S T h)
        ≫ subChainCorestrict ℤ X T := by
    rw [show subChainInclusion S T h
          = inv (subChainCorestrict ℤ X S)
            ≫ (subChainCorestrict ℤ X S ≫ subChainInclusion S T h) from by
          simp [← CategoryTheory.Category.assoc],
      subChainCorestrict_inclusion_square]
  rw [h_sub T, h_sub S, h_incl', HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp]
  simp only [CategoryTheory.Category.assoc]
  have h_mid : HomologicalComplex.homologyMap (subChainCorestrict ℤ X T) 0
      ≫ (HomologicalComplex.homologyMap (inv (subChainCorestrict ℤ X T)) 0
        ≫ H0aug (TopCat.of T)) = H0aug (TopCat.of T) := by
    rw [← CategoryTheory.Category.assoc, ← HomologicalComplex.homologyMap_comp,
      CategoryTheory.IsIso.hom_inv_id, HomologicalComplex.homologyMap_id,
      CategoryTheory.Category.id_comp]
  rw [h_mid]
  -- STRIKE 101 (run 46534054439 receipt): the direct rw of H0aug_natural failed
  -- on the comp's hidden object argument (the goal's is the homology-DEF
  -- spelling, the lemma pattern's the functor-obj spelling). Restating the
  -- equation at the homology-DEF spelling first (the have typechecks against
  -- the lemma by defeq) makes the rewrite pattern match exactly.
  have h_natural : HomologicalComplex.homologyMap
        (singularChainℤ.map (setInclusionTopCat X S T h)) 0
        ≫ H0aug (TopCat.of T) = H0aug (TopCat.of S) :=
    H0aug_natural (setInclusionTopCat X S T h)
  rw [h_natural]

end SphereOddDegree
