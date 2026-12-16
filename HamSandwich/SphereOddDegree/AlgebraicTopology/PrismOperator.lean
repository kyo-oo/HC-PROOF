import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import HamSandwich.SphereOddDegree.AlgebraicTopology.HomotopyToChainHomotopy

/-!
# Prism operator for singular chains — simplicial-set cylinder fragment

This file builds the *largest currently build-clean fragment* of the classical
prism operator that turns a homotopy of continuous maps into a chain homotopy of
the induced singular chain maps (the keystone, still missing from Mathlib,
recorded in `docs/plans/Singular_Homology_Homotopy_Invariance.md`).

Pinned Mathlib (`v4.28.0`, commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`)
contains **no** prism operator and **no** homotopy invariance of singular
homology (verified by `grep` over `Mathlib/AlgebraicTopology/`), but it does
contain all of the categorical infrastructure used here:

* the singular simplicial set functor `TopCat.toSSet` and its left adjoint
  `SSet.toTop` (`sSetTopAdj`), hence `toSSet` **preserves limits**;
* the standard simplices `Δ[n]` with the vertex simplices `SSet.stdSimplex.const`;
* the homeomorphism `stdSimplexHomeomorphUnitInterval : Δ¹_top ≃ₜ I`.

## What is built here (all build-clean, no placeholders)

* `singularPreservesLimits` : `TopCat.toSSet` preserves limits (right adjoint).
* `edge : Δ[1] ⟶ TopCat.toSSet.obj unitI` : the singular edge of the interval,
  i.e. the simplicial `1`-simplex of `Sing I` given by
  `stdSimplexHomeomorphUnitInterval`.
* `vtx Z j : Z ⟶ Δ[1]` : the const-valued map to the `j`-th vertex of `Δ[1]`.
* `homotopyMap H : X ⨯ unitI ⟶ Y` : a `ContinuousMap.Homotopy` repackaged as a
  single map out of the categorical product `X ⨯ I`.
* `cylinder H : TopCat.toSSet.obj X ⨯ Δ[1] ⟶ TopCat.toSSet.obj Y` : the
  **singular cylinder map** of the homotopy `H`, obtained by
  `Δ[1] →[edge] Sing I`, product preservation `Sing X × Sing I ≅ Sing (X × I)`,
  and `Sing(X × I) →[Sing H] Sing Y`.
* `cylinder_sect_zero` / `cylinder_sect_one` : the **endpoint identities**
  showing the cylinder restricts to `Sing f` and `Sing g` along the two end
  inclusions `sect X 0`, `sect X 1`. Together these say that `cylinder H` is a
  genuine simplicial-set homotopy from `Sing f` to `Sing g`.

This is the topological / simplicial-set half (link `8a` in the plan). The
remaining blocker is the purely algebraic "simplicial homotopy ⇒ chain homotopy"
prism on alternating-face-map complexes (link `8b`), which would feed the output
of `cylinder` into `singularHomologyMap_eq_of_singularChainHomotopy`
(`HomotopyToChainHomotopy.lean`).
-/

open CategoryTheory Limits AlgebraicTopology Simplicial

namespace SphereOddDegree

/-- The unit interval as an object of `TopCat`. -/
noncomputable def unitI : TopCat.{0} := TopCat.of unitInterval

/-- The singular simplicial set functor preserves limits, being a right adjoint
(`sSetTopAdj : SSet.toTop ⊣ TopCat.toSSet`). -/
noncomputable instance singularPreservesLimits : Limits.PreservesLimits TopCat.toSSet.{0} :=
  sSetTopAdj.rightAdjoint_preservesLimits

/-- The const-valued continuous map `X → I` at a point `t` of the interval. -/
noncomputable def constI (X : TopCat.{0}) (t : unitInterval) : X ⟶ unitI :=
  TopCat.ofHom (ContinuousMap.const _ t)

/-- The standard topological `1`-simplex, viewed (via
`stdSimplexHomeomorphUnitInterval`) as a continuous map into the interval. -/
noncomputable def edgeCM : C(stdSimplex ℝ (Fin (1 + 1)), unitI) :=
  ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The singular edge of the interval: the simplicial `1`-simplex of `Sing I`
classified by the homeomorphism `Δ¹_top ≃ₜ I`. -/
noncomputable def edge : Δ[1] ⟶ TopCat.toSSet.obj unitI :=
  SSet.yonedaEquiv.symm
    ((unitI.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm edgeCM)

/-- The const-valued simplicial map onto the `j`-th vertex of `Δ[1]`. -/
noncomputable def vtx (Z : SSet.{0}) (j : Fin 2) : Z ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)

/-- A `ContinuousMap.Homotopy` between `f.hom` and `g.hom`, repackaged as a
single morphism out of the categorical product `X ⨯ I`. On a point `p` it is
`H (snd p, fst p)`, i.e. `H` with its interval coordinate first. -/
noncomputable def homotopyMap {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) : X ⨯ unitI ⟶ Y :=
  TopCat.ofHom
    { toFun := fun p => H.toContinuousMap
        ((Limits.prod.snd (X := X) (Y := unitI)) p, (Limits.prod.fst (X := X) (Y := unitI)) p)
      continuous_toFun := by
        apply H.toContinuousMap.continuous.comp
        exact ((Limits.prod.snd (X := X) (Y := unitI)).hom.continuous).prodMk
          ((Limits.prod.fst (X := X) (Y := unitI)).hom.continuous) }

/-- The **singular cylinder map** of a homotopy `H`:
`Sing X × Δ[1] ⟶ Sing Y`, built from the singular edge of the interval, the
product-preservation isomorphism `Sing X × Sing I ≅ Sing (X × I)`, and `Sing H`. -/
noncomputable def cylinder {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    TopCat.toSSet.obj X ⨯ Δ[1] ⟶ TopCat.toSSet.obj Y :=
  Limits.prod.map (𝟙 (TopCat.toSSet.obj X)) edge ≫
    (PreservesLimitPair.iso TopCat.toSSet X unitI).inv ≫
    TopCat.toSSet.map (homotopyMap H)

/-- The `j`-th endpoint section `Sing X ⟶ Sing X × Δ[1]`. -/
noncomputable def sect (X : TopCat.{0}) (j : Fin 2) :
    TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj X ⨯ Δ[1] :=
  Limits.prod.lift (𝟙 (TopCat.toSSet.obj X)) (vtx (TopCat.toSSet.obj X) j)

/-- At interval coordinate `0`, the repackaged homotopy recovers `f`. -/
theorem homotopyMap_zero {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    Limits.prod.lift (𝟙 X) (constI X 0) ≫ homotopyMap H = f := by
  -- strike 49: the rfl-bridge over the ofHom struct-application (the strike-48
  -- simp-unfold left the target ill-typed at implicit transparency — the unitI/
  -- unitInterval defeq hiccup — so the unpack rides a defeq-checked have instead).
  -- strike 50: the binder must be the product CARRIER — the raw `X × unitInterval`
  -- spelling put `p` at the elaborator-incompatible sort-product, killing all six
  -- applications (run 46215161477's receipt: ↑X × ↑unitInterval vs ↑(X ⨯ unitI)).
  have hmap : ∀ p : ↥( X ⨯ unitI ), ConcreteCategory.hom ( homotopyMap H ) p
      = H.toContinuousMap ( ( Limits.prod.snd ( X := X ) ( Y := unitI ) ) p,
        ( Limits.prod.fst ( X := X ) ( Y := unitI ) ) p ) := fun p => rfl
  refine TopCat.ext fun x => ?_
  rw [ TopCat.comp_app, hmap ]
  have hfst : ( Limits.prod.fst ( X := X ) ( Y := unitI ) )
      ( ( Limits.prod.lift ( 𝟙 X ) ( constI X 0 ) ) x ) = x := by
    -- strike 51: the binder ascription — run 46234535864's receipt left m at a
    -- metavariable type (ConcreteCategory.hom m : ?m ?m ?m), killing the app;
    -- prod.lift_fst's equation lives at X ⟶ X.
    have h0 := congrArg ( fun ( m : X ⟶ X ) => ConcreteCategory.hom m x )
      ( Limits.prod.lift_fst ( 𝟙 X ) ( constI X 0 ) )
    simp only [ TopCat.comp_app, CategoryTheory.id_apply ] at h0
    exact h0
  have hsnd : ( Limits.prod.snd ( X := X ) ( Y := unitI ) )
      ( ( Limits.prod.lift ( 𝟙 X ) ( constI X 0 ) ) x ) = ( 0 : unitInterval ) := by
    have h0 := congrArg ( fun ( m : X ⟶ unitI ) => ConcreteCategory.hom m x )
      ( Limits.prod.lift_snd ( 𝟙 X ) ( constI X 0 ) )
    simp only [ TopCat.comp_app, constI, TopCat.ofHom_apply, ContinuousMap.const_apply ] at h0
    exact h0
  rw [ hsnd, hfst ]
  exact H.map_zero_left x

/-- At interval coordinate `1`, the repackaged homotopy recovers `g`. -/
theorem homotopyMap_one {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    Limits.prod.lift (𝟙 X) (constI X 1) ≫ homotopyMap H = g := by
  -- strike 50: the same carrier-binder fix as homotopyMap_zero (run 46215161477's
  -- :141-143 receipt — the six application mismatches all die with the binder).
  have hmap : ∀ p : ↥( X ⨯ unitI ), ConcreteCategory.hom ( homotopyMap H ) p
      = H.toContinuousMap ( ( Limits.prod.snd ( X := X ) ( Y := unitI ) ) p,
        ( Limits.prod.fst ( X := X ) ( Y := unitI ) ) p ) := fun p => rfl
  refine TopCat.ext fun x => ?_
  rw [ TopCat.comp_app, hmap ]
  have hfst : ( Limits.prod.fst ( X := X ) ( Y := unitI ) )
      ( ( Limits.prod.lift ( 𝟙 X ) ( constI X 1 ) ) x ) = x := by
    -- strike 51: the same ascription fix (run 46234535864's :153 receipt).
    have h0 := congrArg ( fun ( m : X ⟶ X ) => ConcreteCategory.hom m x )
      ( Limits.prod.lift_fst ( 𝟙 X ) ( constI X 1 ) )
    simp only [ TopCat.comp_app, CategoryTheory.id_apply ] at h0
    exact h0
  have hsnd : ( Limits.prod.snd ( X := X ) ( Y := unitI ) )
      ( ( Limits.prod.lift ( 𝟙 X ) ( constI X 1 ) ) x ) = ( 1 : unitInterval ) := by
    have h0 := congrArg ( fun ( m : X ⟶ unitI ) => ConcreteCategory.hom m x )
      ( Limits.prod.lift_snd ( 𝟙 X ) ( constI X 1 ) )
    simp only [ TopCat.comp_app, constI, TopCat.ofHom_apply, ContinuousMap.const_apply ] at h0
    exact h0
  rw [ hsnd, hfst ]
  exact H.map_one_left x

/-- The standard `0`-simplex is a subsingleton.  Inlined twin of the Barycentric
file's `delta0_subsingleton` — that import is unavailable here: it drags the full
`Mathlib` umbrella into this module's import closure, which collides with the
campaign's SimplexCategoryToMkOne backport in the downstream files. -/
private theorem delta0_subsingleton₁ (a b : stdSimplex ℝ (Fin 1)) : a = b := by
  apply Subtype.ext; funext i
  have ha := a.2.2; have hb := b.2.2
  have hi : i = 0 := by omega
  subst hi; rw [Fin.sum_univ_one] at ha hb; rw [ha, hb]

/-- The `0`-vertex of `Δ[1]`, pushed along the singular edge, is the const-valued
singular map at `0 ∈ I`. -/
theorem edge_vtx_zero (X : TopCat.{0}) :
    vtx (TopCat.toSSet.obj X) 0 ≫ edge = TopCat.toSSet.map (constI X 0) := by
  -- STRIKE 63 (runs 46350381066/46350383104 receipts): full SSet-level redesign of the
  -- last two wave-13 sites.  The peel-simp family of strikes 49-62 starved on a
  -- residual goal ill-typed at the implicit transparency level; this proof never
  -- enters that layer.  Verified-green pieces: the general-level naturality
  -- bridges hA/hB (campaign Barycentric patterns), the SSet.const_comp reduction,
  -- the yoneda evaluation map_objEquiv_op_apply, and the show-retype hedge for the
  -- Type-Hom .toFun/DFunLike.coe spelling split.
  have hA : ∀ (ma : SimplexCategoryᵒᵖ) {b : SimplexCategory} (g : ma.unop ⟶ b)
      (τ : (TopCat.toSSet.obj unitI).obj (Opposite.op b)),
      (unitI.toSSetObjEquiv ma) ((TopCat.toSSet.obj unitI).map g.op τ)
        = ((unitI.toSSetObjEquiv (Opposite.op b)) τ).comp
          (SimplexCategory.toTop₀.map g).hom := by
    intro ma b g τ
    apply ContinuousMap.ext
    intro x
    simp only [TopCat.toSSetObjEquiv, TopCat.toSSet, Equiv.trans_apply,
      ContinuousMap.comp_apply]
    rfl
  have hB : ∀ {Y Z : TopCat.{0}} (f : Y ⟶ Z) (m : SimplexCategoryᵒᵖ)
      (τ : (TopCat.toSSet.obj Y).obj m),
      (Z.toSSetObjEquiv m) ((TopCat.toSSet.map f).app m τ)
        = (ConcreteCategory.hom f).comp ((Y.toSSetObjEquiv m) τ) := by
    intro Y Z f m τ
    apply ContinuousMap.ext
    intro x
    simp only [TopCat.toSSetObjEquiv, TopCat.toSSet, Equiv.trans_apply,
      ContinuousMap.comp_apply]
    rfl
  -- Phase 1 (SSet.const_comp): the composite is the const map at the vertex simplex.
  have hL : vtx (TopCat.toSSet.obj X) 0 ≫ edge
      = SSet.const (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
          (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))) := by
    show SSet.const (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)) ≫ edge = _
    rw [SSet.const_comp]
  rw [hL]
  ext m σ
  -- strike 64: the funext-elaborated goal carries the Type-Hom application in
  -- the raw `.toFun`-projection spelling while the bridges below elaborate to
  -- the `DFunLike.coe` spelling (defeq at default, invisible to kabstract);
  -- retype once, so every later rewrite matches syntactically.
  first
  | show (SSet.const (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
        (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)))).app m σ
      = (TopCat.toSSet.map (constI X 0)).app m σ
  | skip
  refine (unitI.toSSetObjEquiv m).injective ?_
  rw [hB]
  -- Phase 2 (LHS under the equiv): degeneration, then the yoneda edge evaluation.
  have h1 : (SSet.const (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
      (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)))).app m σ
      = (TopCat.toSSet.obj unitI).map
          (((SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1)))).op)
          (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
            (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))) := rfl
  have hW : edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
      (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))
      = (TopCat.toSSet.obj unitI).map
          (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))).op
          ((unitI.toSSetObjEquiv (Opposite.op (⦋1⦌ : SimplexCategory))).symm edgeCM) :=
    (SSet.stdSimplex.map_objEquiv_op_apply _ _).symm
  rw [h1, hA, hW, hA, Equiv.apply_symm_apply]
  -- Phase 3 (pointwise): every step runs at default transparency
  -- (have/exact/congrArg/Eq.trans) — the goal carries the toTop₀
  -- CosimplicialObject-abbrev, not type-correct under the implicit transparency
  -- that simp/rewrite traversal uses (the strike-49-62 poison), so no simp/rw
  -- family can touch it as displayed; calc is avoided too (its whitespace/
  -- omitted-antecedent inference is brittle here, strike-71 receipts).
  apply ContinuousMap.ext
  intro x
  have hV : (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) = stdSimplex.vertex (S := ℝ) (0 : Fin 2) := by
    have t1 : (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
        = stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) := rfl
    have t2 : stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
        = stdSimplex.vertex (S := ℝ) ((⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (0 : Fin 1)) :=
      stdSimplex.map_vertex _ _
    have t3 : stdSimplex.vertex (S := ℝ) ((⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (0 : Fin 1)) = stdSimplex.vertex (S := ℝ) (0 : Fin 2) := rfl
    exact t1.trans (t2.trans t3)
  have hE : edgeCM (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = (0 : unitInterval) := by
    first
    | exact stdSimplexHomeomorphUnitInterval_zero
    | ( show (⇑(stdSimplexHomeomorphUnitInterval)) ((⟨_, single_mem_stdSimplex ℝ 0⟩ :
          stdSimplex ℝ (Fin 2))) = _;
        rw [stdSimplexHomeomorphUnitInterval_zero] )
  have s1 : ((edgeCM.comp (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)))))).comp (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1)))))) x
      = edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1))))) x)) := rfl
  have s2 : edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1))))) x)) = edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))) :=
    congrArg (fun p => edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) p))
      (delta0_subsingleton₁ _ _)
  have s3 : edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))) = edgeCM (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) := congrArg edgeCM hV
  have s4 : edgeCM (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = (0 : unitInterval) := hE
  have s5 : (0 : unitInterval)
      = ((ConcreteCategory.hom (constI X 0)).comp ((X.toSSetObjEquiv m) σ)) x := by
    first
    | rfl
    | simp only [constI, TopCat.hom_ofHom, ContinuousMap.comp_apply,
        ContinuousMap.const_apply]
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- The `1`-vertex of `Δ[1]`, pushed along the singular edge, is the const-valued
singular map at `1 ∈ I`. -/
theorem edge_vtx_one (X : TopCat.{0}) :
    vtx (TopCat.toSSet.obj X) 1 ≫ edge = TopCat.toSSet.map (constI X 1) := by
  -- STRIKE 63: the twin of edge_vtx_zero — same SSet-level machinery, vertex 1.
  have hA : ∀ (ma : SimplexCategoryᵒᵖ) {b : SimplexCategory} (g : ma.unop ⟶ b)
      (τ : (TopCat.toSSet.obj unitI).obj (Opposite.op b)),
      (unitI.toSSetObjEquiv ma) ((TopCat.toSSet.obj unitI).map g.op τ)
        = ((unitI.toSSetObjEquiv (Opposite.op b)) τ).comp
          (SimplexCategory.toTop₀.map g).hom := by
    intro ma b g τ
    apply ContinuousMap.ext
    intro x
    simp only [TopCat.toSSetObjEquiv, TopCat.toSSet, Equiv.trans_apply,
      ContinuousMap.comp_apply]
    rfl
  have hB : ∀ {Y Z : TopCat.{0}} (f : Y ⟶ Z) (m : SimplexCategoryᵒᵖ)
      (τ : (TopCat.toSSet.obj Y).obj m),
      (Z.toSSetObjEquiv m) ((TopCat.toSSet.map f).app m τ)
        = (ConcreteCategory.hom f).comp ((Y.toSSetObjEquiv m) τ) := by
    intro Y Z f m τ
    apply ContinuousMap.ext
    intro x
    simp only [TopCat.toSSetObjEquiv, TopCat.toSSet, Equiv.trans_apply,
      ContinuousMap.comp_apply]
    rfl
  -- Phase 1 (SSet.const_comp): the composite is the const map at the vertex simplex.
  have hL : vtx (TopCat.toSSet.obj X) 1 ≫ edge
      = SSet.const (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
          (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))) := by
    show SSet.const (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2)) ≫ edge = _
    rw [SSet.const_comp]
  rw [hL]
  ext m σ
  -- strike 64: the funext-elaborated goal carries the Type-Hom application in
  -- the raw `.toFun`-projection spelling while the bridges below elaborate to
  -- the `DFunLike.coe` spelling (defeq at default, invisible to kabstract);
  -- retype once, so every later rewrite matches syntactically.
  first
  | show (SSet.const (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
        (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2)))).app m σ
      = (TopCat.toSSet.map (constI X 1)).app m σ
  | skip
  refine (unitI.toSSetObjEquiv m).injective ?_
  rw [hB]
  -- Phase 2 (LHS under the equiv): degeneration, then the yoneda edge evaluation.
  have h1 : (SSet.const (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
      (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2)))).app m σ
      = (TopCat.toSSet.obj unitI).map
          (((SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1)))).op)
          (edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
            (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))) := rfl
  have hW : edge.app (Opposite.op (⦋0⦌ : SimplexCategory))
      (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))
      = (TopCat.toSSet.obj unitI).map
          (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))).op
          ((unitI.toSSetObjEquiv (Opposite.op (⦋1⦌ : SimplexCategory))).symm edgeCM) :=
    (SSet.stdSimplex.map_objEquiv_op_apply _ _).symm
  rw [h1, hA, hW, hA, Equiv.apply_symm_apply]
  -- Phase 3 (pointwise): every step runs at default transparency
  -- (have/exact/congrArg/Eq.trans) — the goal carries the toTop₀
  -- CosimplicialObject-abbrev, not type-correct under the implicit transparency
  -- that simp/rewrite traversal uses (the strike-49-62 poison), so no simp/rw
  -- family can touch it as displayed; calc is avoided too (its whitespace/
  -- omitted-antecedent inference is brittle here, strike-71 receipts).
  apply ContinuousMap.ext
  intro x
  have hV : (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) = stdSimplex.vertex (S := ℝ) (1 : Fin 2) := by
    have t1 : (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
        = stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) := rfl
    have t2 : stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
        = stdSimplex.vertex (S := ℝ) ((⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (0 : Fin 1)) :=
      stdSimplex.map_vertex _ _
    have t3 : stdSimplex.vertex (S := ℝ) ((⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (0 : Fin 1)) = stdSimplex.vertex (S := ℝ) (1 : Fin 2) := rfl
    exact t1.trans (t2.trans t3)
  have hE : edgeCM (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = (1 : unitInterval) := by
    first
    | exact stdSimplexHomeomorphUnitInterval_one
    | ( show (⇑(stdSimplexHomeomorphUnitInterval)) ((⟨_, single_mem_stdSimplex ℝ 1⟩ :
          stdSimplex ℝ (Fin 2))) = _;
        rw [stdSimplexHomeomorphUnitInterval_one] )
  have s1 : ((edgeCM.comp (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2)))))).comp (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1)))))) x
      = edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1))))) x)) := rfl
  have s2 : edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SimplexCategory.const m.unop (⦋0⦌ : SimplexCategory) (0 : Fin ((⦋0⦌ : SimplexCategory).len + 1))))) x)) = edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))) :=
    congrArg (fun p => edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) p))
      (delta0_subsingleton₁ _ _)
  have s3 : edgeCM ((TopCat.Hom.hom (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))))) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))) = edgeCM (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) := congrArg edgeCM hV
  have s4 : edgeCM (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = (1 : unitInterval) := hE
  have s5 : (1 : unitInterval)
      = ((ConcreteCategory.hom (constI X 1)).comp ((X.toSSetObjEquiv m) σ)) x := by
    first
    | rfl
    | simp only [constI, TopCat.hom_ofHom, ContinuousMap.comp_apply,
        ContinuousMap.const_apply]
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- Key reduction: the product-comparison inverse turns the lifted const-valued
section into `Sing` of the lifted topological section. -/
theorem lift_const_comp_iso_inv (X : TopCat.{0}) (j : unitInterval) :
    Limits.prod.lift (𝟙 (TopCat.toSSet.obj X)) (TopCat.toSSet.map (constI X j)) ≫
        (PreservesLimitPair.iso TopCat.toSSet X unitI).inv
      = TopCat.toSSet.map (Limits.prod.lift (𝟙 X) (constI X j)) := by
  rw [Iso.comp_inv_eq, PreservesLimitPair.iso_hom]
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, prodComparison_fst, ← Functor.map_comp,
      Limits.prod.lift_fst, CategoryTheory.Functor.map_id]
  · simp only [Category.assoc, prodComparison_snd, ← Functor.map_comp,
      Limits.prod.lift_snd]

/-- **Endpoint identity (start).** The singular cylinder restricts to `Sing f`
along the start inclusion. -/
theorem cylinder_sect_zero {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    sect X 0 ≫ cylinder H = TopCat.toSSet.map f := by
  unfold cylinder sect;
  convert congr_arg ( fun x => x ≫ TopCat.toSSet.map ( homotopyMap H ) ) ( lift_const_comp_iso_inv X 0 ) using 1;
  · simp +decide [ ← Category.assoc, ← edge_vtx_zero ];
  · rw [ ← Functor.map_comp, homotopyMap_zero ]

/-- **Endpoint identity (end).** The singular cylinder restricts to `Sing g`
along the end inclusion. -/
theorem cylinder_sect_one {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    sect X 1 ≫ cylinder H = TopCat.toSSet.map g := by
  unfold sect cylinder; simp +decide [ ← Category.assoc ] ;
  convert congr_arg ( fun x => x ≫ TopCat.toSSet.map ( homotopyMap H ) ) ( lift_const_comp_iso_inv X 1 ) using 1;
  · rw [ edge_vtx_one ];
  · rw [ ← Functor.map_comp, homotopyMap_one ]

end SphereOddDegree