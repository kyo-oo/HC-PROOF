import HamSandwich.SphereOddDegree.AlgebraicTopology.SubChainSubspaceBridge
import HamSandwich.SphereOddDegree.AlgebraicTopology.BarycentricSubdivisionCone

/-!
# Zeroth singular homology of path-connected spaces

We build the classical computation `H₀(X; ℤ) ≅ ℤ` for a nonempty path-connected
space `X`, via the augmentation `ε : C₀(X) → ℤ` (sum of coefficients).  The key
geometric input is that for points joined by a path, the difference of the two
`0`-simplices is a boundary (`chainGenerator_sub_mem_range_of_path`).
-/

open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision

noncomputable section
namespace SphereOddDegree

variable {X : TopCat.{0}}

/-- The `0`-simplex of `X` sitting at the point `x`. -/
noncomputable def pointSimplex (X : TopCat.{0}) (x : X) : singularSimplices X 0 :=
  continuousMapAsSingularSimplex X 0 (ContinuousMap.const (Delta 0) x)

/-- The singular `1`-simplex of `X` obtained from a path, by reparametrising the
standard `1`-simplex `Δ¹` as the unit interval. -/
noncomputable def pathSimplex {a b : X} (p : Path a b) : singularSimplices X 1 :=
  continuousMapAsSingularSimplex X 1
    (p.toContinuousMap.comp
      (⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ :
        C(Delta 1, unitInterval)))

/-- The `0`-indexed topological coface of `Δ⁰` lands on the vertex `1` of `Δ¹`
(the `b`-end of a path reparametrised through the homeomorphism). -/
theorem cofaceTop_zero_apply {y : Delta 0} :
    (cofaceTop 0 0) y = (⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩ : Delta 1) := by
  have hy : y = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := delta0_subsingleton y _
  rw [hy]
  have t1 : (cofaceTop 0 0) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
      = stdSimplex.map (S := ℝ) (Fin.succAbove 0) (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) := rfl
  have t2 : stdSimplex.map (S := ℝ) (Fin.succAbove 0) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
      = stdSimplex.vertex (S := ℝ) ((Fin.succAbove 0) (0 : Fin 1)) := stdSimplex.map_vertex _ _
  have t3 : stdSimplex.vertex (S := ℝ) ((Fin.succAbove 0) (0 : Fin 1))
      = (⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩ : Delta 1) := rfl
  rw [t1, t2, t3]

/-- The `1`-indexed topological coface of `Δ⁰` lands on the vertex `0` of `Δ¹`
(the `a`-end of a path reparametrised through the homeomorphism). -/
theorem cofaceTop_one_apply {y : Delta 0} :
    (cofaceTop 0 1) y = (⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ : Delta 1) := by
  have hy : y = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := delta0_subsingleton y _
  rw [hy]
  have t1 : (cofaceTop 0 1) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
      = stdSimplex.map (S := ℝ) (Fin.succAbove 1) (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) := rfl
  have t2 : stdSimplex.map (S := ℝ) (Fin.succAbove 1) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
      = stdSimplex.vertex (S := ℝ) ((Fin.succAbove 1) (0 : Fin 1)) := stdSimplex.map_vertex _ _
  have t3 : stdSimplex.vertex (S := ℝ) ((Fin.succAbove 1) (0 : Fin 1))
      = (⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ : Delta 1) := rfl
  rw [t1, t2, t3]

/-- Face `0` of the path simplex is the `b`-endpoint simplex. -/
theorem faceSimplex_zero_pathSimplex {a b : X} (p : Path a b) :
    AlexanderWhitney.faceSimplex X 0 0 (pathSimplex p) = pointSimplex X b := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, pathSimplex, pointSimplex,
    singularSimplexAsContinuousMap, continuousMapAsSingularSimplex,
    Equiv.apply_symm_apply]
  ext y
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply]
  have h1 : (stdSimplexHomeomorphUnitInterval) ((cofaceTop 0 0) y) = 1 := by
    rw [cofaceTop_zero_apply]
    exact stdSimplexHomeomorphUnitInterval_one
  rw [h1]
  exact p.target

/-- Face `1` of the path simplex is the `a`-endpoint simplex. -/
theorem faceSimplex_one_pathSimplex {a b : X} (p : Path a b) :
    AlexanderWhitney.faceSimplex X 0 1 (pathSimplex p) = pointSimplex X a := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, pathSimplex, pointSimplex,
    singularSimplexAsContinuousMap, continuousMapAsSingularSimplex,
    Equiv.apply_symm_apply]
  ext y
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply]
  have h0 : (stdSimplexHomeomorphUnitInterval) ((cofaceTop 0 1) y) = 0 := by
    rw [cofaceTop_one_apply]
    exact stdSimplexHomeomorphUnitInterval_zero
  rw [h0]
  exact p.source

/-
The boundary of the path `1`-simplex is the difference of its endpoint
`0`-simplices.
-/
theorem boundary_pathSimplex {a b : X} (p : Path a b) :
    (singularBoundary ℤ X 0).hom (chainGenerator ℤ X 1 (pathSimplex p))
      = chainGenerator ℤ X 0 (pointSimplex X b) - chainGenerator ℤ X 0 (pointSimplex X a) := by
  rw [singularBoundary_chainGenerator_formula ℤ X 0 (pathSimplex p)]
  rw [Fin.sum_univ_two]
  rw [faceSimplex_zero_pathSimplex, faceSimplex_one_pathSimplex]
  -- STRIKE 95 (run 46514672235 receipt): coefficients now reduce clean
  -- (`1 • B + -1 • A = B + -A`, Module-path smul). The bridge rw missed on
  -- the cast spelling (↑1 vs 1). Retest the strike-93 term-mode exact on
  -- the CLEAN goal: if the instance pair (one_smul/neg_one_zsmul synthesis
  -- vs the formula-inherited Module path) is default-defeq it closes; if
  -- not, the error now isolates the instances with zero coefficient noise.
  rw [sub_eq_add_neg]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hB : (1 : ℤ) • chainGenerator ℤ X 0 (pointSimplex X b)
      = chainGenerator ℤ X 0 (pointSimplex X b) := one_smul ℤ _
  have hA : (-1 : ℤ) • chainGenerator ℤ X 0 (pointSimplex X a)
      = -chainGenerator ℤ X 0 (pointSimplex X a) := neg_one_zsmul _
  exact (congrArg (· + (-1 : ℤ) • chainGenerator ℤ X 0 (pointSimplex X a)) hB).trans
    (congrArg (chainGenerator ℤ X 0 (pointSimplex X b) + ·) hA)

/-- For points joined by a path, the difference of the corresponding `0`-simplex
generators is a boundary. -/
theorem chainGenerator_sub_mem_range_of_path {a b : X} (p : Path a b) :
    chainGenerator ℤ X 0 (pointSimplex X b) - chainGenerator ℤ X 0 (pointSimplex X a)
      ∈ LinearMap.range (singularBoundary ℤ X 0).hom :=
  ⟨chainGenerator ℤ X 1 (pathSimplex p), boundary_pathSimplex p⟩

/-
For points in the same (path-)connected space, the difference of their
`0`-simplex generators is a boundary.
-/
theorem chainGenerator_sub_mem_range [PathConnectedSpace X] (σ τ : singularSimplices X 0) :
    chainGenerator ℤ X 0 σ - chainGenerator ℤ X 0 τ
      ∈ LinearMap.range (singularBoundary ℤ X 0).hom := by
        have h_simplices : ∃ a b : X, σ = pointSimplex X a ∧ τ = pointSimplex X b := by
          refine' ⟨ _, _, _, _ ⟩;
          exact ( singularSimplexAsContinuousMap X 0 σ ) ( stdSimplex.vertex 0 );
          exact ( singularSimplexAsContinuousMap X 0 τ ) ( stdSimplex.vertex 0 );
          · apply singularSimplices_ext;
            ext x;
            rw [ show x = stdSimplex.vertex 0 from delta0_subsingleton x ( stdSimplex.vertex 0 ) ];
            rfl;
          · apply singularSimplices_ext;
            exact ContinuousMap.ext fun x => by rw [ show x = stdSimplex.vertex 0 from delta0_subsingleton _ _ ] ; rfl;
        obtain ⟨ a, b, rfl, rfl ⟩ := h_simplices;
        have := chainGenerator_sub_mem_range_of_path ( PathConnectedSpace.somePath b a ) ; aesop;

/-! ## The augmentation -/

/-- The augmentation `ε : C₀(X; ℤ) → ℤ` summing the coefficients (each `0`-simplex
generator maps to `1`). -/
noncomputable def aug (X : TopCat.{0}) : singularChainGroup ℤ X 0 ⟶ ModuleCat.of ℤ ℤ :=
  Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ))

@[simp] theorem aug_generator (σ : singularSimplices X 0) :
    (aug X).hom (chainGenerator ℤ X 0 σ) = 1 := by
      have key : ( Limits.Sigma.ι ( fun _ : singularSimplices X 0 => ModuleCat.of ℤ ℤ ) σ
          ≫ Limits.Sigma.desc ( fun _ => 𝟙 ( ModuleCat.of ℤ ℤ ) ) )
          = 𝟙 ( ModuleCat.of ℤ ℤ ) := Sigma.ι_desc _ _
      first
      | ( have hval : ( aug X ).hom ( chainGenerator ℤ X 0 σ )
            = ( ModuleCat.Hom.hom ( Limits.Sigma.ι ( fun _ : singularSimplices X 0 => ModuleCat.of ℤ ℤ ) σ
            ≫ Limits.Sigma.desc ( fun _ => 𝟙 ( ModuleCat.of ℤ ℤ ) ) ) ) ( 1 : ℤ ) := rfl
          rw [ hval, key ]
          simp )
      | exact DFunLike.congr_fun ( congrArg ModuleCat.Hom.hom key ) ( 1 : ℤ )

theorem aug_boundary (c : singularChainGroup ℤ X 1) :
    (aug X).hom ((singularBoundary ℤ X 0).hom c) = 0 := by
      refine' Submodule.span_induction _ _ _ _ ( show c ∈ Submodule.span ℤ ( Set.range ( fun τ : singularSimplices X 1 => chainGenerator ℤ X 1 τ ) ) from _ );
      · exact Submodule.mem_sInf.mpr (by
        intro p hp;
        convert p.span_le.mpr hp ( show c ∈ Submodule.span ℤ ( Set.range fun τ : singularSimplices X 1 => chainGenerator ℤ X 1 τ ) from ?_ ) using 1;
        convert Submodule.mem_top;
        grind +suggestions);
      · intro x hx
        obtain ⟨τ, rfl⟩ := hx
        have h_sum : (aug X).hom ((singularBoundary ℤ X 0).hom (chainGenerator ℤ X 1 τ)) = 0 := by
          rw [ singularBoundary_chainGenerator_formula ] ; simp +decide [ Fin.sum_univ_two ] ;
          rw [ aug_generator, aug_generator ] ; norm_num
        exact h_sum;
      · aesop;
      · aesop;
      · simp +contextual [ map_smul ]

/-
Every `0`-chain is, modulo boundaries, `ε(c)` copies of a fixed basepoint
`0`-simplex.
-/
theorem sub_aug_smul_basept_mem_range [PathConnectedSpace X] (b : X)
    (c : singularChainGroup ℤ X 0) :
    c - (aug X).hom c • chainGenerator ℤ X 0 (pointSimplex X b)
      ∈ LinearMap.range (singularBoundary ℤ X 0).hom := by
        -- Work additively: the basis chains generate the chain group as an additive
        -- subgroup, so we may induct over `AddSubgroup.closure`, avoiding the
        -- scalar-action instance diamond on the `ModuleCat ℤ` carrier.
        have h_span : c ∈ AddSubgroup.closure (Set.range (chainGenerator ℤ X 0)) := by
          have hc0 : c ∈ Submodule.span ℤ (Set.range (chainGenerator ℤ X 0)) := by
            rw [chainGenerator_span_top]; exact Submodule.mem_top
          induction hc0 using Submodule.span_induction with
          | mem y hy => exact AddSubgroup.subset_closure hy
          | zero => exact zero_mem _
          | add p q _ _ hp hq => exact add_mem hp hq
          | smul r a _ ha => convert zsmul_mem ha r using 1; exact int_smul_eq_zsmul _ r a
        induction h_span using AddSubgroup.closure_induction with
        | mem c hc =>
            obtain ⟨σ, rfl⟩ := hc
            rw [aug_generator, one_zsmul]
            exact chainGenerator_sub_mem_range σ (pointSimplex X b)
        | zero => simp
        | add x y _ _ hx hy =>
            have h : x + y - (aug X).hom (x + y) • chainGenerator ℤ X 0 (pointSimplex X b)
                = (x - (aug X).hom x • chainGenerator ℤ X 0 (pointSimplex X b))
                  + (y - (aug X).hom y • chainGenerator ℤ X 0 (pointSimplex X b)) := by
              rw [map_add, add_zsmul]; abel
            rw [h]; exact Submodule.add_mem _ hx hy
        | neg x _ hx =>
            have h : -x - (aug X).hom (-x) • chainGenerator ℤ X 0 (pointSimplex X b)
                = -(x - (aug X).hom x • chainGenerator ℤ X 0 (pointSimplex X b)) := by
              rw [map_neg, neg_zsmul]; abel
            rw [h]; exact Submodule.neg_mem _ hx

end SphereOddDegree