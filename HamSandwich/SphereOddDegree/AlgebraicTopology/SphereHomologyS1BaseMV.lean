import HamSandwich.SphereOddDegree.AlgebraicTopology.SphereHomologyMVStep
import HamSandwich.SphereOddDegree.AlgebraicTopology.SingularH0PathConnected
import HamSandwich.SphereOddDegree.AlgebraicTopology.MayerVietoris
import Mathlib

/-!
# Mayer–Vietoris base case: `H₁(S¹; ℤ) ≅ ℤ`

We compute the integral first homology of the circle `S¹` by the singular
Mayer–Vietoris sequence applied to the two-punctured cover specialized from the
recursive step file (`SphereHomologyMVStep.lean`), with `n = 0`:

* `U = S¹ \ {north}`, `V = S¹ \ {south}` are contractible;
* `U ∩ V` (the equatorial band) is homotopy equivalent to `S⁰`.

Around degree `1` the sequence reads
`H₁(U) ⊕ H₁(V) → H₁(S¹) → H₀(U ∩ V) → H₀(U) ⊕ H₀(V)`.
The left term vanishes (contractibility), so the connecting map identifies
`H₁(S¹) ≅ ker(H₀(U ∩ V) → H₀(U) ⊕ H₀(V))`.  Using the augmentation isomorphism
`H₀(contractible) ≅ ℤ` (`SingularH0PathConnected.lean`), that kernel coincides
with the kernel of the augmentation `H₀(U ∩ V) → ℤ`, i.e. with the reduced
zeroth homology `H̃₀(S⁰) ≅ ℤ`.

The result `sphereTopHomologyIso_one : SphereTopHomologyIso 1` supplies the
`base` field of `SphereSuspensionTower`.
-/

open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision

noncomputable section
namespace SphereOddDegree

/-! ## Setup for the circle cover (the `n = 0` specialization) -/

/-- The circle `S¹` as a `TopCat` (the `n = 0` instance of `sphereSpace`). -/
abbrev circleTop : TopCat.{0} := sphereSpace 0

/-- The upper-punctured open cover member. -/
abbrev circU : Opens circleTop := upperOpens 0

/-- The lower-punctured open cover member. -/
abbrev circV : Opens circleTop := lowerOpens 0

theorem circUV_top : circU ⊔ circV = ⊤ := upperOpens_sup_lowerOpens 0

/-- The equatorial band `S¹ \ {north, south}` as a subset. -/
abbrev circBand : Set circleTop := (circU : Set circleTop) ∩ (circV : Set circleTop)

/-- The Mayer–Vietoris left map on `H₀`, `H₀(U ∩ V) → H₀(U) ⊕ H₀(V)`. -/
abbrev circF0 :
    (subChainComplex ℤ circleTop circBand).homology 0 ⟶
      (subChainComplex ℤ circleTop (circU : Set circleTop)
        ⊞ subChainComplex ℤ circleTop (circV : Set circleTop)).homology 0 :=
  HomologicalComplex.homologyMap (mvShortComplex ℤ circU circV circUV_top).f 0

/-! ## Reduced `H₀(S⁰) ≅ ℤ` -/

/-- A point of `S⁰`. -/
instance instNonemptySphere0 : Nonempty (Sphere 0) :=
  ⟨⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.norm_eq]⟩⟩

/-
**Algebra helper.** A finite free `ℤ`-module of rank `1` is isomorphic to `ℤ`.
-/
theorem linearEquiv_int_of_finrank_one {N : Type} [AddCommGroup N] [Module ℤ N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (h : Module.finrank ℤ N = 1) :
    Nonempty (N ≃ₗ[ℤ] ℤ) := by
  have := ( Module.finBasis ℤ N );
  rw [ h ] at this; exact ⟨ this.equivFun.trans ( LinearEquiv.ofFinrankEq _ _ <| by simp +decide [ h ] ) ⟩ ;

/-- **Algebra helper.** The kernel of a surjection from a rank-`2` finite free
`ℤ`-module onto `ℤ` is isomorphic to `ℤ`. -/
theorem ker_linearEquiv_int_of_finrank_two {M : Type} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (hM : Module.finrank ℤ M = 2)
    (g : M →ₗ[ℤ] ℤ) (hg : Function.Surjective g) :
    Nonempty (↥(LinearMap.ker g) ≃ₗ[ℤ] ℤ) := by
  -- There is a ℤ-module instance diamond on `↥(ker g)` (`Submodule.module` vs
  -- `AddCommGroup.toIntModule`); we work with `Submodule.module` and bridge with
  -- `Subsingleton.elim` at the end.
  have key : @Module.finrank ℤ ↥(LinearMap.ker g) _ _ (LinearMap.ker g).module = 1 := by
    letI : Module ℤ ↥(LinearMap.ker g) := (LinearMap.ker g).module
    letI : Module ℤ (M ⧸ LinearMap.ker g) := Submodule.Quotient.module _
    haveI hfin : Module.Finite ℤ ↥(LinearMap.ker g) :=
      Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.ker g))
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
    have hq := (g.quotKerEquivOfSurjective hg).finrank_eq
    rw [Module.finrank_self] at hq
    rw [hq, hM] at h1
    omega
  letI : Module ℤ ↥(LinearMap.ker g) := (LinearMap.ker g).module
  haveI hfin : Module.Finite ℤ ↥(LinearMap.ker g) :=
    Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.ker g))
  haveI hfree : Module.Free ℤ ↥(LinearMap.ker g) :=
    Module.free_of_finite_type_torsion_free'
  obtain ⟨e⟩ := linearEquiv_int_of_finrank_one key
  exact ⟨(Subsingleton.elim (LinearMap.ker g).module
    (AddCommGroup.toIntModule ↥(LinearMap.ker g))) ▸ e⟩

/-
`S⁰` has exactly two points.
-/
theorem sphere0_equiv_fin2 : Nonempty (Sphere 0 ≃ Fin 2) := by
  refine' ⟨ _ ⟩;
  refine' Equiv.ofBijective ( fun x => if x = ⟨ EuclideanSpace.single 0 1, by norm_num [ EuclideanSpace.norm_eq ] ⟩ then 0 else 1 ) ⟨ _, _ ⟩;
  · intro x y hxy;
    cases sphere_zero_eq_or_neg x ⟨ EuclideanSpace.single 0 1, by norm_num [ EuclideanSpace.norm_eq ] ⟩ <;> cases sphere_zero_eq_or_neg y ⟨ EuclideanSpace.single 0 1, by norm_num [ EuclideanSpace.norm_eq ] ⟩ <;> aesop;
  · intro x;
    fin_cases x <;> simp +decide;
    refine' ⟨ EuclideanSpace.single 0 ( -1 ), _, _ ⟩ <;> norm_num;
    exact ne_of_apply_ne ( fun x => x 0 ) ( by norm_num )

/-
**Topology helper.** `H₀(S⁰; ℤ)` is a finite free `ℤ`-module of rank `2`.
-/
theorem h0_sphere0_free_finrank :
    Module.Free ℤ ((singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0) ∧
    Module.Finite ℤ ((singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0) ∧
    Module.finrank ℤ ((singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0) = 2 := by
  refine' ⟨ _, _, _ ⟩;
  · -- STRIKE 110 (run 46575505895 receipts): the convert-diamonds were
    -- UNCLOSED, not uncloseable. The leftover goals are exactly (a) the
    -- ℤ-instance equalities `Int.instCommRing.toRing = Int.instRing` and
    -- `Int.instSemiring = Int.instRing.toSemiring` — both sides are
    -- `inferInstance`-defs over the one root `Int.instCommRing`
    -- (Mathlib/Algebra/Ring/Int/Defs.lean: `instance instRing : Ring ℤ :=
    -- inferInstance`, same for instSemiring), so they are defeq at default
    -- transparency; and (b) the homology-object equality
    -- `HomologicalComplex.homology (singularChainComplex ℤ X) 0 =
    -- ((singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj X`
    -- — both sides unfold to the same complex with
    -- `(homologyFunctor _ _ 0).obj K ≡ K.homology 0` (the green
    -- `subspaceHomologyIsoℤ` type-check is the in-repo witness of this
    -- defeq). `rfl` closes every one.
    have := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace ( ModuleCat ℤ ) ( ModuleCat.of ℤ ℤ ) ( TopCat.of ( Sphere 0 ) );
    have := this.toLinearEquiv;
    convert Module.Free.of_equiv this.symm <;> rfl
  · have := singularHomologyFunctorZeroOfTotallyDisconnectedSpace ( ModuleCat ℤ ) ( ModuleCat.of ℤ ℤ ) ( TopCat.of ( Sphere 0 ) );
    have := this.toLinearEquiv;
    -- STRIKE 110: same convert-diamond closure as the Free bullet.
    convert Module.Finite.of_surjective this.symm.toLinearMap this.symm.surjective <;> rfl
  · obtain ⟨ e ⟩ := sphere0_equiv_fin2;
    have h_iso : (singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0 ≅ ModuleCat.of ℤ (DirectSum (Sphere 0) (fun _ => ℤ)) := by
      -- STRIKE 110 (run 46575505895 receipt): the convert left exactly one
      -- goal, the homology-object defeq (see the Free bullet note) — `rfl`
      -- closes it at default transparency.
      convert singularHomologyFunctorZeroOfTotallyDisconnectedSpace ( ModuleCat ℤ ) ( ModuleCat.of ℤ ℤ ) ( TopCat.of ( Sphere 0 ) ) |> CategoryTheory.Iso.trans <| ModuleCat.coprodIsoDirectSum _;
      rfl
    convert LinearEquiv.finrank_eq ( h_iso.toLinearEquiv ) using 1;
    simp +decide [ Module.finrank ];
    rw [ Cardinal.mk_congr e ] ; norm_num

/-
**Reduced zeroth homology of `S⁰`.** The kernel of the augmentation
`H₀(S⁰; ℤ) → ℤ` is isomorphic to `ℤ`.
-/
theorem reducedH0_sphere0_iso :
    Nonempty (kernel (H0aug (TopCat.of (Sphere 0))) ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨hFree, hFin, hrank⟩ := h0_sphere0_free_finrank
  haveI := hFree
  haveI := hFin
  obtain ⟨e⟩ := ker_linearEquiv_int_of_finrank_two hrank
    (ModuleCat.Hom.hom (H0aug (TopCat.of (Sphere 0)))) (surjective_H0aug _)
  -- Use the isomorphism from the kernel to the integers to construct the desired isomorphism.
  apply Nonempty.intro;
  refine' CategoryTheory.Iso.trans _ ( LinearEquiv.toModuleIso e );
  convert ModuleCat.kernelIsoKer _;
  exact Subsingleton.elim _ _

/-! ## The kernel of the band augmentation is `ℤ` -/

/-- The kernel of the band augmentation `H₀(U ∩ V) → ℤ` is isomorphic to `ℤ`,
using the homotopy equivalence `U ∩ V ≃ S⁰` and `reducedH0_sphere0_iso`. -/
theorem kerBand_iso :
    Nonempty (kernel (subH0aug circleTop circBand) ≅ ModuleCat.of ℤ ℤ) := by
  have hnat : (singularHomologyℤ_isoOfHomotopyEquivSpace 0 (sphereBandHomotopyEquiv 0)).hom
      ≫ H0aug (TopCat.of (Sphere 0)) = H0aug (TopCat.of ↑(sphereBand 0)) :=
    H0aug_natural (TopCat.ofHom (sphereBandHomotopyEquiv 0).toFun)
  refine ⟨?_⟩
  refine kernelIsIsoComp (subspaceHomologyIsoℤ circleTop circBand 0).hom
    (H0aug (TopCat.of circBand)) ≪≫ ?_
  refine kernelIsoOfEq hnat.symm ≪≫ ?_
  exact kernelIsIsoComp (singularHomologyℤ_isoOfHomotopyEquivSpace 0 (sphereBandHomotopyEquiv 0)).hom
    (H0aug (TopCat.of (Sphere 0))) ≪≫ reducedH0_sphere0_iso.some

/-! ## The Mayer–Vietoris kernel identity -/

/-
The MV left map's first component is the inclusion `U ∩ V ↪ U`.
-/
theorem circF_comp_fst :
    (mvShortComplex ℤ circU circV circUV_top).f ≫ biprod.fst
      = mvInclUV_U ℤ circU circV := by
  -- STRIKE 108 (run 46569896840 receipt): the strike-107 rfl-rw of `.f`
  -- inserted the lift-term into the goal's comp whose implicit objects
  -- were X₂-projection-spelled — the mixed goal was type-incorrect at
  -- implicit transparency and lift_fst's pattern-match died. Full-goal
  -- `show` FIRST: the lift-comp restated with its OWN uniform spelling
  -- (band → direct biproduct), then the bare exact fires — the literal
  -- lift-term grounds lift_fst's implicits.
  show biprod.lift (mvInclUV_U ℤ circU circV) (-(mvInclUV_V ℤ circU circV)) ≫ biprod.fst
      = mvInclUV_U ℤ circU circV
  -- STRIKE 109 (run 46571277447 receipt): the exact-path races instance
  -- synthesis against expected-type unification (stuck metavars even on
  -- the literal-lift goal). The rw-path assigns the lemma's implicits from
  -- the kabstract pattern-match FIRST, then synthesizes the grounded
  -- instance.
  rw [biprod.lift_fst]

/-
The MV left map's second component is minus the inclusion `U ∩ V ↪ V`.
-/
theorem circF_comp_snd :
    (mvShortComplex ℤ circU circV circUV_top).f ≫ biprod.snd
      = -(mvInclUV_V ℤ circU circV) := by
  -- STRIKE 108: same full-goal show as circF_comp_fst — the lift-comp at
  -- its own uniform spelling, then the bare lift_snd exact.
  show biprod.lift (mvInclUV_U ℤ circU circV) (-(mvInclUV_V ℤ circU circV)) ≫ biprod.snd
      = -(mvInclUV_V ℤ circU circV)
  rw [biprod.lift_snd]

/-- **Joint monomorphism of the homology biproduct projections.** An element of
`H₀(X₂)` is zero iff both of its biproduct components vanish. -/
theorem biprod_homology_zero_iff
    (y : ((mvShortComplex ℤ circU circV circUV_top).X₂).homology 0) :
    y = 0 ↔
      (HomologicalComplex.homologyMap (biprod.fst :
          (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) y = 0
        ∧ (HomologicalComplex.homologyMap (biprod.snd :
          (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) y = 0 := by
  constructor
  · rintro rfl
    -- STRIKE 106 (run 46565409213 receipt): the bare `simp` left the
    -- conjunction untouched (it does not split top-level ∧-goals).
    -- Each component is `map_zero` on the homology-map's hom.
    exact ⟨map_zero _, map_zero _⟩
  · rintro ⟨h1, h2⟩
    have htot :
        (biprod.fst : (subChainComplex ℤ circleTop (circU : Set circleTop)
            ⊞ subChainComplex ℤ circleTop (circV : Set circleTop)) ⟶ _) ≫ biprod.inl
          + (biprod.snd : _ ⟶ _) ≫ biprod.inr
          = 𝟙 (subChainComplex ℤ circleTop (circU : Set circleTop)
            ⊞ subChainComplex ℤ circleTop (circV : Set circleTop)) := biprod.total
    have hmap := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) htot
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_id] at hmap
    have hy := congrArg (fun ψ => ψ y) hmap
    -- STRIKE 107 (runs 46565409213/46567872326 receipts): the simp CANNOT
    -- decompose the coe-application of the LinearMap sum — the carrier
    -- Module-instance diamond (ModuleCat-derived vs toIntModule) blocks
    -- LinearMap.add_apply/comp_apply at simp's restricted transparency
    -- (both flagged unused in the receipts). Manual decomposition: retype
    -- hy as the element-level equation FIRST (the have-typecheck rides
    -- default-transparency defeq, where the sum/comp applications and
    -- LinearMap.id all unfold); h1/h2 then substitute the inner
    -- applications and map_zero/add_zero collapse — exact-mode rw lemmas
    -- handle the coe forms fine.
    have hy0 : (HomologicalComplex.homologyMap (biprod.inl :
          subChainComplex ℤ circleTop (circU : Set circleTop) ⟶ _) 0)
        ((HomologicalComplex.homologyMap (biprod.fst :
          (subChainComplex ℤ circleTop (circU : Set circleTop)
            ⊞ subChainComplex ℤ circleTop (circV : Set circleTop)) ⟶ _) 0) y)
      + (HomologicalComplex.homologyMap (biprod.inr :
          subChainComplex ℤ circleTop (circV : Set circleTop) ⟶ _) 0)
        ((HomologicalComplex.homologyMap (biprod.snd :
          (subChainComplex ℤ circleTop (circU : Set circleTop)
            ⊞ subChainComplex ℤ circleTop (circV : Set circleTop)) ⟶ _) 0) y) = y := hy
    rw [h1, h2, map_zero, map_zero] at hy0
    -- STRIKE 109 (run 46571277447 receipt): hy0 is now `0 + 0 = y` but the
    -- `+` is X₂-spelled in its output type while `add_zero`'s instance
    -- synthesizes at the biproduct spelling — the bare rw dies on the
    -- HAdd third-argument split. Close via the trans-chain: the exact-mode
    -- defeq unifies the HAdd instances at default transparency.
    exact hy0.symm.trans (add_zero 0)

/-- **The Mayer–Vietoris kernel coincides with the reduced-`H₀` kernel.**
`ker(H₀(U ∩ V) → H₀(U) ⊕ H₀(V)) ≅ ker(H₀(U ∩ V) → ℤ)`. -/
theorem kerF0_iso_kerBand :
    Nonempty (kernel circF0 ≅ kernel (subH0aug circleTop circBand)) := by
  haveI := isIso_subH0aug circleTop (circU : Set circleTop)
  haveI := isIso_subH0aug circleTop (circV : Set circleTop)
  have hUeq : HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0
      ≫ subH0aug circleTop (circU : Set circleTop) = subH0aug circleTop circBand :=
    subH0aug_natural_inclusion circleTop circBand (circU : Set circleTop) Set.inter_subset_left
  have hVeq : HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0
      ≫ subH0aug circleTop (circV : Set circleTop) = subH0aug circleTop circBand :=
    subH0aug_natural_inclusion circleTop circBand (circV : Set circleTop) Set.inter_subset_right
  have hfst : circF0 ≫ HomologicalComplex.homologyMap
      (biprod.fst : (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0
      = HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0 := by
    -- STRIKE 109 (run 46571277447 receipt): the ← homologyMap_comp
    -- REBUILD constructs (φ ≫ ψ) whose implicit middle (X₂-projection vs
    -- direct biproduct) only unifies at default transparency — the rw's
    -- motive typecheck at implicit transparency dies. The lemma-app-exact
    -- instead: homologyMap_comp's own application elaborates the comp at
    -- default transparency, and the .symm.trans chain rides congrArg.
    show HomologicalComplex.homologyMap (mvShortComplex ℤ circU circV circUV_top).f 0
        ≫ HomologicalComplex.homologyMap
          (biprod.fst : (subChainComplex ℤ circleTop ↑circU
            ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0
      = HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0
    -- STRIKE 110 (run 46575505895 receipt): the strike-109 term died on the
    -- LEADING-DOT parse — `(...).symm\n      .trans (...)` elaborates `.trans`
    -- as an extra ARGUMENT to `Eq.symm (...)` ("Function expected ... applied
    -- to the argument .trans"). Postfix chains `.symm.trans` parse cleanly
    -- (the green `hy0.symm.trans` at the biprod_homology_zero_iff tail is
    -- the in-file witness). The homologyMap_comp application itself
    -- elaborates the composite at default transparency; the congrArg rides
    -- circF_comp_fst.
    exact (HomologicalComplex.homologyMap_comp (mvShortComplex ℤ circU circV circUV_top).f
      (biprod.fst : (subChainComplex ℤ circleTop ↑circU
        ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0).symm.trans
      (congrArg (fun φ => HomologicalComplex.homologyMap φ 0) circF_comp_fst)
  have hsnd : circF0 ≫ HomologicalComplex.homologyMap
      (biprod.snd : (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0
      = -(HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) := by
    show HomologicalComplex.homologyMap (mvShortComplex ℤ circU circV circUV_top).f 0
        ≫ HomologicalComplex.homologyMap
          (biprod.snd : (subChainComplex ℤ circleTop ↑circU
            ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0
      = -(HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0)
    -- STRIKE 110: postfix `.symm.trans` (no leading dots — see the hfst
    -- note), and the final link is the PLAIN `homologyMap_neg`
    -- (`homologyMap (-φ) i = -homologyMap φ i`, ShortComplex/HomologicalComplex.lean:772)
    -- whose LHS `homologyMap (-(mvInclUV_V)) 0` matches the congrArg chain's
    -- endpoint directly — the strike-109 congrArg (fun ψ => -ψ)-wrap
    -- double-negated both sides and could never match.
    exact ((HomologicalComplex.homologyMap_comp (mvShortComplex ℤ circU circV circUV_top).f
      (biprod.snd : (subChainComplex ℤ circleTop ↑circU
        ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0).symm.trans
      (congrArg (fun φ => HomologicalComplex.homologyMap φ 0) circF_comp_snd)).trans
      (HomologicalComplex.homologyMap_neg (mvInclUV_V ℤ circU circV) 0)
  have hinjU : Function.Injective (ModuleCat.Hom.hom (subH0aug circleTop (circU : Set circleTop))) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hinjV : Function.Injective (ModuleCat.Hom.hom (subH0aug circleTop (circV : Set circleTop))) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hUx : ∀ z, (subH0aug circleTop (circU : Set circleTop))
      ((HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) z)
      = subH0aug circleTop circBand z := by
    intro z
    have h : (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0
        ≫ subH0aug circleTop (circU : Set circleTop)) z = subH0aug circleTop circBand z :=
      congrArg (fun ψ => ψ z) hUeq
    rwa [CategoryTheory.comp_apply] at h
  have hVx : ∀ z, (subH0aug circleTop (circV : Set circleTop))
      ((HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) z)
      = subH0aug circleTop circBand z := by
    intro z
    have h : (HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0
        ≫ subH0aug circleTop (circV : Set circleTop)) z = subH0aug circleTop circBand z :=
      congrArg (fun ψ => ψ z) hVeq
    rwa [CategoryTheory.comp_apply] at h
  have hfx : ∀ z, (HomologicalComplex.homologyMap (biprod.fst :
      (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0)
      (circF0 z) = (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) z := by
    intro z
    have h : (circF0 ≫ HomologicalComplex.homologyMap (biprod.fst :
        (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) z
        = (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) z :=
      congrArg (fun ψ => ψ z) hfst
    rwa [CategoryTheory.comp_apply] at h
  have hsx : ∀ z, (HomologicalComplex.homologyMap (biprod.snd :
      (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0)
      (circF0 z) = -((HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) z) := by
    intro z
    have h : (circF0 ≫ HomologicalComplex.homologyMap (biprod.snd :
        (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) z
        = (-(HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0)) z :=
      congrArg (fun ψ => ψ z) hsnd
    rw [CategoryTheory.comp_apply] at h
    refine h.trans ?_
    simp
  have hker : LinearMap.ker (ModuleCat.Hom.hom circF0)
      = LinearMap.ker (ModuleCat.Hom.hom (subH0aug circleTop circBand)) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcx : circF0 x = 0 := hx
      show subH0aug circleTop circBand x = 0
      rw [← hUx x, ← hfx x, hcx, map_zero, map_zero]
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hbandx : subH0aug circleTop circBand x = 0 := hx
      have hax : (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) x = 0 := by
        apply hinjU; rw [map_zero, hUx x, hbandx]
      have hbx : (HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) x = 0 := by
        apply hinjV; rw [map_zero, hVx x, hbandx]
      show circF0 x = 0
      refine (biprod_homology_zero_iff (circF0 x)).mpr ⟨?_, ?_⟩
      · rw [hfx x, hax]
      · rw [hsx x, hbx, neg_zero]
  exact ⟨ModuleCat.kernelIsoKer circF0 ≪≫ eqToIso (by rw [hker]) ≪≫
    (ModuleCat.kernelIsoKer (subH0aug circleTop circBand)).symm⟩

/-! ## Assembling the Mayer–Vietoris connecting isomorphism -/

/-
`H₁(S¹) ≅ ker(H₀(U ∩ V) → H₀(U) ⊕ H₀(V))`, the connecting isomorphism onto the
kernel (the connecting map is mono since `H₁(U) ⊕ H₁(V) = 0`, and its image is the
kernel by exactness).
-/
theorem sphereH1_iso_kerF0 :
    Nonempty (sphereTopHomologyℤ 1 ≅ kernel circF0) := by
  refine' ⟨ _ ⟩;
  refine' ( sphereModelHomologyIso 1 1 ).trans _;
  -- STRIKE 111 (run 46589814635 receipt): the strike-110 rewrite dropped the
  -- δ-mono block as dead weight — it is LOAD-BEARING: `Exact.fIsKernel`'s
  -- elaboration triggers TC search for `Mono` of the homology-SC's f, i.e.
  -- of the connecting map δ (the receipt's "failed to synthesize instance
  -- Mono {...}.f"), and no global instance provides it. The block below is
  -- the strike-109-era proof verbatim (green in runs 46571277447 /
  -- 46575505895 — the only change is `have` → `haveI` so TC finds it).
  haveI hδ_mono : Mono ( (mvShortExact ℤ circU circV circUV_top).δ 1 0 (by simp [ComplexShape.down_Rel]) ) := by
    have hδ_zero : IsZero ( (mvShortComplex ℤ circU circV circUV_top).X₂.homology 1 ) := by
      apply isZero_mvX₂_homology;
      · convert isZero_subChainComplex_homology_of_contractible circleTop ( ↑circU ) 1 ( by norm_num ) using 1;
      · apply isZero_subChainComplex_homology_of_contractible circleTop (lowerOpens 0) 1 (by norm_num);
    have := ( mvShortExact ℤ circU circV circUV_top ).homology_exact₃ 1 0 ( by simp [ ComplexShape.down_Rel ] );
    convert this.mono_g;
    simp +decide [ hδ_zero.eq_of_src ];
    exact Or.inl ( hδ_zero.eq_of_src _ _ );
  -- STRIKE 110 (runs 46571277447/46575505895 receipts): the strike-106/109
  -- shape `convert (smallChains_homologyIso ...).symm.trans _ using 1`
  -- polluted the goal list — the `_`-metavariable slot plus `using 1`
  -- produces the ?m-Prop congruence goals FIRST and the hole-goal LAST,
  -- so the closing convert fed the Iso-term into a Prop-slot (the
  -- "expected ?m.243 of sort Prop" receipt) while the δ-mono block proved
  -- a fact nothing consumed. Convert-free rebuild: two `refine'` steps walk
  -- the iso chain at exact-mode default transparency —
  -- `(singularChainComplex ℤ (TopCat.of (Sphere 1))).homology 1` unifies
  -- with `(singularHomologyℤ 1).obj (TopCat.of (Sphere 1))` by the
  -- homologyFunctor-obj defeq (the green `subspaceHomologyIsoℤ`
  -- type-check is the in-repo witness) — and the endpoint is the
  -- conePointUniqueUpToIso between the two kernel-fork points: the left
  -- point is the source of the connecting δ, i.e.
  -- `(mvShortComplex ℤ circU circV circUV_top).X₃.homology 1`, which
  -- delta-unfolds (X₃ := twoOpenCoverSmallChains := smallChainComplex ℤ
  -- circleTop (twoSetCover …), circleTop := sphereSpace 0 ≡ TopCat.of
  -- (Sphere 1)) to exactly the smallChains homology the chain lands on;
  -- the right point is `kernel circF0` (circF0 IS the homology-SC's g by
  -- its own definition, so `Exact.fIsKernel`'s fork is a fork over
  -- circF0).
  -- STRIKE 112 (run 46590528390 receipts): two independent defects at the
  -- closing exact. (1) The `?t` cone metavariable is goal-assigned
  -- `limit.cone (parallelPair circF0 0)`, so `kernelIsKernel circF0`
  -- (IsLimit (Fork.ofι (kernel.ι circF0) ⋯)) misses the cone shape — feed
  -- `CategoryTheory.Limits.limit.isLimit (parallelPair circF0 0)` (its cone
  -- IS `limit.cone (parallelPair circF0 0)`), whose fork point
  -- `(limit.cone …).pt ≡ limit (parallelPair circF0 0) ≡ kernel circF0`
  -- (limit/kernel are transparent abbreviations) unifies with the goal's
  -- RHS. (2) The Mono-instance demand is satisfied by the haveI above, and
  -- the TC match assigns the homology_exact₁ Rel-proof metavariable from
  -- the haveI's own proof term — so a fresh `(by simp [ComplexShape.down_Rel])`
  -- here is an orphaned tactic block ("No goals to be solved", receipt at
  -- :444:77): pass `_` and let the haveI's proof flow in.
  refine' ( smallChains_homologyIso ℤ ( TopCat.of ( Sphere 1 ) ) ( twoSetCover circU circV circUV_top ) 1 ).symm.trans _;
  exact ( ( mvShortExact ℤ circU circV circUV_top ).homology_exact₁ 1 0 _ ).fIsKernel.conePointUniqueUpToIso ( CategoryTheory.Limits.limit.isLimit ( CategoryTheory.Limits.parallelPair circF0 0 ) )

/-! ## The base case -/

/-- **`H₁(S¹; ℤ) ≅ ℤ`** (as a `Nonempty` package). -/
theorem sphereTopHomology_one_iso_nonempty :
    Nonempty (sphereTopHomologyℤ 1 ≅ ModuleCat.of ℤ ℤ) :=
  ⟨(sphereH1_iso_kerF0).some ≪≫ (kerF0_iso_kerBand).some ≪≫ (kerBand_iso).some⟩

/-- **The base case of the sphere suspension tower:** `H₁(S¹; ℤ) ≅ ℤ`. -/
def sphereTopHomologyIso_one : SphereTopHomologyIso 1 :=
  (sphereTopHomology_one_iso_nonempty).some

end SphereOddDegree