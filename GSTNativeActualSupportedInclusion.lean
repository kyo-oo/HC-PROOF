import GSTNativeRelativeDetectorDecomposition
import HamSandwich.SphereOddDegree.AlgebraicTopology.BarycentricSubdivisionHomotopyFormula
import HamSandwich.SphereOddDegree.AlgebraicTopology.CoordinateProjection
import GSTNativeSupportedDualExactness
noncomputable section
namespace GSTNativeActualSupportedInclusion
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open SphereOddDegree SphereOddDegree.AffineBarycentricSubdivision

/-! Narrow dependency specialization of the owner's SubChainSubspaceBridge:
only its basis injection lemmas are needed for this extension. -/
section BasisInjection
variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-- The inclusion of a subspace `S ⊆ X` as a morphism of topological spaces. -/
def sInclusion (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem sInclusion_hom_apply (S : Set X) (x : S) :
    (ConcreteCategory.hom (sInclusion S)) x = (x : X) := rfl

theorem pushSimplex_sInclusion_injective (S : Set X) (n : ℕ) :
    Function.Injective (pushSimplex (sInclusion S) n) := by
      intro τ₁ τ₂ h_eq;
      apply_fun fun x => singularSimplexAsContinuousMap X n x at h_eq;
      rw [ pushSimplex_continuousMap, pushSimplex_continuousMap ] at h_eq;
      simp_all +decide [ funext_iff, sInclusion ];
      convert h_eq using 1;
      simp +decide [ funext_iff, ContinuousMap.ext_iff, singularSimplexAsContinuousMap ]

/-- A reindexing of simplices `g` induces, via the coproduct universal property, a
linear map on chain groups; it sends a basis generator `[σ]` to `[g σ]`. -/
noncomputable def reindexChainMap (R : Type) [CommRing R] {Y : TopCat.{0}} (n : ℕ)
    (g : singularSimplices Y n → singularSimplices X n) :
    singularChainGroup R Y n ⟶ singularChainGroup R X n :=
  Limits.Sigma.desc (fun s => Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g s))

@[simp] theorem reindexChainMap_generator {Y : TopCat.{0}} (n : ℕ)
    (g : singularSimplices Y n → singularSimplices X n) (σ : singularSimplices Y n) :
    (reindexChainMap R n g).hom (chainGenerator R Y n σ) = chainGenerator R X n (g σ) := by
      -- the green sibling's structure (singularChainMap_generator,
      -- BarycentricSubdivisionHomotopyOperator:66-90): unfold to the coproduct
      -- spellings, prove the Sigma.ι-desc key under a hedged simp, consume by
      -- DFunLike.congr_fun through the concrete-comp defeq — no convert, no
      -- ascription, no instance drift.
      unfold reindexChainMap chainGenerator
      have key : (Limits.Sigma.ι (fun _ : singularSimplices Y n => ModuleCat.of R R) σ)
          ≫ Limits.Sigma.desc (fun s => Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g s))
          = Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g σ) := by
        first
          | simp +decide [CategoryTheory.Limits.colimit.ι_desc]
          | exact CategoryTheory.Limits.colimit.ι_desc _ _
          | rfl
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) (1 : R)

/-
If `g` is a set-level left inverse of `pushSimplex f n`, then `reindexChainMap R n g`
is a left inverse of `singularChainMap R f n` at the level of chain groups.
-/
set_option backward.isDefEq.respectTransparency false in
theorem reindexChainMap_comp_singularChainMap {Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (g : singularSimplices Y n → singularSimplices X n)
    (hg : Function.LeftInverse g (pushSimplex f n)) :
    singularChainMap R f n ≫ reindexChainMap R n g = 𝟙 _ := by
  apply Limits.Sigma.hom_ext
  intro i
  rw [← Category.assoc]
  have hk : (Limits.Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) i)
      ≫ singularChainMap R f n = Limits.Sigma.ι
      (fun (_ : singularSimplices Y n) => ModuleCat.of R R) (pushSimplex f n i) := by
    unfold singularChainMap pushSimplex
    first
      | simp [singularChainComplexFunctor,SSet.chainComplexFunctor,SimplicialObject.whiskering,Limits.sigmaConst]
      | simp [singularChainSimplicialModule,SimplicialObject.whiskering,Limits.sigmaConst]
      | rfl
  rw [hk]
  unfold reindexChainMap
  rw [Limits.Sigma.ι_desc,hg]
  exact (Category.comp_id (Limits.Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) i)).symm

/-
The free-module chain map induced by an injective reindexing of simplices is
injective.  A left inverse is built from any set-level retraction of the index
map.
-/
theorem singularChainMap_injective_of_pushSimplex_injective {Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (hf : Function.Injective (pushSimplex f n)) :
    Function.Injective (singularChainMap R f n).hom := by
      by_cases h : Nonempty (singularSimplices X n);
      · have := @reindexChainMap_comp_singularChainMap R _ X Y f n ( Function.invFun ( pushSimplex f n ) ) ( Function.leftInverse_invFun hf );
        exact Function.HasLeftInverse.injective ⟨ _, fun x => by simpa using congr_arg ( fun g => g x ) this ⟩;
      · have he : 𝟙 (singularChainGroup R X n) = 0 := by
          apply Limits.Sigma.hom_ext
          intro i
          exact False.elim (h ⟨i⟩)
        intro x y _
        have hx : x = 0 := congrArg (fun k : singularChainGroup R X n ⟶ singularChainGroup R X n => k.hom x) he
        have hy : y = 0 := congrArg (fun k : singularChainGroup R X n ⟶ singularChainGroup R X n => k.hom y) he
        exact hx.trans hy.symm

end BasisInjection
theorem complement_injective (X : TopCat) (W : Set X) (n : ℕ) :
    Function.Injective (complementChain X W n).hom := by
  exact singularChainMap_injective_of_pushSimplex_injective (R:=ℚ) (sInclusion Wᶜ) n
    (pushSimplex_sInclusion_injective Wᶜ n)
abbrev Ch (X : TopCat) (n : ℕ) := (singularChainsOf X).X n

def nestedComp (X : TopCat) {D W : Set X} (h : D ⊆ W) : TopCat.of ↥Wᶜ ⟶ TopCat.of ↥Dᶜ :=
  TopCat.ofHom ⟨fun x => ⟨x.val,Set.compl_subset_compl.mpr h x.property⟩,Continuous.subtype_mk continuous_subtype_val _⟩

def nestedCompChain (X : TopCat) {D W : Set X} (h : D ⊆ W) (n : ℕ) :=
  singularChainMap ℚ (nestedComp X h) n

theorem nestedCompChain_apply (X : TopCat) {D W : Set X} (h : D ⊆ W) (n : ℕ) (a : Ch (TopCat.of ↥Wᶜ) n) :
    complementChain X W n a = complementChain X D n (nestedCompChain X h n a) := by
  have he : sInclusion Wᶜ = nestedComp X h ≫ sInclusion Dᶜ := by rfl
  have hm := singularChainMap_comp ℚ (nestedComp X h) (sInclusion Dᶜ) n
  rw [← he] at hm
  exact congrArg (fun f : Ch (TopCat.of ↥Wᶜ) n ⟶ Ch X n => f.hom a) hm

theorem complement_range_anti (X : TopCat) {D W : Set X} (h : D ⊆ W) (n : ℕ) :
    LinearMap.range (complementChain X W n).hom ≤ LinearMap.range (complementChain X D n).hom := by
  rintro _ ⟨a,rfl⟩
  exact ⟨nestedCompChain X h n a,(nestedCompChain_apply X h n a).symm⟩

theorem complement_boundary (X : TopCat) (D : Set X) (n : ℕ) (a : Ch (TopCat.of ↥Dᶜ) (n+1)) :
    (singularChainsOf X).d (n+1) n (complementChain X D (n+1) a) =
    complementChain X D n ((singularChainsOf (TopCat.of ↥Dᶜ)).d (n+1) n a) := by
  exact congrArg (fun f : Ch (TopCat.of ↥Dᶜ) (n+1) ⟶ Ch X n => f.hom a) (singularChainMap_boundary ℚ (sInclusion Dᶜ) n)

/-- Genuine supported cochain extension across the discarded locus D,
provided actual relative chain exactness. No ambient-exact surrogate. -/
theorem extend_actual_supported (X : TopCat) (D W : Set X) (hDW : D ⊆ W) (n : ℕ)
    (φU : Ch (TopCat.of ↥Dᶜ) n →ₗ[ℚ] ℚ)
    (hclosed : ∀ a, φU ((singularChainsOf (TopCat.of ↥Dᶜ)).d (n+1) n a) = 0)
    (hW : ∀ a, φU (nestedCompChain X hDW n a) = 0)
    (hex : ∀ x : Ch X (n+1), (singularChainsOf X).d (n+1) n x ∈ LinearMap.range (complementChain X D n).hom →
      ∃ y : Ch X (n+2), x - (singularChainsOf X).d (n+2) (n+1) y ∈ LinearMap.range (complementChain X D (n+1)).hom) :
    ∃ φ : Ch X n →ₗ[ℚ] ℚ,
      (∀ a, φ ((singularChainsOf X).d (n+1) n a) = 0) ∧
      (∀ a, φ (complementChain X W n a) = 0) ∧
      (∀ a, φ (complementChain X D n a) = φU a) := by
  let i := (complementChain X D n).hom
  let U := LinearMap.range i
  let V := LinearMap.range (complementChain X D (n+1)).hom
  let T := LinearMap.range (complementChain X W n).hom
  let d := ((singularChainsOf X).d (n+1) n).hom
  let b := ((singularChainsOf X).d (n+2) (n+1)).hom
  let e := LinearEquiv.ofInjective i (complement_injective X D n)
  let ψ : U →ₗ[ℚ] ℚ := φU.comp e.symm.toLinearMap
  have hψ (a : Ch (TopCat.of ↥Dᶜ) n) : ψ (e a) = φU a := by simp [ψ]
  have hTU : T ≤ U := complement_range_anti X hDW n
  have hVU : ∀ y ∈ V, d y ∈ U := by
    rintro _ ⟨a,rfl⟩
    exact ⟨(singularChainsOf (TopCat.of ↥Dᶜ)).d (n+1) n a,(complement_boundary X D n a).symm⟩
  have hdb : d.comp b = 0 := by
    ext a
    exact congrArg (fun f : Ch X (n+2) ⟶ Ch X n => f.hom a) ((singularChainsOf X).d_comp_d (n+2) (n+1) n)
  have hsub : ∀ x (hx : x ∈ T), ψ ⟨x,hTU hx⟩ = 0 := by
    rintro _ ⟨a,rfl⟩
    have he : (⟨_,hTU (LinearMap.mem_range_self _ a)⟩ : U) = e (nestedCompChain X hDW n a) := by
      apply Subtype.ext
      exact nestedCompChain_apply X hDW n a
    rw [he]
    exact (hψ (nestedCompChain X hDW n a)).trans (hW a)
  have hcl : ∀ x (hx : x ∈ V), ψ ⟨d x,hVU x hx⟩ = 0 := by
    rintro _ ⟨a,rfl⟩
    have he : (⟨_,hVU _ (LinearMap.mem_range_self _ a)⟩ : U) = e ((singularChainsOf (TopCat.of ↥Dᶜ)).d (n+1) n a) := by
      apply Subtype.ext
      exact complement_boundary X D n a
    rw [he,hψ,hclosed]
  obtain ⟨φ,hφ,hφT,hφU⟩ := GSTNativeSupportedDualExactness.extend_supported_cocycle b d V U T hTU hVU hdb ψ hsub hcl hex
  refine ⟨φ,?_,?_,?_⟩
  · intro a; exact LinearMap.congr_fun hφ a
  · intro a; exact hφT _ (LinearMap.mem_range_self _ a)
  · intro a
    have hh := LinearMap.congr_fun hφU (e a)
    exact hh.trans (hψ a)

#print axioms complement_injective
#print axioms complement_range_anti
#print axioms extend_actual_supported
end GSTNativeActualSupportedInclusion
