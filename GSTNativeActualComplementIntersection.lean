import GSTNativeActualCapNaturality
import GSTNativeRelativeDetectorDecomposition
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Genuine complement range intersection in actual singular simplex coordinates. -/
noncomputable section
namespace GSTNativeActualComplementIntersection
open CategoryTheory AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration
open GSTNativeActualCapNaturality GSTNativeFixedActualSeamRead
open GSTNativeRelativeDetectorDecomposition

def incl (X : TopCat) (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def simplexHom (X : TopCat.{0}) (n : ℕ) (s : Simplex X n) :
    (SimplexCategory.toTop.obj (SimplexCategory.mk n)) ⟶ X := s.down

def inCarrier (X : TopCat.{0}) (n : ℕ) (U : Set X) : Set (Simplex X n) :=
  { s | ∀ x : SimplexCategory.toTop.obj (SimplexCategory.mk n), simplexHom X n s x ∈ U }

theorem range_pushS_incl (X : TopCat.{0}) (n : ℕ) (U : Set X) :
    Set.range (pushS (incl X U) n) = inCarrier X n U := by
  ext s
  constructor
  · rintro ⟨t,rfl⟩
    intro x
    exact (simplexHom (TopCat.of U) n t x).property
  · intro h
    let t : Simplex (TopCat.of U) n :=
      ULift.up (TopCat.ofHom ⟨fun x => ⟨simplexHom X n s x,h x⟩,
        Continuous.subtype_mk (simplexHom X n s).hom.continuous _⟩)
    refine ⟨t,?_⟩
    apply ULift.ext
    apply TopCat.Hom.ext
    ext x
    rfl

theorem range_pushS_union_compl (X : TopCat.{0}) (n : ℕ) (W T : Set X) :
    Set.range (pushS (incl X (W ∪ T)ᶜ) n) =
      Set.range (pushS (incl X Wᶜ) n) ∩ Set.range (pushS (incl X Tᶜ) n) := by
  simp only [range_pushS_incl]
  ext s
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx),fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨hW,hT⟩ x (hx|hx)
    · exact hW x hx
    · exact hT x hx

def coords (X : TopCat) (n : ℕ) :
    (singularChainsOf X).X n ≃ₗ[ℚ] (Simplex X n →₀ ℚ) :=
  (simplexCoproductIso X n).toLinearEquiv.symm

theorem push_coords {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) :
    (coords Y n).toLinearMap.comp ((push f n).hom.comp
      (coords X n).symm.toLinearMap) =
    Finsupp.lmapDomain ℚ ℚ (pushS f n) := by
  classical
  apply Finsupp.lhom_ext
  intro s r
  change coords Y n (push f n ((coords X n).symm (Finsupp.single s r))) =
    Finsupp.mapDomain (pushS f n) (Finsupp.single s r)
  rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul]
  change r • coords Y n (push f n (simplexChain X n s)) =
    Finsupp.mapDomain (pushS f n) (r • Finsupp.single s (1:ℚ))
  rw [push_simplexChain]
  change r • ((simplexCoproductIso Y n).toLinearEquiv.symm
      ((simplexCoproductIso Y n).toLinearEquiv (Finsupp.single (pushS f n s) 1))) =
    Finsupp.mapDomain (pushS f n) (r • Finsupp.single s (1:ℚ))
  rw [LinearEquiv.symm_apply_apply, Finsupp.smul_single_one,Finsupp.smul_single_one,Finsupp.mapDomain_single]

theorem coord_range_complement (X : TopCat.{0}) (n : ℕ) (W : Set X)
    (z : (singularChainsOf X).X n) :
    z ∈ LinearMap.range (complementChain X W n).hom ↔
    coords X n z ∈ Finsupp.supported ℚ ℚ (Set.range (pushS (incl X Wᶜ) n)) := by
  classical
  let Y := TopCat.of ↥Wᶜ
  let f := incl X Wᶜ
  have h := Finsupp.lmapDomain_supported ℚ ℚ (pushS f n) (Set.univ : Set (Simplex Y n))
  rw [Finsupp.supported_univ,Submodule.map_top, Set.image_univ] at h
  change z ∈ LinearMap.range (push f n).hom ↔
    coords X n z ∈ Finsupp.supported ℚ ℚ (Set.range (pushS f n))
  rw [←h]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨coords Y n c,?_⟩
    have e := LinearMap.congr_fun (push_coords f n) (coords Y n c)
    change coords X n (push f n ((coords Y n).symm (coords Y n c))) = _ at e
    rw [LinearEquiv.symm_apply_apply] at e
    exact e.symm
  · rintro ⟨a,ha⟩
    refine ⟨(coords Y n).symm a,?_⟩
    apply (coords X n).injective
    exact (LinearMap.congr_fun (push_coords f n) a).trans ha

/-- An actual chain lies in both complement-chain ranges iff it is
the image of a chain in the complement of the union of the closed supports. -/
theorem actual_complement_range_inf (X : TopCat.{0}) (n : ℕ) (W T : Set X) :
    LinearMap.range (complementChain X W n).hom ⊓
    LinearMap.range (complementChain X T n).hom =
    LinearMap.range (complementChain X (W ∪ T) n).hom := by
  ext z
  change ((z ∈ LinearMap.range (complementChain X W n).hom) ∧
    (z ∈ LinearMap.range (complementChain X T n).hom)) ↔
    z ∈ LinearMap.range (complementChain X (W ∪ T) n).hom
  rw [coord_range_complement,coord_range_complement,coord_range_complement,
    range_pushS_union_compl]
  simp only [Finsupp.mem_supported]
  exact ⟨fun h _ hx => ⟨h.1 hx,h.2 hx⟩,fun h => ⟨fun _ hx => (h hx).1,fun _ hx => (h hx).2⟩⟩

#print axioms actual_complement_range_inf
end GSTNativeActualComplementIntersection
