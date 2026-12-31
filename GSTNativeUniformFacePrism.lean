import GSTNativeActualComplementIntersection
import GSTNativeActualCapBoundaryBasis
import HamSandwich.SphereOddDegree.AlgebraicTopology.Backports.PrismSimplicialHomotopy
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Basic

/-! An actual simultaneous interpolation of two finite singular banks:
the geometry supplies a single path-selection map on a pair neighborhood.
Old equal faces must remain equal; no bound on rational coefficients is used.
The existence of the geometric retraction itself is a separate receipt. -/
noncomputable section
namespace GSTNativeUniformFacePrism
open CategoryTheory AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration
open GSTNativeActualComplementIntersection GSTNativeActualCapNaturality
open GSTNativeActualCapBoundaryBasis GSTNativeFixedActualSeamRead
open scoped BigOperators

section Retraction
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual pair neighborhood: every embedded chord is contained in one
genuine retraction domain. -/
def near (e : C(X,E)) (V : Set E) : Set (X × X) :=
  {xy | ∀ t : unitInterval, e xy.1 + (t:ℝ) • (e xy.2-e xy.1) ∈ V}

def first (D : Set (X × X)) : C(D,X) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

def second (D : Set (X × X)) : C(D,X) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

/-- One retraction of the real embedded chord defines a simultaneous
homotopy on all genuine nearby pairs, including points shared by faces. -/
def chordHomotopy (e : C(X,E)) (V : Set E) (r : C(V,X))
    (he : ∀ x, e x ∈ V)
    (hr : ∀ x, r ⟨e x,he x⟩ = x) :
    ContinuousMap.Homotopy (first (near e V)) (second (near e V)) where
  toContinuousMap := r.comp
    ⟨fun tz => ⟨e tz.2.val.1 + (tz.1:ℝ) • (e tz.2.val.2-e tz.2.val.1),
      tz.2.property tz.1⟩, by
      apply Continuous.subtype_mk
      have ha : Continuous (fun tz : unitInterval × near e V => e tz.2.val.1) :=
        e.continuous.comp ((first (near e V)).continuous.comp continuous_snd)
      have hb : Continuous (fun tz : unitInterval × near e V => e tz.2.val.2) :=
        e.continuous.comp ((second (near e V)).continuous.comp continuous_snd)
      exact ha.add ((continuous_subtype_val.comp continuous_fst).smul (hb.sub ha))⟩
  map_zero_left := by
    intro z
    change r (⟨e z.val.1 + (0:ℝ) • (e z.val.2-e z.val.1), z.property 0⟩ : V) = z.val.1
    have h : (⟨e z.val.1 + (0:ℝ) • (e z.val.2-e z.val.1),
      z.property 0⟩ : V) = ⟨e z.val.1,he z.val.1⟩ := Subtype.ext (by simp)
    exact (congrArg r h).trans (hr _)
  map_one_left := by
    intro z
    change r (⟨e z.val.1 + (1:ℝ) • (e z.val.2-e z.val.1), z.property 1⟩ : V) = z.val.2
    have h : (⟨e z.val.1 + (1:ℝ) • (e z.val.2-e z.val.1),
      z.property 1⟩ : V) = ⟨e z.val.2,he z.val.2⟩ := Subtype.ext (by simp)
    exact (congrArg r h).trans (hr _)

/-- A compact actual embedded carrier inside an open retraction domain
admits one positive uniform chord radius. -/
theorem uniform_chord_near [CompactSpace X] (e:C(X,E)) (V:Set E)
    (hV:IsOpen V) (he:∀x,e x∈V) :
    ∃ δ:ℝ, 0 < δ ∧ ∀ x y, ‖e y - e x‖ < δ → (x,y) ∈ near e V := by
  have hrange:IsCompact (Set.range e):=isCompact_range e.continuous
  have hsub:Set.range e⊆V:=by rintro _ ⟨x,rfl⟩; exact he x
  obtain ⟨δ,hδ,hthick⟩:=hrange.exists_thickening_subset_open hV hsub
  refine ⟨δ,hδ,?_⟩
  intro x y hxy t
  apply hthick
  apply Metric.mem_thickening_iff.mpr
  refine ⟨e x,⟨x,rfl⟩,?_⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hxy

end Retraction

section Chains
variable {X : TopCat.{0}} (D : Set (X × X))

def p₁ : TopCat.of D ⟶ X := TopCat.ofHom (first D)
def p₂ : TopCat.of D ⟶ X := TopCat.ofHom (second D)

/-- Equal projections determine an actual paired singular simplex, not
a symbolic quotient label. -/
theorem pair_simplex_ext (n : ℕ) {s t : Simplex (TopCat.of D) n}
    (h₁ : pushS (p₁ D) n s = pushS (p₁ D) n t)
    (h₂ : pushS (p₂ D) n s = pushS (p₂ D) n t) : s=t := by
  apply ULift.ext
  apply TopCat.Hom.ext
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun u => simplexHom X n u z) h₁
  · exact congrArg (fun u => simplexHom X n u z) h₂

def pairedSimplex (n:ℕ) (f g : Simplex X n)
    (h : ∀ x : SimplexCategory.toTop.obj (SimplexCategory.mk n),
      (simplexHom X n f x,simplexHom X n g x) ∈ D) : Simplex (TopCat.of D) n :=
  ULift.up (TopCat.ofHom ⟨fun x => ⟨(simplexHom X n f x,simplexHom X n g x),h x⟩,
    Continuous.subtype_mk ((simplexHom X n f).hom.continuous.prodMk
      (simplexHom X n g).hom.continuous) _⟩)

theorem paired_fst (n:ℕ) (f g : Simplex X n) (h : ∀ x,
    (simplexHom X n f x,simplexHom X n g x)∈D) :
    pushS (p₁ D) n (pairedSimplex D n f g h)=f := by
  apply ULift.ext
  apply TopCat.Hom.ext
  apply ContinuousMap.ext
  intro x
  rfl

theorem paired_snd (n:ℕ) (f g : Simplex X n) (h : ∀ x,
    (simplexHom X n f x,simplexHom X n g x)∈D) :
    pushS (p₂ D) n (pairedSimplex D n f g h)=g := by
  apply ULift.ext
  apply TopCat.Hom.ext
  apply ContinuousMap.ext
  intro x
  rfl

theorem face_push {Y Z : TopCat.{0}} (f:Y⟶Z) (n:ℕ) (i:Fin (n+2))
    (s:Simplex Y (n+1)) :
    actualFace Z n i (pushS f (n+1) s) = pushS f n (actualFace Y n i s) := by
  unfold actualFace pushS
  exact (congrArg (fun h=>h s) ((TopCat.toSSet.map f).naturality
    (SimplexCategory.δ i).op)).symm

variable {I : Type} [Fintype I]

def bank (Y:TopCat.{0}) (n:ℕ) (s:I→Simplex Y n) (w:I→ℚ) :
    (singularChainsOf Y).X n := ∑ i, w i • simplexChain Y n (s i)

theorem bank_push {Y Z : TopCat.{0}} (f:Y⟶Z) (n:ℕ)
    (s:I→Simplex Y n) (w:I→ℚ) :
    push f n (bank Y n s w) = bank Z n (fun i=>pushS f n (s i)) w := by
  simp only [bank,map_sum,map_smul,push_simplexChain]

/-- Exact closedness of the paired bank follows by applying the old
face grouping to the literal paired faces (including newly coincident faces).
There is no coefficient-size assumption. -/
theorem paired_bank_closed (n:ℕ) (s:I→Simplex (TopCat.of D) (n+1)) (w:I→ℚ)
    (hface : ∀ (i j:I) (a b:Fin (n+2)),
      pushS (p₁ D) n (actualFace (TopCat.of D) n a (s i)) =
        pushS (p₁ D) n (actualFace (TopCat.of D) n b (s j)) →
      pushS (p₂ D) n (actualFace (TopCat.of D) n a (s i)) =
        pushS (p₂ D) n (actualFace (TopCat.of D) n b (s j)))
    (hclosed : (singularChainsOf X).d (n+1) n
      (bank X (n+1) (fun i=>pushS (p₁ D) (n+1) (s i)) w)=0) :
    (singularChainsOf (TopCat.of D)).d (n+1) n
      (bank (TopCat.of D) (n+1) s w)=0 := by
  classical
  let Y:=TopCat.of D
  let faceY : I×Fin (n+2) → Simplex Y n := fun ij=>actualFace Y n ij.2 (s ij.1)
  let faceX : I×Fin (n+2) → Simplex X n := pushS (p₁ D) n ∘ faceY
  have hfact : faceY.FactorsThrough faceX := by
    intro a b hab
    apply pair_simplex_ext D n hab
    exact hface a.1 b.1 a.2 b.2 hab
  by_cases hI : IsEmpty I
  · letI := hI
    simp [bank]
  · letI : Nonempty (Simplex Y n) := ⟨faceY (Classical.choice (not_isEmpty_iff.mp hI),0)⟩
    obtain ⟨g,hg⟩ := (Function.factorsThrough_iff (f:=faceX) faceY).mp hfact
    let F : (singularChainsOf X).X n →ₗ[ℚ] (singularChainsOf Y).X n :=
      (coords Y n).symm.toLinearMap.comp ((Finsupp.lmapDomain ℚ ℚ g).comp
        (coords X n).toLinearMap)
    have hF : ∀ ij, F (simplexChain X n (faceX ij))=simplexChain Y n (faceY ij) := by
      intro ij
      change (simplexCoproductIso Y n).toLinearEquiv
        (Finsupp.mapDomain g ((simplexCoproductIso X n).toLinearEquiv.symm
          ((simplexCoproductIso X n).toLinearEquiv (Finsupp.single (faceX ij) 1)))) = _
      rw [LinearEquiv.symm_apply_apply,Finsupp.mapDomain_single]
      exact congrArg (fun z=>simplexChain Y n z) (congrFun hg ij).symm
    have hz := congrArg F hclosed
    simp only [bank,map_sum,map_smul,actual_boundary_basis] at hz ⊢
    rw [map_zero] at hz
    simp_rw [face_push] at hz
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    exact (hF (i,j)).symm

/- The existing actual singular prism realizes equality of the two
endpoint banks by a literal incoming boundary, not just a formal read. -/
set_option backward.isDefEq.respectTransparency false in
theorem paired_bank_prism (n:ℕ) (s:I→Simplex (TopCat.of D) (n+1)) (w:I→ℚ)
    (H:ContinuousMap.Homotopy (first D) (second D))
    (hz:(singularChainsOf (TopCat.of D)).d (n+1) n
      (bank (TopCat.of D) (n+1) s w)=0) :
    ∃ B:(singularChainsOf X).X (n+2),
      (singularChainsOf X).d (n+2) (n+1) B =
      bank X (n+1) (fun i=>pushS (p₁ D) (n+1) (s i)) w -
        bank X (n+1) (fun i=>pushS (p₂ D) (n+1) (s i)) w := by
  let Y:=TopCat.of D
  let z:=bank Y (n+1) s w
  let P:=SphereOddDegree.singularChainHomotopyOfHomotopyModule ℚ (ModuleCat.of ℚ ℚ)
    (f:=p₁ D) (g:=p₂ D) H
  let hlow : (singularChainsOf Y).X n →ₗ[ℚ] (singularChainsOf X).X (n+1) := (P.hom n (n+1)).hom
  let htop : (singularChainsOf Y).X (n+1) →ₗ[ℚ] (singularChainsOf X).X (n+2) := (P.hom (n+1) (n+2)).hom
  have hh:=P.comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at hh
  have he:=congrArg (fun f=>f.hom z) hh
  change push (p₁ D) (n+1) z =
      hlow ((singularChainsOf Y).d (n+1) n z) +
      (singularChainsOf X).d (n+2) (n+1) (htop z) +
      push (p₂ D) (n+1) z at he
  rw [show (singularChainsOf Y).d (n+1) n z=0 from hz,map_zero,zero_add] at he
  refine ⟨htop z,?_⟩
  rw [←bank_push (p₁ D),←bank_push (p₂ D)]
  change _=push (p₁ D) (n+1) z-push (p₂ D) (n+1) z
  rw [he,add_sub_cancel_right]

/-- Pair actual close simplex maps, transfer every old face equality,
and take the same single actual prism on the entire finite bank. -/
theorem actual_bank_homologous (n:ℕ) (f g:I→Simplex X (n+1)) (w:I→ℚ)
    (hclose:∀ i x, (simplexHom X (n+1) (f i) x,simplexHom X (n+1) (g i) x)∈D)
    (H:ContinuousMap.Homotopy (first D) (second D))
    (hfaces:∀ (i j:I) (a b:Fin (n+2)),
      actualFace X n a (f i)=actualFace X n b (f j) →
      actualFace X n a (g i)=actualFace X n b (g j))
    (hf:(singularChainsOf X).d (n+1) n (bank X (n+1) f w)=0) :
    ∃ B:(singularChainsOf X).X (n+2),
      (singularChainsOf X).d (n+2) (n+1) B =
        bank X (n+1) f w-bank X (n+1) g w := by
  let s:I→Simplex (TopCat.of D) (n+1):=fun i=>pairedSimplex D (n+1) (f i) (g i) (hclose i)
  have h₁:∀ i, pushS (p₁ D) (n+1) (s i)=f i:=fun i=>paired_fst D _ _ _ _
  have h₂:∀ i, pushS (p₂ D) (n+1) (s i)=g i:=fun i=>paired_snd D _ _ _ _
  have hp:(singularChainsOf (TopCat.of D)).d (n+1) n (bank (TopCat.of D) (n+1) s w)=0:=by
    apply paired_bank_closed D n s w
    · intro i j a b h
      rw [←face_push,←face_push,h₁,h₁] at h
      rw [←face_push,←face_push,h₂,h₂]
      exact hfaces i j a b h
    · simp_rw [h₁]
      exact hf
  obtain ⟨B,hB⟩:=paired_bank_prism D n s w H hp
  simp_rw [h₁,h₂] at hB
  exact ⟨B,hB⟩

end Chains

#print axioms chordHomotopy
#print axioms uniform_chord_near
#print axioms paired_bank_closed
#print axioms paired_bank_prism
#print axioms actual_bank_homologous
end GSTNativeUniformFacePrism
