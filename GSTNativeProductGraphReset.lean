import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Data.Fin.Embedding

/-! Actual coordinate-reset/copy worlds as iterated scheme pullbacks over a
fixed base. These are morphisms of the original product, not isolated
prime packet selectors. The coordinate-face comparison is intrinsic to
the product geometry. No Hodge data enter here. -/
noncomputable section
namespace GSTNativeProductGraphReset
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

structure OverWorld (B : Scheme) where
  carrier : Scheme
  baseMap : carrier ⟶ B

variable {B Y : Scheme} (σ : Y ⟶ B)

@[reducible] def world : ℕ → OverWorld B
  | 0 => ⟨B, 𝟙 B⟩
  | n+1 => ⟨pullback (world n).baseMap σ,
      pullback.fst (world n).baseMap σ ≫ (world n).baseMap⟩

def coord : (n : ℕ) → Fin n → ((world σ n).carrier ⟶ Y)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases
      (pullback.snd (world σ n).baseMap σ)
      (fun j => pullback.fst (world σ n).baseMap σ ≫ coord n j) i

@[simp] theorem coord_zero (n : ℕ) :
    coord σ (n+1) 0 = pullback.snd (world σ n).baseMap σ := rfl

@[simp] theorem coord_succ (n : ℕ) (i : Fin n) :
    coord σ (n+1) i.succ = pullback.fst (world σ n).baseMap σ ≫ coord σ n i := rfl

@[reassoc] theorem coord_over (n : ℕ) (i : Fin n) :
    coord σ n i ≫ σ = (world σ n).baseMap := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [coord_zero]
        exact pullback.condition.symm
      · rw [coord_succ, Category.assoc, ih]

/-- Actual finite-product assembly, returning a morphism together with
its proved equality to the original base map. -/
def assembleOver {Z : Scheme} (h : Z ⟶ B) :
    (n : ℕ) → (a : Fin n → (Z ⟶ Y)) → (∀ i, a i ≫ σ = h) →
      {f : Z ⟶ (world σ n).carrier // f ≫ (world σ n).baseMap = h}
  | 0, _, _ => ⟨h, by simp [world]⟩
  | n+1, a, ha =>
      let t := assembleOver h n (fun i => a i.succ) (fun i => ha i.succ)
      ⟨pullback.lift t.1 (a 0) (t.2.trans (ha 0).symm), by
        change (pullback.lift t.1 (a 0) (t.2.trans (ha 0).symm) ≫
          pullback.fst (world σ n).baseMap σ) ≫ (world σ n).baseMap = h
        rw [pullback.lift_fst]
        exact t.2⟩

abbrev assemble {Z : Scheme} (h : Z ⟶ B) (n : ℕ)
    (a : Fin n → (Z ⟶ Y)) (ha : ∀ i, a i ≫ σ = h) :
    Z ⟶ (world σ n).carrier := (assembleOver σ h n a ha).1

@[reassoc] theorem assemble_over {Z : Scheme} (h : Z ⟶ B) (n : ℕ)
    (a : Fin n → (Z ⟶ Y)) (ha : ∀ i, a i ≫ σ = h) :
    assemble σ h n a ha ≫ (world σ n).baseMap = h :=
  (assembleOver σ h n a ha).2

@[reassoc] theorem assemble_coord {Z : Scheme} (h : Z ⟶ B) (n : ℕ)
    (a : Fin n → (Z ⟶ Y)) (ha : ∀ i, a i ≫ σ = h) (i : Fin n) :
    assemble σ h n a ha ≫ coord σ n i = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [coord_zero]
        exact pullback.lift_snd _ _ _
      · rw [coord_succ, ← Category.assoc]
        change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ coord σ n j = _
        rw [pullback.lift_fst]
        exact ih _ _ j

theorem world_hom_ext {Z : Scheme} (n : ℕ)
    (f g : Z ⟶ (world σ n).carrier)
    (hb : f ≫ (world σ n).baseMap = g ≫ (world σ n).baseMap)
    (hc : ∀ i, f ≫ coord σ n i = g ≫ coord σ n i) : f = g := by
  induction n with
  | zero => change f ≫ 𝟙 B = g ≫ 𝟙 B at hb; simpa only [Category.comp_id] using hb
  | succ n ih =>
      apply pullback.hom_ext
      · apply ih
        · rw [Category.assoc, Category.assoc]; exact hb
        · intro i
          rw [Category.assoc, Category.assoc]; exact hc i.succ
      · exact hc 0

variable (c : B ⟶ Y) (hc : c ≫ σ = 𝟙 B)

/-- Every output coordinate either copies a genuine input coordinate or
resets it to the same genuine base section. -/
def copyCoord {r n : ℕ} (a : Fin n → Option (Fin r)) (j : Fin n) :
    (world σ r).carrier ⟶ Y :=
  match a j with
  | none => (world σ r).baseMap ≫ c
  | some i => coord σ r i

include hc in
theorem copyCoord_over {r n : ℕ} (a : Fin n → Option (Fin r)) (j : Fin n) :
    copyCoord σ c a j ≫ σ = (world σ r).baseMap := by
  unfold copyCoord
  split
  · rw [Category.assoc, hc, Category.comp_id]
  · exact coord_over σ r _

def copyMap {r n : ℕ} (a : Fin n → Option (Fin r)) :
    (world σ r).carrier ⟶ (world σ n).carrier :=
  assemble σ (world σ r).baseMap n (copyCoord σ c a) (copyCoord_over σ c hc a)

@[reassoc] theorem copyMap_over {r n : ℕ} (a : Fin n → Option (Fin r)) :
    copyMap σ c hc a ≫ (world σ n).baseMap = (world σ r).baseMap :=
  assemble_over σ _ _ _ _

@[reassoc] theorem copyMap_coord {r n : ℕ} (a : Fin n → Option (Fin r)) (j : Fin n) :
    copyMap σ c hc a ≫ coord σ n j = copyCoord σ c a j :=
  assemble_coord σ _ _ _ _ _

/-- The reset/copy word composition is an actual equality of original
scheme morphisms, not an equality of finite address simulations. -/
theorem copyMap_comp {r n m : ℕ}
    (a : Fin n → Option (Fin r)) (b : Fin m → Option (Fin n)) :
    copyMap σ c hc a ≫ copyMap σ c hc b =
      copyMap σ c hc (fun j => (b j).bind a) := by
  apply world_hom_ext σ m
  · simp only [Category.assoc, copyMap_over]
  · intro j
    rw [Category.assoc, copyMap_coord, copyMap_coord]
    unfold copyCoord
    cases hb : b j with
    | none => simp only [hb, Option.bind]; rw [← Category.assoc, copyMap_over]
    | some i => simp only [hb, Option.bind]
                exact copyMap_coord σ c hc a i

theorem copyMap_id (n : ℕ) :
    copyMap σ c hc (fun j : Fin n => some j) = 𝟙 (world σ n).carrier := by
  apply world_hom_ext σ n
  · simp only [copyMap_over, Category.id_comp]
  · intro i
    simp [copyMap_coord, copyCoord]

/-- Genuine coordinate projection to r selected distinct coordinates. -/
def selectMap {r n : ℕ} (s : Fin r ↪ Fin n) :
    (world σ n).carrier ⟶ (world σ r).carrier :=
  copyMap σ c hc (fun i => some (s i))

/-- Genuine coordinate face (all complementary coordinates fixed at c). -/
def faceMap {r n : ℕ} (s : Fin r ↪ Fin n) :
    (world σ r).carrier ⟶ (world σ n).carrier :=
  copyMap σ c hc (fun j => if h : ∃ i, s i = j then some (Classical.choose h) else none)

theorem face_assignment {r n : ℕ} (s : Fin r ↪ Fin n) (i : Fin r) :
    (if h : ∃ k, s k = s i then some (Classical.choose h) else none) = some i := by
  rw [dif_pos ⟨i,rfl⟩]
  congr
  exact s.injective (Classical.choose_spec (show ∃ k, s k = s i from ⟨i,rfl⟩))

/-- The actual face is a section of the true coordinate projection. -/
theorem face_select {r n : ℕ} (s : Fin r ↪ Fin n) :
    faceMap σ c hc s ≫ selectMap σ c hc s = 𝟙 (world σ r).carrier := by
  unfold faceMap selectMap
  rw [copyMap_comp]
  convert copyMap_id σ c hc r using 2
  funext i
  simp [Option.bind, face_assignment]

/-- Global reset projection from one coordinate face to another (full
left support on the original product). -/
def faceReset {r n : ℕ} (s t : Fin r ↪ Fin n) :
    (world σ n).carrier ⟶ (world σ n).carrier :=
  selectMap σ c hc s ≫ faceMap σ c hc t

theorem faceReset_over {r n : ℕ} (s t : Fin r ↪ Fin n) :
    faceReset σ c hc s t ≫ (world σ n).baseMap = (world σ n).baseMap := by
  simp only [faceReset, selectMap, faceMap, Category.assoc, copyMap_over]

/-- The selected coordinate face is mapped isomorphically onto the target
coordinate face under the original-product reset. -/
theorem faceReset_selected {r n : ℕ} (s t : Fin r ↪ Fin n) :
    faceMap σ c hc s ≫ faceReset σ c hc s t = faceMap σ c hc t := by
  rw [faceReset, ← Category.assoc, face_select, Category.id_comp]

/-- On a different face the middle selection is exactly the partial
coordinate overlap. Any missing selected coordinate is reset to c. -/
theorem faceReset_overlap {r n : ℕ} (s t b : Fin r ↪ Fin n) :
    faceMap σ c hc b ≫ faceReset σ c hc s t =
      copyMap σ c hc (fun i => if h : ∃ k, b k = s i then
        some (Classical.choose h) else none) ≫ faceMap σ c hc t := by
  rw [faceReset, ← Category.assoc]
  unfold faceMap selectMap
  rw [copyMap_comp]
  rfl

/-- A partial copy word with one absent coordinate factors through an
actual product with one fewer factor. No dimension conclusion is put into
this categorical equality. -/
theorem copyMap_factors_reset {r n : ℕ} (a : Fin (n+1) → Option (Fin r))
    (j : Fin (n+1)) (hj : a j = none) :
    copyMap σ c hc a =
      copyMap σ c hc (fun i => a (j.succAbove i)) ≫ faceMap σ c hc j.succAboveEmb := by
  unfold faceMap
  rw [copyMap_comp]
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    have hn : ¬ ∃ i, j.succAboveEmb i = j :=
      fun ⟨i,hi⟩ => Fin.succAbove_ne j i hi
    simp [hn, hj, Option.bind]
  · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hk
    rw [← hi, ← Fin.coe_succAboveEmb]
    rw [face_assignment]
    rfl

/-- Distinct coordinate subsets of the same size have a missing selected
coordinate (not merely a different ordering of the same face). -/
theorem distinct_range_has_missing {r n : ℕ} (s b : Fin r ↪ Fin n)
    (h : Set.range s ≠ Set.range b) :
    ∃ i, ¬ ∃ k, b k = s i := by
  by_contra hn
  push Not at hn
  choose f hf using hn
  have hfinj : Function.Injective f := by
    intro i j hij
    apply s.injective
    rw [← hf i, ← hf j, hij]
  have hfsurj : Function.Surjective f := Finite.surjective_of_injective hfinj
  apply h
  ext k
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨f i,hf i⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hfsurj i
    refine ⟨j,?_⟩
    rw [← hf j, hj]

/-- The restriction of a global face reset to any distinct equal-size
coordinate face factors through a genuinely smaller product.
This is the exact geometric wrong-grade mechanism. -/
theorem faceReset_different_factor {r n : ℕ} (s t b : Fin (r+1) ↪ Fin n)
    (h : Set.range s ≠ Set.range b) :
    ∃ (j : Fin (r+1)) (R : (world σ (r+1)).carrier ⟶ (world σ r).carrier),
      faceMap σ c hc b ≫ faceReset σ c hc s t =
        R ≫ faceMap σ c hc j.succAboveEmb ≫ faceMap σ c hc t := by
  obtain ⟨j,hj⟩ := distinct_range_has_missing s b h
  let a : Fin (r+1) → Option (Fin (r+1)) := fun i =>
    if h : ∃ k, b k = s i then some (Classical.choose h) else none
  have haj : a j = none := dif_neg hj
  refine ⟨j,copyMap σ c hc (fun i => a (j.succAbove i)),?_⟩
  rw [faceReset_overlap, show copyMap σ c hc
    (fun i => if h : ∃ k, b k = s i then some (Classical.choose h) else none) =
    copyMap σ c hc (fun i => a (j.succAbove i)) ≫ faceMap σ c hc j.succAboveEmb from
      copyMap_factors_reset σ c hc a j haj, Category.assoc]

/-- The base map of the entire actual product is separated. -/
theorem world_base_separated [IsSeparated σ] (n : ℕ) : IsSeparated (world σ n).baseMap := by
  induction n with
  | zero => change IsSeparated (𝟙 B); infer_instance
  | succ n ih =>
      letI : IsSeparated (world σ n).baseMap := ih
      change IsSeparated (pullback.fst (world σ n).baseMap σ ≫ (world σ n).baseMap)
      infer_instance

/-- Every actual coordinate face is a closed embedding, by its section
property and separatedness of the genuine projection. -/
theorem faceMap_closed [IsSeparated σ] {r n : ℕ} (s : Fin r ↪ Fin n) :
    IsClosedImmersion (faceMap σ c hc s) := by
  haveI : IsSeparated (selectMap σ c hc s ≫ (world σ r).baseMap) := by
    unfold selectMap
    rw [copyMap_over]
    exact world_base_separated σ n
  haveI : IsSeparated (selectMap σ c hc s) := IsSeparated.of_comp _ (world σ r).baseMap
  haveI : IsClosedImmersion (faceMap σ c hc s ≫ selectMap σ c hc s) := by
    rw [face_select]
    infer_instance
  exact IsClosedImmersion.of_comp _ (selectMap σ c hc s)

/-- Actual graph of the global reset inside the original self-product.
Left projection equals identity, so this is not a sparse-support selector. -/
def resetGraph {r n : ℕ} (s t : Fin r ↪ Fin n) :
    (world σ n).carrier ⟶ pullback (world σ n).baseMap (world σ n).baseMap :=
  pullback.lift (𝟙 _) (faceReset σ c hc s t) (by rw [Category.id_comp,faceReset_over])

@[simp, reassoc] theorem resetGraph_left {r n : ℕ} (s t : Fin r ↪ Fin n) :
    resetGraph σ c hc s t ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

@[simp, reassoc] theorem resetGraph_right {r n : ℕ} (s t : Fin r ↪ Fin n) :
    resetGraph σ c hc s t ≫ pullback.snd _ _ = faceReset σ c hc s t :=
  pullback.lift_snd _ _ _

theorem resetGraph_closed [IsSeparated σ] {r n : ℕ} (s t : Fin r ↪ Fin n) :
    IsClosedImmersion (resetGraph σ c hc s t) := by
  letI : IsSeparated (world σ n).baseMap := world_base_separated σ n
  haveI : IsClosedImmersion (resetGraph σ c hc s t ≫ pullback.fst _ _) := by
    rw [resetGraph_left]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst _ _)

theorem resetGraph_left_finite {r n : ℕ} (s t : Fin r ↪ Fin n)
    (x : (world σ n).carrier) :
    ({z : (world σ n).carrier | (resetGraph σ c hc s t ≫ pullback.fst _ _) z = x} :
      Set (world σ n).carrier).Finite := by
  rw [resetGraph_left]
  convert Set.finite_singleton x using 1
  ext z
  change z = x ↔ z = x
  rfl

#print axioms copyMap_factors_reset
#print axioms faceReset_different_factor
#print axioms faceMap_closed
#print axioms resetGraph_closed
#print axioms resetGraph_left_finite
#print axioms copyMap_comp
#print axioms face_select
#print axioms faceReset_selected
#print axioms faceReset_overlap
end GSTNativeProductGraphReset
