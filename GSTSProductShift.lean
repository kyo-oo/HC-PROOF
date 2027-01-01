import GSTSNativeReturn
import GSTNativeProductGraphReset

/-!
A single copy/reset graph on the original pointed product. Its supporting
faces, all successive transitions and every right residue coefficient
are constructed here.
-/
noncomputable section
namespace GSTSConstructionField.QuantaFlux.ProductShift
open AlgebraicGeometry CategoryTheory GSTProjectiveOverC
open GSTNativeProductGraphReset GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeFiberedCosmology GSTCanonicalGenuineFamily
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTSConstructionField.QuantaFlux.Return
set_option maxHeartbeats 8000000

variable {Y : Scheme} (σ : Y ⟶ complexBase) (c : complexBase ⟶ Y)
  (hc : c ≫ σ = 𝟙 complexBase) (n : ℕ)

/-- Index n+1 and every larger index give the constant face. -/
def axis (j : ℕ) : Y ⟶ (world σ (n+1)).carrier :=
  assemble σ σ (n+1) (fun i => if i.val = j then 𝟙 Y else σ ≫ c)
    (by
      intro i
      split
      · exact Category.id_comp _
      · rw [Category.assoc,hc,Category.comp_id])

theorem axis_coord (j : ℕ) (i : Fin (n+1)) :
    axis σ c hc n j ≫ coord σ (n+1) i =
      if i.val = j then 𝟙 Y else σ ≫ c :=
  assemble_coord σ _ _ _ _ _

theorem axis_base (j : ℕ) :
    axis σ c hc n j ≫ (world σ (n+1)).baseMap = σ :=
  assemble_over σ _ _ _ _

def sourceIndex : Fin (n+1) → Option (Fin (n+1)) :=
  Fin.cases none (fun i : Fin n => some i.castSucc)

/-- (z₀, …, zₙ) is sent to (c,z₀, …, zₙ₋₁). -/
def shift : (world σ (n+1)).carrier ⟶ (world σ (n+1)).carrier :=
  copyMap σ c hc (sourceIndex n)

theorem next_axis (j : ℕ) :
    axis σ c hc n j ≫ shift σ c hc n = axis σ c hc n (j+1) := by
  unfold shift
  apply world_hom_ext σ (n+1)
  · rw [Category.assoc,copyMap_over,axis_base,axis_base]
  · intro i
    rw [Category.assoc,copyMap_coord,axis_coord]
    refine Fin.cases ?_ (fun k => ?_) i
    · change axis σ c hc n j ≫ (world σ (n+1)).baseMap ≫ c = _
      rw [← Category.assoc,axis_base]
      simp
    · change axis σ c hc n j ≫ coord σ (n+1) k.castSucc = _
      rw [axis_coord]
      simp

variable (V : SmoothProjectiveComplexScheme)
  (e : V.X ≅ (world σ (n+1)).carrier)
  (baseEq : e.hom ≫ (world σ (n+1)).baseMap = V.structureMap)

def onX : ComplexSchemeEndomorphism V where
  hom := e.hom ≫ shift σ c hc n ≫ e.inv
  over_base := by
    rw [← baseEq,Category.assoc,Category.assoc,e.inv_hom_id_assoc]
    unfold shift
    rw [copyMap_over]

def along (j : ℕ) : Y ⟶ V.X := axis σ c hc n j ≫ e.inv

theorem next_on_X (j : ℕ) :
    along σ c hc n V e j ≫ (onX σ c hc n V e baseEq).hom =
      along σ c hc n V e (j+1) := by
  change (axis σ c hc n j ≫ e.inv) ≫ e.hom ≫ shift σ c hc n ≫ e.inv = _
  rw [Category.assoc,e.inv_hom_id_assoc,← Category.assoc,next_axis]
  rfl

theorem section_on_X (j : ℕ) (hj : j ≤ n) :
    along σ c hc n V e j ≫ (e.hom ≫ coord σ (n+1) ⟨j,Nat.lt_succ_of_le hj⟩) = 𝟙 Y := by
  unfold along
  rw [Category.assoc,e.inv_hom_id_assoc,axis_coord,if_pos rfl]

/-- Every transport along the live faces has right residue degree one. -/
theorem edge_weight (s : Y) (j : ℕ) (hj : j < n) :
    pointResidueWeight (onX σ c hc n V e baseEq).hom (along σ c hc n V e j s) = 1 := by
  apply split_weight (along σ c hc n V e j) (onX σ c hc n V e baseEq).hom
    (e.hom ≫ coord σ (n+1) ⟨j+1,Nat.lt_succ_of_le hj⟩)
  rw [next_on_X]
  exact section_on_X σ c hc n V e (j+1) hj

variable (inp : ClassicalG0Inputs) (p : ℕ)
local notation "H" => canonicalGenuineFamilyOf inp V
local notation "U" => ClassicalHodgeFiber V H p

/-- The chosen product and a marked point give all the graph data.
Only the grade tests, the final class and a dimension bound are read. -/
theorem product_orbit [FiniteDimensional ℚ (U)] (bound : Module.finrank ℚ (U) ≤ n+1)
    (s : Y)
    (grade : ∀ j ≤ n, Order.coheight (along σ c hc n V e j s) = p)
    (drop : Order.coheight (along σ c hc n V e (n+1) s) ≠ p)
    (live : (H).cycleClass p (codimensionPointCycle V.X p
      ⟨along σ c hc n V e n s,grade n le_rfl⟩) ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.word = [(1,canonicalGraphLetter inp V (onX σ c hc n V e baseEq) p)] ∧
      C.seedCycle = codimensionPointCycle V.X p
        ⟨along σ c hc n V e 0 s,grade 0 (Nat.zero_le n)⟩ ∧ C.IsKrylovCyclic := by
  let f := onX σ c hc n V e baseEq
  let x : ℕ → CodimensionPoint V.X p := fun j =>
    ⟨along σ c hc n V e (min j n) s,grade _ (min_le_right _ _)⟩
  have val (j : ℕ) (hj : j ≤ n) : (x j).val = along σ c hc n V e j s := by
    change along σ c hc n V e (min j n) s = _
    rw [min_eq_left hj]
  have next (j : ℕ) : f.hom (along σ c hc n V e j s) =
      along σ c hc n V e (j+1) s := by
    change (along σ c hc n V e j ≫ (onX σ c hc n V e baseEq).hom) s = _
    rw [next_on_X]
  have step (j : ℕ) (hj : j < n) : f.hom (x j).val = (x (j+1)).val := by
    rw [val j (Nat.le_of_lt hj),val (j+1) hj,next]
  have mass (j : ℕ) (hj : j < n) : pointResidueWeight f.hom (x j).val ≠ 0 := by
    rw [val j (Nat.le_of_lt hj)]
    exact ne_of_eq_of_ne (edge_weight σ c hc n V e baseEq s j hj) one_ne_zero
  have last : (H).cycleClass p (codimensionPointCycle V.X p (x n)) ≠ 0 := by
    rw [show x n = ⟨along σ c hc n V e n s,grade n le_rfl⟩ from Subtype.ext (val n le_rfl)]
    exact live
  have out : Order.coheight (f.hom (x n).val) ≠ p := by
    rw [val n le_rfl,next]
    exact drop
  obtain ⟨C,word,seed,cyc⟩ := graph_exit inp V p f n bound x step mass last out
  refine ⟨C,word,?_,cyc⟩
  rw [seed]
  exact congrArg (codimensionPointCycle V.X p) (Subtype.ext (val 0 (Nat.zero_le n)))

#print axioms next_axis
#print axioms edge_weight
#print axioms product_orbit
end GSTSConstructionField.QuantaFlux.ProductShift
