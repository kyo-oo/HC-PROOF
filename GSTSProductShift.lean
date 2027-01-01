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

/-! ## Independent control of every axis by genuine graphs -/
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTSConstructionField.QuantaFlux.UniversalRead GSTNativeActualPulseRange
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G

def takeCoord (i : Fin (n+1)) : V.X ⟶ Y := e.hom ≫ coord σ (n+1) i

/-- Read coordinate i and put it in slot j. Reset every other coordinate. -/
def route (i j : Fin (n+1)) : ComplexSchemeEndomorphism V where
  hom := takeCoord σ n V e i ≫ along σ c hc n V e j.val
  over_base := by
    unfold takeCoord along
    rw [← baseEq,Category.assoc,Category.assoc,Category.assoc,e.inv_hom_id_assoc,
      axis_base,coord_over]

theorem reset_axis (j : ℕ) :
    (σ ≫ c) ≫ axis σ c hc n j = axis σ c hc n (n+1) := by
  apply world_hom_ext σ (n+1)
  · rw [Category.assoc,axis_base,axis_base,Category.assoc,hc,Category.comp_id]
  intro i
  rw [Category.assoc,axis_coord,axis_coord,if_neg (Nat.ne_of_lt i.isLt)]
  split
  · rw [Category.comp_id]
  · rw [Category.assoc,← Category.assoc c σ c,hc,Category.id_comp]

theorem route_hit (i j : Fin (n+1)) :
    along σ c hc n V e i.val ≫ (route σ c hc n V e baseEq i j).hom =
      along σ c hc n V e j.val := by
  change along σ c hc n V e i.val ≫ (e.hom ≫ coord σ (n+1) i) ≫ along σ c hc n V e j.val = _
  rw [← Category.assoc,section_on_X σ c hc n V e i.val (Nat.le_of_lt_succ i.isLt),
    Category.id_comp]

theorem route_miss (i j k : Fin (n+1)) (h : k ≠ i) :
    along σ c hc n V e k.val ≫ (route σ c hc n V e baseEq i j).hom =
      along σ c hc n V e (n+1) := by
  have ne : i.val ≠ k.val := fun he => h (Fin.ext he.symm)
  change (axis σ c hc n k.val ≫ e.inv) ≫ (e.hom ≫ coord σ (n+1) i) ≫
    axis σ c hc n j.val ≫ e.inv = _
  rw [Category.assoc,Category.assoc,e.inv_hom_id_assoc,← Category.assoc,
    axis_coord,if_neg ne,← Category.assoc,reset_axis]
  rfl

variable (s : Y) (grade : ∀ j ≤ n, Order.coheight (along σ c hc n V e j s) = p)
  (drop : Order.coheight (along σ c hc n V e (n+1) s) ≠ p)

def axisPoint (i : Fin (n+1)) : CodimensionPoint V.X p :=
  ⟨along σ c hc n V e i.val s,grade i.val (Nat.le_of_lt_succ i.isLt)⟩

def axisCycle (i : Fin (n+1)) : codimensionCycles V.X p :=
  codimensionPointCycle V.X p (axisPoint σ c hc n V e p s grade i)

def axisLetter (i j : Fin (n+1)) : RealizedFiniteClosedCorrespondence V H p :=
  canonicalGraphLetter inp V (route σ c hc n V e baseEq i j) p

local notation "z" => axisCycle σ c hc n V e p s grade
local notation "L" => axisLetter σ c hc n V e baseEq inp p
local notation "E" => RationalSingularCohomology (HodgeBigradedBettiData.analytification H) (2*p)

include drop in
theorem unit_action (i j k : Fin (n+1)) :
    (L i j).cohomologyOperator ((H).cycleClass p (z k)) =
      if k = i then (H).cycleClass p (z j) else 0 := by
  let f := route σ c hc n V e baseEq i j
  let a := axisPoint σ c hc n V e p s grade
  by_cases same : k = i
  · subst k
    rw [if_pos rfl]
    have image : f.hom (a i).val = (a j).val := by
      change (along σ c hc n V e i.val ≫ (route σ c hc n V e baseEq i j).hom) s = _
      rw [route_hit]
      rfl
    have back : (along σ c hc n V e i.val ≫ f.hom) ≫
        (e.hom ≫ coord σ (n+1) j) = 𝟙 Y := by
      unfold f
      rw [route_hit]
      exact section_on_X σ c hc n V e j.val (Nat.le_of_lt_succ j.isLt)
    have wt : pointResidueWeight f.hom (a i).val = 1 :=
      split_weight _ _ _ back s
    have step := atom_step inp V p f (a i) (a j) image
    rw [wt,one_smul] at step
    exact step
  · rw [if_neg same]
    apply atom_exit inp V p f (a k)
    change Order.coheight ((along σ c hc n V e k.val ≫
      (route σ c hc n V e baseEq i j).hom) s) ≠ p
    rw [route_miss σ c hc n V e baseEq i j k same]
    exact drop

#print axioms unit_action

variable (j₀ : Fin (n+1))
  (live : (canonicalGenuineFamilyOf inp V).cycleClass p
    (axisCycle σ c hc n V e p s grade j₀) ≠ 0)

include baseEq grade drop j₀ live in
theorem axes_independent :
    LinearIndependent ℚ (fun i : Fin (n+1) => (H).cycleClass p (z i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h := congrArg (L i j₀).cohomologyOperator ha
  rw [map_sum,map_zero] at h
  simp only [map_smul,unit_action σ c hc n V e baseEq inp p s grade drop] at h
  have one : a i • (H).cycleClass p (z j₀) = 0 := by
    rw [Finset.sum_eq_single i] at h
    · simpa only [if_true] using h
    · intro j _ ne
      simp [ne]
    · simp
  exact (smul_eq_zero.mp one).resolve_right live

include baseEq grade drop j₀ live in
theorem axes_span [FiniteDimensional ℚ (U)] (bound : Module.finrank ℚ (U) ≤ n+1) :
    Submodule.span ℚ (Set.range (fun i => (H).cycleClass p (z i))) = U := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact canonical_algebraic_is_hodge inp V p _
  · have size := finrank_span_eq_card
      (axes_independent σ c hc n V e baseEq inp p s grade drop j₀ live)
    rw [size,Fintype.card_fin]
    exact bound

include baseEq grade drop j₀ live in
/-- Independent axis routing compiles any Hodge-preserving map on the
native range. The word is a finite sum of actual signed correspondences. -/
theorem compile_axes [FiniteDimensional ℚ (U)] (bound : Module.finrank ℚ (U) ≤ n+1)
    (T : Module.End ℚ E) (preserve : ∀ y ∈ U, T y ∈ U) :
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ a : codimensionCycles V.X p,
        (realizedWordPair W).cohomologyOperator ((H).cycleClass p a) =
          T ((H).cycleClass p a) := by
  have full := axes_span σ c hc n V e baseEq inp p s grade drop j₀ live bound
  let D := responses H p (z)
  have place (i : Fin (n+1)) : (U) ≤ D.comap (slot H p i) := by
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change slot H p i ((H).cycleClass p (z j)) ∈ D
    refine ⟨[(1,L i j)],?_⟩
    change readout H p (z) ((1 : ℚ) • (L i j).cohomologyOperator + 0) = _
    rw [one_smul,add_zero]
    funext k
    exact unit_action σ c hc n V e baseEq inp p s grade drop i j k
  let w := readout H p (z) T
  have eq : (∑ i : Fin (n+1), slot H p i (w i)) = w := by
    funext j
    simp [Finset.sum_apply,slot]
  have mem : w ∈ D := by
    rw [← eq]
    apply Submodule.sum_mem
    intro i _
    exact place i (preserve _ (canonical_algebraic_is_hodge inp V p (z i)))
  obtain ⟨W,hW⟩ := mem
  have bank : Bank H p (z) := by
    constructor
    · intro i
      exact ⟨genuine_atom_mem V p _,Or.inr ⟨axisPoint σ c hc n V e p s grade i,Or.inl rfl⟩⟩
    · intro P hp
      apply le_trans (native_le inp V p)
      rw [← full]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hp i
  exact ⟨W,all_cycles H p (z) bank _ T hW⟩

include baseEq grade drop j₀ live in
/-- All reads, all output cycles, all native inputs. The scalar read is
chosen before the word and needs no separate geometric realization. -/
theorem every_read [FiniteDimensional ℚ (U)] (bound : Module.finrank ℚ (U) ≤ n+1)
    (r : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p) :
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ a : codimensionCycles V.X p,
        (realizedWordPair W).cohomologyOperator ((H).cycleClass p a) =
          r ((H).cycleClass p a) • (H).cycleClass p b := by
  exact compile_axes σ c hc n V e baseEq inp p s grade drop j₀ live bound
    (r.smulRight ((H).cycleClass p b))
    (fun y _ => Submodule.smul_mem _ (r y) (canonical_algebraic_is_hodge inp V p b))

#print axioms axes_independent
#print axioms axes_span
#print axioms compile_axes
#print axioms every_read

include baseEq grade drop j₀ live in
/-- The cyclic seed and the return requested for each pair (B,b) follow
from any one nonzero axis class, whichever axis it is. -/
theorem orbit_and_return [FiniteDimensional ℚ (U)] (bound : Module.finrank ℚ (U) ≤ n+1) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.word = [(1,canonicalGraphLetter inp V (onX σ c hc n V e baseEq) p)] ∧
      C.seedCycle = z 0 ∧ C.IsKrylovCyclic) ∧
    ∀ B b : codimensionCycles V.X p, (H).cycleClass p B ≠ 0 →
      ∃ (r : E →ₗ[ℚ] ℚ) (W : RealizedCorrespondenceWord V H p),
        r ((H).cycleClass p B) = 1 ∧
        ∀ a : codimensionCycles V.X p,
          (realizedWordPair W).cohomologyOperator ((H).cycleClass p a) =
            r ((H).cycleClass p a) • (H).cycleClass p b := by
  constructor
  · have terminal : (H).cycleClass p (z (Fin.last n)) ≠ 0 := by
      intro dead
      have h := unit_action σ c hc n V e baseEq inp p s grade drop (Fin.last n) j₀ (Fin.last n)
      rw [if_pos rfl,dead,map_zero] at h
      exact live h.symm
    exact product_orbit σ c hc n V e baseEq inp p bound s grade drop terminal
  · intro B b hB
    obtain ⟨q,_,hit⟩ :=
      GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule
        (⊥ : Submodule ℚ E) ((H).cycleClass p B) (fun h => hB ((Submodule.mem_bot ℚ).mp h))
    let r := (q ((H).cycleClass p B))⁻¹ • q
    obtain ⟨W,eq⟩ := every_read σ c hc n V e baseEq inp p s grade drop j₀ live bound r b
    exact ⟨r,W,inv_mul_cancel₀ hit,eq⟩

#print axioms orbit_and_return

/-! ## Projection without a dimension bound -/
open GSTNativeCoherentIdealPulse GSTSConstructionField.QuantaFlux.Native

variable (generic : ∀ y : Y, s ⤳ y)

include generic in
theorem route_point (i j : Fin (n+1)) (x : CodimensionPoint V.X p) :
    (L i j).cohomologyOperator ((H).cycleClass p (codimensionPointCycle V.X p x)) ∈
      Submodule.span ℚ {(H).cycleClass p (z j)} := by
  let f := route σ c hc n V e baseEq i j
  by_cases stay : Order.coheight (f.hom x.val) = p
  · have image : f.hom x.val = (axisPoint σ c hc n V e p s grade j).val := by
      apply eq_of_same_grade_mem_closure V.X p _ _ (grade j.val (Nat.le_of_lt_succ j.isLt)) stay
      exact specializes_iff_mem_closure.mp
        ((generic (takeCoord σ n V e i x.val)).map (along σ c hc n V e j.val).continuous)
    exact Submodule.mem_span_singleton.mpr ⟨pointResidueWeight f.hom x.val,
      (atom_step inp V p f x _ image).symm⟩
  · have kill := atom_exit inp V p f x stay
    change (canonicalGraphLetter inp V f p).cohomologyOperator _ ∈ _
    rw [kill]
    exact Submodule.zero_mem _

include generic in
theorem route_range (i j : Fin (n+1)) (a : codimensionCycles V.X p) :
    (L i j).cohomologyOperator ((H).cycleClass p a) ∈
      Submodule.span ℚ {(H).cycleClass p (z j)} := by
  let P := (Submodule.span ℚ {(H).cycleClass p (z j)}).comap (L i j).cohomologyOperator
  have sub : LinearMap.range ((H).cycleClass p) ≤ P :=
    atoms_cover V p ((H).cycleClass p) P
      (route_point σ c hc n V e baseEq inp p s grade generic i j)
  exact sub ⟨a,rfl⟩

def axisSpace : Submodule ℚ E :=
  Submodule.span ℚ (Set.range (fun i => (H).cycleClass p (z i)))

def diagonal : Module.End ℚ E :=
  ∑ i : Fin (n+1), (L i i).cohomologyOperator

theorem diagonal_word :
    ∃ W : RealizedCorrespondenceWord V H p,
      (realizedWordPair W).cohomologyOperator = diagonal σ c hc n V e baseEq inp p := by
  let A := fun i : Fin (n+1) => (L i i).cohomologyOperator
  suffices ∀ I : Finset (Fin (n+1)), ∃ W : RealizedCorrespondenceWord V H p,
      (realizedWordPair W).cohomologyOperator = ∑ i ∈ I, A i from this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨[],?_⟩
    rw [Finset.sum_empty]
    rfl
  | @insert i I hi ih =>
    obtain ⟨W,hW⟩ := ih
    refine ⟨(1,L i i) :: W,?_⟩
    change (1 : ℚ) • A i + (realizedWordPair W).cohomologyOperator = _
    rw [one_smul,hW,Finset.sum_insert hi]

include drop in
theorem diagonal_axis (i : Fin (n+1)) :
    diagonal σ c hc n V e baseEq inp p ((H).cycleClass p (z i)) =
      (H).cycleClass p (z i) := by
  unfold diagonal
  rw [LinearMap.sum_apply]
  simp only [unit_action σ c hc n V e baseEq inp p s grade drop]
  simp

include baseEq drop generic in
/-- The fixed word is a projection on the entire native image, with
range exactly the axis span. No Hodge dimension or live axis is needed. -/
theorem native_projection :
    ∃ W : RealizedCorrespondenceWord V H p,
      let A := (realizedWordPair W).cohomologyOperator
      let P := axisSpace σ c hc n V e inp p s grade
      (∀ y ∈ P, A y = y) ∧
      ∀ a : codimensionCycles V.X p,
        A ((H).cycleClass p a) ∈ P ∧
        A ((H).cycleClass p a - A ((H).cycleClass p a)) = 0 := by
  obtain ⟨W,hW⟩ := diagonal_word σ c hc n V e baseEq inp p
  refine ⟨W,?_⟩
  let A := (realizedWordPair W).cohomologyOperator
  let P := axisSpace σ c hc n V e inp p s grade
  have fixed : ∀ y ∈ P, A y = y := by
    have sub : P ≤ LinearMap.ker (A - LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      change A ((H).cycleClass p (z i)) - (H).cycleClass p (z i) = 0
      apply sub_eq_zero.mpr
      unfold A
      rw [hW]
      exact diagonal_axis σ c hc n V e baseEq inp p s grade drop i
    intro y hy
    have eq := LinearMap.mem_ker.mp (sub hy)
    rw [LinearMap.sub_apply,LinearMap.id_apply] at eq
    exact sub_eq_zero.mp eq
  refine ⟨fixed,?_⟩
  intro a
  have lands : A ((H).cycleClass p a) ∈ P := by
    unfold A
    rw [hW]
    unfold diagonal
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (route_range σ c hc n V e baseEq inp p s grade generic i i a)
    rw [← hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  exact ⟨lands, (map_sub A _ _).trans (sub_eq_zero.mpr (fixed _ lands).symm)⟩

#print axioms route_range
#print axioms native_projection
end GSTSConstructionField.QuantaFlux.ProductShift
