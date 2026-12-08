import GSTPersistentDFold
import GSTGraphV2GeneralSpaceRealization
import GSTGraphV2SelfExpandingCosmology
import GSTGeneralSpaceSchemeDimensionObservation
import GSTUniversalHyperplaneAndCMObstruction
import GSTClassicalHodgeActualGeometricIdentityClosure

/-!
# GST D-fold: the owner's actual Graph V2 and changing-dimensional worlds

This extension synchronizes the newly defined permanent-source wave
with the existing seven-axis graph, and gives the typed D-fold operation
between distinct native and Hodge carriers. The source reserve belongs
to the ambient ontology; source realizations belong to each world.
-/

noncomputable section
open scoped BigOperators

namespace GSTPersistentDFoldGraph

open GSTPersistentDFold GSTGeneralSpace
open GSTGraphV2NonEuclidean GSTGraphV2GeneralSpaceRealization
open GSTGraphV2OmniversalCore

universe u v w x a b c e f g

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

namespace GraphWave

variable (P : Program I D A B cl)

/-- The original physical graph's three labels, now retained as the
sector observation on its product with the persistent wave. -/
def sectorOfAxes (a : SevenAxes) : Sector :=
  match a.yPrime with
  | .null => .null
  | .altMinus => .altMinus
  | .gstPlus => .gstPlus

/-- A true overlay on the seven-axis GST graph. The additional source
reserve and wave are independent observations, not new physical axes. -/
def graph (chart : SevenAxes → D) : OmniversalGraph where
  Node := SevenAxes × Program.State I A
  sector := fun x => sectorOfAxes x.1
  Event x y := ForwardEdge x.1 y.1 ∧
    P.nativeStep (chart x.1) x.2 = y.2

def schedule (chart : SevenAxes → D) (R N start L : ℕ) : ℕ → D :=
  fun n => chart ((forwardPath R N start L).node n)

def node (chart : SevenAxes → D) (R N start L : ℕ)
    (state : Program.State I A) (n : ℕ) : (graph P chart).Node :=
  ((forwardPath R N start L).node n,
    P.nativeRun (schedule chart R N start L) state n)

theorem node_edge (chart : SevenAxes → D) (R N start L : ℕ)
    (state : Program.State I A) (n : ℕ) :
    (graph P chart).Event (node P chart R N start L state n)
      (node P chart R N start L state (n+1)) := by
  constructor
  · exact forwardPath_edge_exact R N start L n
  · rfl

theorem reserve_on_graph (chart : SevenAxes → D) (R N start L : ℕ)
    (state : Program.State I A) (n : ℕ) :
    (node P chart R N start L state n).2.1 = state.1 :=
  P.run_permanent (schedule chart R N start L) state n

theorem class_on_graph (chart : SevenAxes → D) (R N start L : ℕ)
    (state : Program.State I A) (n : ℕ) :
    P.classState (node P chart R N start L state n).2 =
      P.bettiRun (schedule chart R N start L) (P.classState state) n :=
  P.run_square (schedule chart R N start L) state n

/-- The whole unbounded finite path stays inside the real Graph V2
edge relation, not just an abstract recurrence. -/
theorem reachable_node (chart : SevenAxes → D) (R N start L : ℕ)
    (state : Program.State I A) (n : ℕ) :
    (graph P chart).Reachable (node P chart R N start L state 0)
      (node P chart R N start L state n) := by
  induction n with
  | zero => exact OmniversalGraph.reachable_refl _ _
  | succ n ih =>
    exact OmniversalGraph.reachable_trans _ ih
      (OmniversalGraph.reachable_of_event _ (node_edge P chart R N start L state n))

end GraphWave

/-! ### Heterogeneous wave crossing, between actual distinct worlds -/

variable {A₀ : Type a} {A₁ : Type b} {B₀ : Type c} {B₁ : Type e}
  [AddCommGroup A₀] [Module ℚ A₀] [AddCommGroup A₁] [Module ℚ A₁]
  [AddCommGroup B₀] [Module ℚ B₀] [AddCommGroup B₁] [Module ℚ B₁]
  {cl₀ : A₀ →ₗ[ℚ] B₀} {cl₁ : A₁ →ₗ[ℚ] B₁}

/-- A D-fold crossing to an emergent chart can change both native and
Betti carrier types. F transports to the new grading, then N folds
there. The source term lands in the new world. -/
structure Crossing (I : Type u) (cl₀ : A₀ →ₗ[ℚ] B₀) (cl₁ : A₁ →ₗ[ℚ] B₁) where
  nativeTransport : A₀ →ₗ[ℚ] A₁
  bettiTransport : B₀ →ₗ[ℚ] B₁
  nativeFold : Module.End ℚ A₁
  bettiFold : Module.End ℚ B₁
  birth : Sigma I →ₗ[ℚ] A₁
  transport_natural : ∀ x, cl₁ (nativeTransport x) = bettiTransport (cl₀ x)
  fold_natural : ∀ x, cl₁ (nativeFold x) = bettiFold (cl₁ x)

namespace Crossing

variable (C : Crossing I cl₀ cl₁)

def nativeStep (s : Program.State I A₀) : Program.State I A₁ :=
  (s.1, C.nativeTransport s.2.2,
    C.nativeFold (C.nativeTransport s.2.2) + C.nativeTransport s.2.1 + C.birth s.1)

def bettiStep (s : Program.State I B₀) : Program.State I B₁ :=
  (s.1, C.bettiTransport s.2.2,
    C.bettiFold (C.bettiTransport s.2.2) + C.bettiTransport s.2.1 + cl₁ (C.birth s.1))

theorem crossing_square (s : Program.State I A₀) :
    ((C.nativeStep s).1, cl₁ (C.nativeStep s).2.1, cl₁ (C.nativeStep s).2.2) =
      C.bettiStep (s.1, cl₀ s.2.1, cl₀ s.2.2) := by
  simp [nativeStep, bettiStep, C.transport_natural, C.fold_natural]

theorem reserve_crosses (s : Program.State I A₀) :
    (C.nativeStep s).1 = s.1 := rfl

theorem extract_crossed_source (s : Program.State I A₀) :
    (C.nativeStep s).2.2 - C.nativeFold (C.nativeTransport s.2.2) -
      C.nativeTransport s.2.1 = C.birth s.1 := by
  change C.nativeFold (C.nativeTransport s.2.2) + C.nativeTransport s.2.1 +
    C.birth s.1 - C.nativeFold (C.nativeTransport s.2.2) -
      C.nativeTransport s.2.1 = C.birth s.1
  abel

end Crossing

/-! ### Permanent nonzero anchor and independent rank-one pulses -/

namespace Anchor

variable (P : Program I D A B cl)

/-- A SINGLE fixed address can supply a nonzero residual through every
chart. Its native class is read directly by the two-memory difference,
even when the total newborn wave vanishes by cancellation. -/
theorem permanent_nonzero_source (i : I)
    (h : ∀ d, cl (P.source d i) ≠ 0)
    (schedule : ℕ → D) (n : ℕ) :
    cl ((P.nativeRun schedule (Finsupp.single i 1, 0, 0) (n+1)).2.2 -
      P.nativeFold (schedule n)
        (P.nativeRun schedule (Finsupp.single i 1, 0, 0) n).2.2 -
      (P.nativeRun schedule (Finsupp.single i 1, 0, 0) n).2.1) ≠ 0 := by
  rw [Program.nativeRun, P.extract_source]
  rw [P.run_permanent]
  simpa [Program.birth, Finsupp.linearCombination_single] using h (schedule n)

/-- Every valid projective weight has the same permanently available
anchor address, realized by that chart's own hyperplane power.
The owner's existing positive-volume law proves nonvanishing. -/
theorem anchor_at_every_admissible_weight
    {K : Type*} {R : K → Type*} [∀ k, MonoidWithZero (R k)]
    (h : (k : K) → R k) (dim p : K → ℕ) (hp : ∀ k, p k ≤ dim k)
    (degree : (k : K) → R k → ℚ)
    (hz : ∀ k, degree k 0 = 0)
    (hpos : ∀ k, 0 < degree k (h k ^ dim k)) :
    ∀ k, h k ^ p k ≠ 0 := by
  intro k
  exact GSTUniversalHyperplaneAndCMObstruction.all_hyperplane_sources_of_top_intersection
    (h k) (dim k) (degree k) (hz k) (hpos k) (p k) (hp k)

end Anchor

namespace GatedPulses

variable [DecidableEq I]

/-- Activate one native address at each stage. Each birth has at most
one-dimensional image, although the terminal recurrence can combine
arbitrarily many different independent letters. I is unrestricted. -/
def program (z : I → A) : Program I I A B cl where
  nativeFold := fun _ => LinearMap.id
  bettiFold := fun _ => LinearMap.id
  source d i := if d = i then z i else 0
  naturality := by intros; rfl

/-- Exact scalar transfer coefficient for the selected address. -/
def weight (schedule : ℕ → I) (i : I) : ℕ → ℚ × ℚ
  | 0 => (0,0)
  | n+1 => ((weight schedule i n).2,
      (weight schedule i n).2 + (weight schedule i n).1 +
        if schedule n = i then 1 else 0)

theorem weight_nonnegative (schedule : ℕ → I) (i : I) (n : ℕ) :
    0 ≤ (weight schedule i n).1 ∧ 0 ≤ (weight schedule i n).2 := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    constructor
    · exact ih.2
    · change 0 ≤ (weight schedule i n).2 + (weight schedule i n).1 +
          (if schedule n = i then 1 else 0 : ℚ)
      split <;> linarith [ih.1, ih.2]

theorem weight_monotone (schedule : ℕ → I) (i : I) :
    Monotone fun n => (weight schedule i n).2 := by
  apply monotone_nat_of_le_succ
  intro n
  change (weight schedule i n).2 ≤ (weight schedule i n).2 +
    (weight schedule i n).1 + (if schedule n = i then 1 else 0 : ℚ)
  have hp := (weight_nonnegative schedule i n).1
  split <;> linarith

/-- Once the address has fired, the identity-memory recurrence retains
a strictly positive coefficient at EVERY later terminal depth. -/
theorem weight_pos_of_hit (schedule : ℕ → I) (i : I) (k n : ℕ)
    (hk : k < n) (hit : schedule k = i) : 0 < (weight schedule i n).2 := by
  have hfirst : 0 < (weight schedule i (k+1)).2 := by
    change 0 < (weight schedule i k).2 + (weight schedule i k).1 +
      (if schedule k = i then 1 else 0 : ℚ)
    rw [if_pos hit]
    have hh := weight_nonnegative schedule i k
    linarith [hh.1, hh.2]
  exact lt_of_lt_of_le hfirst (weight_monotone schedule i (by omega))

theorem response_on_address (z : I → A) (schedule : ℕ → I) (i : I) (n : ℕ) :
    ((program (cl := cl) z).response schedule n).1 (Finsupp.single i 1) =
      (weight schedule i n).1 • z i ∧
    ((program (cl := cl) z).response schedule n).2 (Finsupp.single i 1) =
      (weight schedule i n).2 • z i := by
  induction n with
  | zero => simp [Program.response, weight]
  | succ n ih =>
    constructor
    · exact ih.2
    · change ((program (cl := cl) z).nativeFold (schedule n))
          (((program (cl := cl) z).response schedule n).2 (Finsupp.single i 1)) +
        ((program (cl := cl) z).response schedule n).1 (Finsupp.single i 1) +
        (program (cl := cl) z).birth (schedule n) (Finsupp.single i 1) =
        ((weight schedule i n).2 + (weight schedule i n).1 +
          (if schedule n = i then 1 else 0 : ℚ)) • z i
      rw [ih.1, ih.2]
      by_cases h : schedule n = i <;>
        simp [program, Program.birth, Finsupp.linearCombination_single, add_smul, h]

/-- A selected native source can be reproduced EXACTLY by one permanent
packet at any terminal observation after its pulse, without inverting
a geometric map or asking for a Hodge lift. -/
theorem exact_address_at_terminal (z : I → A) (schedule : ℕ → I)
    (i : I) (k n : ℕ) (hk : k < n) (hit : schedule k = i) :
    ∃ s : Sigma I, ((program (cl := cl) z).response schedule n).2 s = z i := by
  refine ⟨((weight schedule i n).2)⁻¹ • Finsupp.single i 1, ?_⟩
  rw [map_smul, (response_on_address (cl := cl) z schedule i n).2,
    smul_smul, inv_mul_cancel₀ (ne_of_gt (weight_pos_of_hit schedule i k n hk hit)),
    one_smul]

/-- Every finite rational combination of the independently activated
letters is generated by ONE packet at a common terminal depth. -/
theorem exact_finite_pulse_synthesis (z : I → A) (schedule : ℕ → I)
    (n : ℕ) (s : Sigma I)
    (hcover : ∀ i ∈ s.support, ∃ k < n, schedule k = i) :
    ∃ t : Sigma I, ((program (cl := cl) z).response schedule n).2 t =
      Finsupp.linearCombination ℚ z s := by
  classical
  let R := ((program (cl := cl) z).response schedule n).2
  have hs : ∀ i ∈ s.support, z i ∈ LinearMap.range R := by
    intro i hi
    obtain ⟨k, hk, hit⟩ := hcover i hi
    exact exact_address_at_terminal (cl := cl) z schedule i k n hk hit
  have hsum : (∑ i ∈ s.support, s i • z i) ∈ LinearMap.range R := by
    apply Submodule.sum_mem
    intro i hi
    exact (LinearMap.range R).smul_mem _ (hs i hi)
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, R] using hsum

end GatedPulses

/-! The identity fold used by the arbitrary-rank pulse theorem is a
genuine geometric diagonal on the original X, not an invented operator. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTClassicalHodgeActualGeometricIdentityClosure

theorem native_gated_fold_is_actual_diagonal
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    [DecidableEq I] (z : I → codimensionCycles V.X p) (i : I) :
    (GatedPulses.program (cl := H.cycleClass p) z).nativeFold i =
      (diagonalRealized (V := V) (H := H) (p := p)).operatorPair.cycleOperator := by
  symm
  rw [RealizedFiniteClosedCorrespondence.operatorPair_cycle]
  exact diagonalGraph_native_eq_id V p

theorem betti_gated_fold_is_actual_diagonal
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    [DecidableEq I] (z : I → codimensionCycles V.X p) (i : I) :
    (GatedPulses.program (cl := H.cycleClass p) z).bettiFold i =
      (diagonalRealized (V := V) (H := H) (p := p)).operatorPair.cohomologyOperator := rfl

/-! ### Permanent Sigma over the owner's arbitrary-arity expanding cosmos -/

open GSTGraphV2SelfExpandingCosmology

/-- Adjoin the SAME reserve to every world's dependent state type.
No identification of the worlds' internal carrier or dimension is made. -/
abbrev PersistentState (C : SelfExpandingCosmos.{a,b,c,e})
    (I : Type u) (W : C.World) :=
  Sigma I × C.State W

def persistentTransport (C : SelfExpandingCosmos.{a,b,c,e})
    {U V : C.World} (s : PersistentState C I U) (t : PersistentState C I V) : Prop :=
  s.1 = t.1 ∧ Nonempty (C.Transport s.2 t.2)

/-- A certified transport never consumes the permanent reserve. -/
theorem persistentTransport_reserve (C : SelfExpandingCosmos.{a,b,c,e})
    {U V : C.World} {s : PersistentState C I U} {t : PersistentState C I V}
    (h : persistentTransport C s t) : s.1 = t.1 := h.1

/-- Every world in the arbitrary-arity generated closure can retain the
same Sigma packet, if roots have internal witnesses and certified births
construct internal witnesses. This is the owner's ontology-level
induction, with a fixed common reserve. It does not identify an arbitrary
internal witness with a nonzero algebraic cycle. -/
theorem persistent_in_generated_worlds (C : SelfExpandingCosmos.{a,b,c,e})
    (sigma : Sigma I)
    (hRoot : ∀ s : Sector, Nonempty (C.State (C.root s)))
    (hBirth : C.WorldClosed (fun W => Nonempty (C.State W)))
    {W : C.World} (hW : C.Generated W) :
    ∃ x : PersistentState C I W, x.1 = sigma := by
  have hs : Nonempty (C.State W) := by
    apply C.generated_induction (P := fun U => Nonempty (C.State U)) hRoot _ hW
    intro J src target e hs
    exact @hBirth J src target e hs
  obtain ⟨x⟩ := hs
  exact ⟨(sigma,x),rfl⟩

#print axioms GraphWave.node_edge
#print axioms GraphWave.reserve_on_graph
#print axioms GraphWave.class_on_graph
#print axioms GraphWave.reachable_node
#print axioms Crossing.crossing_square
#print axioms Crossing.reserve_crosses
#print axioms Crossing.extract_crossed_source
#print axioms Anchor.permanent_nonzero_source
#print axioms Anchor.anchor_at_every_admissible_weight
#print axioms GatedPulses.weight_pos_of_hit
#print axioms GatedPulses.response_on_address
#print axioms GatedPulses.exact_address_at_terminal
#print axioms GatedPulses.exact_finite_pulse_synthesis
#print axioms native_gated_fold_is_actual_diagonal
#print axioms betti_gated_fold_is_actual_diagonal
#print axioms persistentTransport_reserve
#print axioms persistent_in_generated_worlds

end GSTPersistentDFoldGraph
