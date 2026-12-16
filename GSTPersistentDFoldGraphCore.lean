import GSTPersistentDFoldCore
import GSTGraphV2GeneralSpaceRealization
import GSTGraphV2SelfExpandingCosmology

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

end GSTPersistentDFoldGraph
