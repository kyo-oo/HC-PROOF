import GSTNativeTopologicalCechIntersection
import GSTNativeTopologicalChainBridge
import GSTNativeCechNormalChartExact
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeTopologicalContained GSTNativeTopologicalCechIntersection
open GSTNativeChartRelativeTransfer GSTNativeTopologicalChainBridge
open GSTNativeCechTupleDirectSum GSTNativeCechTupleBoundary GSTNativeCechTupleGrade
open GSTNativeCechActualRowProjection GSTNativeCechActualRowKernel GSTNativeCechRowFill
open GSTNativeCechNormalChartExact GSTNativeActualCechBicomplex GSTNativeCechAugmentedStaircaseAdapter
noncomputable section
namespace GSTNativeGlobalCechNormalExact
variable (X:TopCat.{0}) {L T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}

abbrev banks (V:L→Set X):=fun i=>inside X (V i)
abbrev comp (D:Set X):=inside X Dᶜ

/-- Each actual cover member has a genuine normal chart around the
specified closed support. Nonempty intersections inherit a chart
by restriction; no compatibility of fictional representatives. -/
def NormalBank (V:L→Set X) (D:Set X) : Prop :=
  ∀ i,∃ e:OpenPartialHomeomorph X (T×(Fin m→ℝ)),V i⊆e.source ∧
    ∀ x∈e.source,x∉D ↔ (e x).2≠0

theorem tuple_model (V:L→Set X) (D:Set X) (hV:∀i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (l:List L) (hl:l≠[]) :
    ∃ (s:Set (T×(Fin m→ℝ))) (e:↥(inter X V l)≃ₜs),IsOpen s ∧
      ∀ x:↥(inter X V l),x.val∉D ↔ (e x).val.2≠0 := by
  obtain ⟨i,hi⟩:=List.exists_mem_of_ne_nil _ hl
  obtain ⟨e,hsub,he⟩:=hN i
  exact normal_subchart e D (inter X V l) (inter_isOpen X V hV l)
    ((inter_subset X V l i hi).trans hsub) he

theorem global_tuple_fill (V:L→Set X) (D:Set X) (hV:∀i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (l:List L) (hl:l≠[]) (n:ℕ) (hn:n+1 < m) :
    PairFill (B (banks X V) l) (GSTNativeCechActualRowProjection.D (banks X V) (comp X D) l) inf_le_left n := by
  obtain ⟨s,e,hs,he⟩:=tuple_model X V D hV hN l hl
  apply pairFill_congr (tuple_intersection X V l hl) (complement_intersection X V D l hl) _
    (inside_mono X (Set.sdiff_subset : inter X V l \ D⊆inter X V l)) n
  exact contained_pair_fill X Set.sdiff_subset n (chart_relative_fill e he hs n hn)

theorem global_tuple_zero (V:L→Set X) (D:Set X) (hV:∀i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (l:List L) (hl:l≠[]) (hm:0 < m) :
    PairZero (B (banks X V) l) (GSTNativeCechActualRowProjection.D (banks X V) (comp X D) l) inf_le_left := by
  obtain ⟨s,e,hs,he⟩:=tuple_model X V D hV hN l hl
  apply pairZero_congr (tuple_intersection X V l hl) (complement_intersection X V D l hl) _
    (inside_mono X (Set.sdiff_subset : inter X V l \ D⊆inter X V l))
  exact contained_pair_zero X Set.sdiff_subset (chart_zero_fill e he hs hm)

/-- Actual global Čech closed lift from a normal chart cover, not just
the same normal chart. The grade-positive rows have genuine exactness
strictly below the normal dimension. -/
theorem global_chart_closed_lift (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (k:ℕ) (hk:k < m)
    (z:GSTNativeActualCechBicomplex.C (banks X V) (comp X D) 0 (k+1))
    (hz:GSTNativeActualCechBicomplex.d (banks X V) (comp X D) 0 k z=0) :
    ∃ x:GSTNativeActualCechBicomplex.C (banks X V) (comp X D) 1 (k+1),
      h (banks X V) (comp X D) 0 (k+1) x=z ∧
      GSTNativeActualCechBicomplex.d (banks X V) (comp X D) 1 k x=0 := by
  apply actual_closed_lift _ _ m _ _ k hk z hz
  · intro r
    apply graded_surj _ _ (r+1) 0
    intro l hl x
    exact row_zero _ _ l (global_tuple_zero X V D hV hN l (by intro he; simp [he] at hl) (by omega)) x
  · intro r n hn x hx
    apply graded_exact _ _ (r+1) n _ x hx
    intro l hl zz hzz
    exact row_exact _ _ l n (global_tuple_fill X V D hV hN l (by intro he; simp [he] at hl) n hn) zz hzz

#print axioms global_tuple_fill
#print axioms global_tuple_zero
#print axioms global_chart_closed_lift
end GSTNativeGlobalCechNormalExact
