import GSTNativeCechActualIntersection
import GSTNativeCechRowFill
import GSTNativeContainedRelativeVanishing
import GSTNativeCechTupleGrade
import GSTNativeCechAugmentedStaircaseAdapter
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder GSTNativeSafeSimplicialSubcomplex
open GSTNativeCechActualIntersection GSTNativeFiniteLocalRelativeFill GSTNativeSafeRelativePrismFill
open GSTNativeCechActualRowProjection GSTNativeCechActualRowKernel GSTNativeCechRowFill
open GSTNativeCechTupleDirectSum GSTNativeCechTupleBoundary GSTNativeCechTupleGrade
open GSTNativeCechTrueIntersection GSTNativeActualCechBicomplex GSTNativeCechAugmentedStaircaseAdapter
open GSTNativeChainCoordinates GSTNativeRestrictedRationalPrism GSTNativeContainedRelativeVanishing
noncomputable section
namespace GSTNativeCechNormalChartExact
variable {T L : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m : ℕ}
abbrev ambient := SE (T×(Fin m→ℝ))

/-- Relative filling of a genuine simplicial pair, with the actual map of the inclusion. -/
def PairFill {X:SSet.{0}} (A D:X.Subcomplex) (h:D≤A) (n:ℕ) : Prop :=
  ∀ c:GSTNativeChainCoordinates.C A.toFunctor (n+1),∀ η:GSTNativeChainCoordinates.C D.toFunctor n,
  bd A.toFunctor n c=((rationalChains.map (Subfunctor.homOfLe h)).f n).hom η→
    ∃ b:GSTNativeChainCoordinates.C A.toFunctor (n+2),∃ a:GSTNativeChainCoordinates.C D.toFunctor (n+1),
      c=bd A.toFunctor (n+1) b+((rationalChains.map (Subfunctor.homOfLe h)).f (n+1)).hom a

def PairZero {X:SSet.{0}} (A D:X.Subcomplex) (h:D≤A) : Prop :=
  ∀ c:GSTNativeChainCoordinates.C A.toFunctor 0,
    ∃ b:GSTNativeChainCoordinates.C A.toFunctor 1,∃ a:GSTNativeChainCoordinates.C D.toFunctor 0,
      c=bd A.toFunctor 0 b+((rationalChains.map (Subfunctor.homOfLe h)).f 0).hom a

theorem pairFill_congr {X:SSet.{0}} {A D A' D':X.Subcomplex} (eA:A=A') (eD:D=D')
    (h:D≤A) (h':D'≤A') (n:ℕ) (hf:PairFill A' D' h' n) : PairFill A D h n := by
  subst A'
  subst D'
  exact hf

theorem pairZero_congr {X:SSet.{0}} {A D A' D':X.Subcomplex} (eA:A=A') (eD:D=D')
    (h:D≤A) (h':D'≤A') (hf:PairZero A' D' h') : PairZero A D h := by
  subst A'
  subst D'
  exact hf

theorem tuple_pair_fill (V:L→Set (T×(Fin m→ℝ))) (V₀:Set (T×(Fin m→ℝ)))
    (hV:∀ i,IsOpen (V i)) (hsub:∀ i,V i⊆V₀) (l:List L) (hl:l≠[]) (n:ℕ) (hn:n+1 < m) :
    PairFill (B (fun i=>contained (V i)) l) (D (fun i=>contained (V i)) (contained (complement V₀)) l) inf_le_left n := by
  apply pairFill_congr (actual_intersection V l hl) (actual_complement_intersection V V₀ hsub l hl) _ (contained_mono (fun _ hz=>hz.1)) n
  exact contained_fill (intersection V l) (intersection_isOpen V hV l) n hn

theorem tuple_pair_zero (V:L→Set (T×(Fin m→ℝ))) (V₀:Set (T×(Fin m→ℝ)))
    (hV:∀ i,IsOpen (V i)) (hsub:∀ i,V i⊆V₀) (l:List L) (hl:l≠[]) (hm:0 < m) :
    PairZero (B (fun i=>contained (V i)) l) (D (fun i=>contained (V i)) (contained (complement V₀)) l) inf_le_left := by
  apply pairZero_congr (actual_intersection V l hl) (actual_complement_intersection V V₀ hsub l hl) _ (contained_mono (fun _ hz=>hz.1))
  exact contained_zero_fill (intersection V l) (intersection_isOpen V hV l) hm

theorem local_row_exact (V:L→Set (T×(Fin m→ℝ))) (V₀:Set (T×(Fin m→ℝ)))
    (hV:∀ i,IsOpen (V i)) (hsub:∀ i,V i⊆V₀) (l:List L) (hl:l≠[]) (n:ℕ) (hn:n+1 < m)
    (z:Row (fun i=>contained (V i)) (contained (complement V₀)) (Opposite.op ⦋n+1⦌) l)
    (hz:rowBoundary (fun i=>contained (V i)) (contained (complement V₀)) n l z=0) :
    ∃ y,rowBoundary (fun i=>contained (V i)) (contained (complement V₀)) (n+1) l y=z :=
  row_exact _ _ l n (tuple_pair_fill V V₀ hV hsub l hl n hn) z hz

theorem local_row_zero (V:L→Set (T×(Fin m→ℝ))) (V₀:Set (T×(Fin m→ℝ)))
    (hV:∀ i,IsOpen (V i)) (hsub:∀ i,V i⊆V₀) (l:List L) (hl:l≠[]) (hm:0 < m)
    (z:Row (fun i=>contained (V i)) (contained (complement V₀)) (Opposite.op ⦋0⦌) l) :
    ∃ y,rowBoundary (fun i=>contained (V i)) (contained (complement V₀)) 0 l y=z :=
  row_zero _ _ l (tuple_pair_zero V V₀ hV hsub l hl hm) z

/-- All genuine nonempty intersections in a single actual normal chart
have the lower-degree exactness needed by the actual augmented staircase. -/
theorem actual_chart_closed_lift (V:L→Set (T×(Fin m→ℝ))) (V₀:Set (T×(Fin m→ℝ)))
    (hV:∀ i,IsOpen (V i)) (hsub:∀ i,V i⊆V₀)
    (k:ℕ) (hk:k < m)
    (z:GSTNativeActualCechBicomplex.C (fun i=>contained (V i)) (contained (complement V₀)) 0 (k+1))
    (hz:d (fun i=>contained (V i)) (contained (complement V₀)) 0 k z=0) :
    ∃ x:GSTNativeActualCechBicomplex.C (fun i=>contained (V i)) (contained (complement V₀)) 1 (k+1),
      h (fun i=>contained (V i)) (contained (complement V₀)) 0 (k+1) x=z ∧
      d (fun i=>contained (V i)) (contained (complement V₀)) 1 k x=0 := by
  apply actual_closed_lift _ _ m _ _ k hk z hz
  · intro r
    apply graded_surj _ _ (r+1) 0
    intro l hl x
    exact local_row_zero V V₀ hV hsub l (by intro he; simp [he] at hl) (by omega) x
  · intro r n hn x hx
    apply graded_exact _ _ (r+1) n _ x hx
    intro l hl zz hzz
    exact local_row_exact V V₀ hV hsub l (by intro he; simp [he] at hl) n hn zz hzz

#print axioms local_row_exact
#print axioms local_row_zero
#print axioms actual_chart_closed_lift
end GSTNativeCechNormalChartExact
