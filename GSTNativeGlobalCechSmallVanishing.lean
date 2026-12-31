import GSTNativeGlobalCechNormalExact
open CategoryTheory Simplicial SSet
open GSTNativeGlobalCechNormalExact GSTNativeCechRowFill
open GSTNativeCechTupleGrade GSTNativeActualCechBicomplex GSTNativeCechAugmentedStaircaseAdapter
noncomputable section
namespace GSTNativeGlobalCechSmallVanishing
variable (X:TopCat.{0}) {L T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}

theorem small_relative_exact (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (n:ℕ) (hn:n+1 < m)
    (z:C (banks X V) (comp X D) 0 (n+1)) (hz:d (banks X V) (comp X D) 0 n z=0) :
    ∃ y:C (banks X V) (comp X D) 0 (n+2),d (banks X V) (comp X D) 0 (n+1) y=z := by
  obtain ⟨x,hx,hcl⟩:=global_chart_closed_lift X V D hV hN n (by omega) z hz
  have hrows:∀ l:List L,l.length=1→∀ zz:GSTNativeCechTupleDirectSum.Row (banks X V) (comp X D) (Opposite.op ⦋n+1⦌) l,
    GSTNativeCechTupleBoundary.rowBoundary (banks X V) (comp X D) n l zz=0→
    ∃ yy,GSTNativeCechTupleBoundary.rowBoundary (banks X V) (comp X D) (n+1) l yy=zz := by
    intro l hl zz hzz
    exact row_exact _ _ l n (global_tuple_fill X V D hV hN l (by intro he; simp [he] at hl) n hn) zz hzz
  obtain ⟨a,ha⟩:=graded_exact _ _ 1 n hrows x hcl
  refine ⟨h (banks X V) (comp X D) 0 (n+2) a,?_⟩
  rw [←hd (banks X V) (comp X D) 0 (n+1),ha,hx]

theorem small_relative_zero (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (hm:0 < m) :
    Function.Surjective (d (banks X V) (comp X D) 0 0) := by
  intro z
  obtain ⟨x,hx⟩:=aug_surjective (banks X V) (comp X D) 0 z
  have hv:Function.Surjective (d (banks X V) (comp X D) 1 0) := by
    apply graded_surj _ _ 1 0
    intro l hl zz
    exact row_zero _ _ l (global_tuple_zero X V D hV hN l (by intro he; simp [he] at hl) hm) zz
  obtain ⟨a,ha⟩:=hv x
  refine ⟨h (banks X V) (comp X D) 0 1 a,?_⟩
  rw [←hd (banks X V) (comp X D) 0 0,ha,hx]

#print axioms small_relative_exact
#print axioms small_relative_zero
end GSTNativeGlobalCechSmallVanishing
