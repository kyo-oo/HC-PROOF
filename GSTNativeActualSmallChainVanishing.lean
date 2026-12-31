import GSTNativeActualSmallRelativeAugment
open CategoryTheory Simplicial SSet
open GSTNativeChainCoordinates GSTNativeCechActualRowProjection GSTNativeCechActualRowKernel GSTNativeCechRowFill
open GSTNativeGlobalCechNormalExact GSTNativeActualSmallRelativeAugment
noncomputable section
namespace GSTNativeActualSmallChainVanishing
variable (X:TopCat.{0}) {L T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}
abbrev A (V:L→Set X):=B (banks X V) []
abbrev Acomp (V:L→Set X) (D:Set X):=GSTNativeCechActualRowProjection.D (banks X V) (comp X D) []

theorem small_chain_fill (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (n:ℕ) (hn:n+1 < m)
    (c:C (A X V).toFunctor (n+1)) (η:C (Acomp X V D).toFunctor n)
    (hc:bd (A X V).toFunctor n c=includeComplement (banks X V) (comp X D) [] n η) :
    ∃ b:C (A X V).toFunctor (n+2),∃ l:C (Acomp X V D).toFunctor (n+1),
      c=bd (A X V).toFunctor (n+1) b+includeComplement (banks X V) (comp X D) [] (n+1) l := by
  have hz:GSTNativeCechTupleBoundary.rowBoundary (banks X V) (comp X D) n [] (project (banks X V) (comp X D) [] (n+1) c)=0 := by
    rw [←project_boundary,hc,project_kills_complement]
  obtain ⟨y,hy⟩:=nil_row_exact X V D hV hN n hn _ hz
  obtain ⟨b,hb⟩:=project_surj (banks X V) (comp X D) [] (n+2) y
  have hker:project (banks X V) (comp X D) [] (n+1) (c-bd (A X V).toFunctor (n+1) b)=0 := by
    rw [map_sub,project_boundary,hb,hy,sub_self]
  obtain ⟨l,hl⟩:=(project_kernel (banks X V) (comp X D) [] (n+1) _).mp hker
  refine ⟨b,l,?_⟩
  rw [hl]
  abel

theorem small_chain_zero (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (hm:0 < m)
    (c:C (A X V).toFunctor 0) :
    ∃ b:C (A X V).toFunctor 1,∃ l:C (Acomp X V D).toFunctor 0,
      c=bd (A X V).toFunctor 0 b+includeComplement (banks X V) (comp X D) [] 0 l := by
  obtain ⟨y,hy⟩:=nil_row_zero X V D hV hN hm (project (banks X V) (comp X D) [] 0 c)
  obtain ⟨b,hb⟩:=project_surj (banks X V) (comp X D) [] 1 y
  have hker:project (banks X V) (comp X D) [] 0 (c-bd (A X V).toFunctor 0 b)=0 := by
    rw [map_sub,project_boundary,hb,hy,sub_self]
  obtain ⟨l,hl⟩:=(project_kernel (banks X V) (comp X D) [] 0 _).mp hker
  refine ⟨b,l,?_⟩
  rw [hl]
  abel

#print axioms small_chain_fill
#print axioms small_chain_zero
end GSTNativeActualSmallChainVanishing
