import GSTNativeSharedSeamRead
import Mathlib.Tactic.Abel

/-! Native compression along an honest map of singular pairs.
Relative surjectivity and exceptional vanishing are independent receipts,
not asserted by formal coordinate manipulation. -/
noncomputable section
namespace GSTNativeActualRelativeCompression
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFixedActualSeamRead GSTNativeSharedSeamRead GSTNativeFiniteChainCalibration

abbrev Ch (X : TopCat) (n : ℕ) := ↥((singularChainsOf X).X n)
def bd (X : TopCat) (n : ℕ) : Ch X (n+1) →ₗ[ℚ] Ch X n :=
  ((singularChainsOf X).d (n+1) n).hom
def nav {X Y : TopCat} (f:X⟶Y) (n:ℕ) : Ch X n →ₗ[ℚ] Ch Y n := (push f n).hom

theorem bd_nav {X Y : TopCat} (f:X⟶Y) (n:ℕ) (x:Ch X (n+1)) :
  bd Y n (nav f (n+1) x) = nav f n (bd X n x) :=
  (push_boundary f n x).symm

theorem bd_sq (X:TopCat) (n:ℕ) (x:Ch X (n+2)) :
    bd X n (bd X (n+1) x)=0 := by
  change (((singularChainsOf X).d (n+2) (n+1) ≫
    (singularChainsOf X).d (n+1) n).hom x) = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

theorem closed_exceptional_boundary {E Y:TopCat} (i:E⟶Y) (n:ℕ)
    (hi:Function.Injective (nav i n))
    (hfill:∀ e:Ch E (n+1), bd E n e=0 → ∃ v:Ch E (n+2), bd E (n+1) v=e)
    (y:Ch Y (n+2)) (e:Ch E (n+1))
    (he:bd Y (n+1) y=nav i (n+1) e) :
    ∃ v:Ch E (n+2), bd Y (n+1) (nav i (n+2) v)=bd Y (n+1) y := by
  have hc:bd E n e=0 := by
    apply hi
    rw [←bd_nav,←he,bd_sq,map_zero]
  obtain ⟨v,hv⟩ := hfill e hc
  exact ⟨v,by rw [bd_nav,hv,he]⟩

theorem relative_compression {E Y S W:TopCat}
    (i:E⟶Y) (g:E⟶S) (f:Y⟶W) (j:S⟶W) (hcomm:i≫f=g≫j) (n:ℕ)
    (hj:Function.Injective (nav j n))
    (z:Ch W (n+1)) (hz:bd W n z=0)
    (y:Ch Y (n+1)) (s:Ch S (n+1)) (b:Ch W (n+2))
    (hrel:z=nav f (n+1) y + nav j (n+1) s + bd W (n+1) b)
    (e:Ch E (n+1)) (he:bd Y n (nav i (n+1) e)=bd Y n y) :
    ∃ y':Ch Y (n+1), ∃ s':Ch S (n+1), bd Y n y'=0 ∧ bd S n s'=0 ∧
      z=nav f (n+1) y'+nav j (n+1) s'+bd W (n+1) b := by
  let y' := y-nav i (n+1) e
  let s' := s+nav g (n+1) e
  have hy':bd Y n y'=0 := by dsimp [y']; rw [map_sub,he,sub_self]
  have hface:nav f (n+1) (nav i (n+1) e)=nav j (n+1) (nav g (n+1) e) := by
    change push f (n+1) (push i (n+1) e)=push j (n+1) (push g (n+1) e)
    rw [←push_comp,←push_comp,hcomm]
  have hrel':z=nav f (n+1) y'+nav j (n+1) s'+bd W (n+1) b := by
    dsimp [y',s']
    rw [map_sub,map_add,hface,hrel]
    abel
  have hs':bd S n s'=0 := by
    apply hj
    rw [map_zero,←bd_nav]
    have hh:=congrArg (bd W n) hrel'
    rw [hz,map_add,map_add,bd_nav f,hy',map_zero,bd_sq,zero_add,add_zero] at hh
    exact hh.symm
  exact ⟨y',s',hy',hs',hrel'⟩

/-- The relative source contributes either an actual resolved-cycle read
or an actual exceptional-image cycle read; a boundary cannot contribute. -/
theorem relative_compression_read {E Y S W:TopCat}
    (i:E⟶Y) (g:E⟶S) (f:Y⟶W) (j:S⟶W) (hcomm:i≫f=g≫j) (n:ℕ)
    (hj:Function.Injective (nav j n))
    (z:Ch W (n+1)) (hz:bd W n z=0)
    (y:Ch Y (n+1)) (s:Ch S (n+1)) (b:Ch W (n+2))
    (hrel:z=nav f (n+1) y+nav j (n+1) s+bd W (n+1) b)
    (e:Ch E (n+1)) (he:bd Y n (nav i (n+1) e)=bd Y n y)
    (φ:cocycles W (n+1)) (hq:cochainRead W (n+1) φ z≠0) :
    (∃ y':Ch Y (n+1), bd Y n y'=0 ∧ cochainRead W (n+1) φ (nav f (n+1) y')≠0) ∨
    (∃ s':Ch S (n+1), bd S n s'=0 ∧ cochainRead W (n+1) φ (nav j (n+1) s')≠0) := by
  obtain ⟨y',s',hy',hs',hrel'⟩ := relative_compression i g f j hcomm n hj z hz y s b hrel e he
  by_cases h:cochainRead W (n+1) φ (nav f (n+1) y')=0
  · right
    refine ⟨s',hs',?_⟩
    intro hs
    apply hq
    rw [hrel',map_add,map_add,h,hs,zero_add,zero_add]
    change φ.val.hom ((singularChainsOf W).d (n+2) (n+1) b)=0
    exact cocycle_boundary_vanishes W (n+1) φ b
  · exact Or.inl ⟨y',hy',h⟩

/-- If the singular residual carrier has no homology in degree k,
its read vanishes and the honest resolved carrier alone detects. -/
theorem relative_compression_read_only {E Y S W:TopCat}
    (i:E⟶Y) (g:E⟶S) (f:Y⟶W) (j:S⟶W) (hcomm:i≫f=g≫j) (n:ℕ)
    (hj:Function.Injective (nav j n))
    (z:Ch W (n+1)) (hz:bd W n z=0)
    (y:Ch Y (n+1)) (s:Ch S (n+1)) (b:Ch W (n+2))
    (hrel:z=nav f (n+1) y+nav j (n+1) s+bd W (n+1) b)
    (e:Ch E (n+1)) (he:bd Y n (nav i (n+1) e)=bd Y n y)
    (hS:∀ s':Ch S (n+1), bd S n s'=0→∃ v:Ch S (n+2),bd S (n+1) v=s')
    (φ:cocycles W (n+1)) (hq:cochainRead W (n+1) φ z≠0) :
    ∃ y':Ch Y (n+1), bd Y n y'=0 ∧ cochainRead W (n+1) φ (nav f (n+1) y')≠0 := by
  rcases relative_compression_read i g f j hcomm n hj z hz y s b hrel e he φ hq with h|h
  · exact h
  · obtain ⟨s',hs',hne⟩:=h
    obtain ⟨v,hv⟩:=hS s' hs'
    exfalso
    apply hne
    rw [←hv,←bd_nav]
    exact cocycle_boundary_vanishes W (n+1) φ (nav j (n+2) v)

#print axioms closed_exceptional_boundary
#print axioms relative_compression
#print axioms relative_compression_read
#print axioms relative_compression_read_only
end GSTNativeActualRelativeCompression
