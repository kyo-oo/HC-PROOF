import GSTNativeSharedSeamRead
import Mathlib.Tactic.Abel

/-! Genuine actual-chain union splitting for finite compatible tissue
representatives. The exact seam pullback and H_{k-1} seam vanishing
are explicit hypotheses. No claim that arbitrary singular simplices
lie in one closed carrier, or that every class has such a tissue. -/
noncomputable section
namespace GSTNativeActualUnionGradeSplit
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFixedActualSeamRead GSTNativeSharedSeamRead GSTNativeFiniteChainCalibration
abbrev Ch (X:TopCat) (n:ℕ) := ↥((singularChainsOf X).X n)
def bd (X:TopCat) (n:ℕ) : Ch X (n+1) →ₗ[ℚ] Ch X n :=
  ((singularChainsOf X).d (n+1) n).hom
def nav {X Y:TopCat} (f:X⟶Y) (n:ℕ) : Ch X n →ₗ[ℚ] Ch Y n := (push f n).hom

theorem bd_nav {X Y:TopCat} (f:X⟶Y) (n:ℕ) (x:Ch X (n+1)) :
    bd Y n (nav f (n+1) x) = nav f n (bd X n x) :=
  (push_boundary f n x).symm

theorem bd_sq (X:TopCat) (n:ℕ) (x:Ch X (n+2)) :
    bd X n (bd X (n+1) x)=0 := by
  change (((singularChainsOf X).d (n+2) (n+1) ≫
    (singularChainsOf X).d (n+1) n).hom x) = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

/-- The exact seam lifting hypothesis follows from actual coordinate
range intersection and individual support inclusions' injectivity. -/
theorem actual_pullback_from_range {S A B X:TopCat}
    (a:S⟶A) (b:S⟶B) (i:A⟶X) (j:B⟶X) (comm:a≫i=b≫j) (n:ℕ)
    (hi:Function.Injective (nav i n)) (hj:Function.Injective (nav j n))
    (hRange:LinearMap.range (nav (a≫i) n)=
       LinearMap.range (nav i n) ⊓ LinearMap.range (nav j n))
    (u:Ch A n) (v:Ch B n) (huv:nav i n u=nav j n v) :
    ∃ e:Ch S n,nav a n e=u ∧ nav b n e=v := by
  have h: nav i n u ∈ LinearMap.range (nav (a≫i) n) := by
    rw [hRange]
    exact ⟨⟨u,rfl⟩,⟨v,huv.symm⟩⟩
  obtain ⟨e,he⟩:=h
  refine ⟨e,hi ?_,hj ?_⟩
  · change push i n (push a n e)=push i n u
    rw [←push_comp]
    exact he
  · change push j n (push b n e)=push j n v
    rw [←push_comp,←comm]
    exact he.trans huv

theorem split_actual_union {S A B X:TopCat} (a:S⟶A) (b:S⟶B)
    (i:A⟶X) (j:B⟶X) (comm:a≫i=b≫j) (n:ℕ)
    (ha:Function.Injective (nav a n))
    (pull:∀ u:Ch A (n+1),∀ v:Ch B (n+1),
      nav i (n+1) u=nav j (n+1) v →
      ∃ e:Ch S (n+1),nav a (n+1) e=u ∧ nav b (n+1) e=v)
    (fill:∀ e:Ch S (n+1),bd S n e=0 →
      ∃ w:Ch S (n+2),bd S (n+1) w=e)
    (x:Ch A (n+2)) (y:Ch B (n+2))
    (hz:bd X (n+1) (nav i (n+2) x + nav j (n+2) y)=0) :
    ∃ x':Ch A (n+2),∃ y':Ch B (n+2),
      bd A (n+1) x'=0 ∧ bd B (n+1) y'=0 ∧
      nav i (n+2) x' + nav j (n+2) y' =
      nav i (n+2) x + nav j (n+2) y := by
  rw [map_add,bd_nav,bd_nav] at hz
  have heq:nav i (n+1) (bd A (n+1) x)=nav j (n+1) (-bd B (n+1) y) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hz
  obtain ⟨e,heA,heB⟩:=pull _ _ heq
  have he:bd S n e=0 := by
    apply ha
    rw [←bd_nav,heA,bd_sq,map_zero]
  obtain ⟨w,hw⟩:=fill e he
  let x' := x-nav a (n+2) w
  let y' := y+nav b (n+2) w
  have hx':bd A (n+1) x'=0 := by dsimp [x']; rw [map_sub,bd_nav,hw,heA,sub_self]
  have hy':bd B (n+1) y'=0 := by dsimp [y']; rw [map_add,bd_nav,hw,heB,add_neg_cancel]
  have hcom:nav i (n+2) (nav a (n+2) w)=nav j (n+2) (nav b (n+2) w) := by
    change push i (n+2) (push a (n+2) w)=push j (n+2) (push b (n+2) w)
    rw [←push_comp,←push_comp,comm]
  refine ⟨x',y',hx',hy',?_⟩
  dsimp [x',y']
  rw [map_sub,map_add,hcom]
  abel

theorem split_actual_union_read {S A B X:TopCat} (a:S⟶A) (b:S⟶B)
    (i:A⟶X) (j:B⟶X) (comm:a≫i=b≫j) (n:ℕ)
    (ha:Function.Injective (nav a n))
    (pull:∀ u:Ch A (n+1),∀ v:Ch B (n+1),
      nav i (n+1) u=nav j (n+1) v →
      ∃ e:Ch S (n+1),nav a (n+1) e=u ∧ nav b (n+1) e=v)
    (fill:∀ e:Ch S (n+1),bd S n e=0 →
      ∃ w:Ch S (n+2),bd S (n+1) w=e)
    (x:Ch A (n+2)) (y:Ch B (n+2))
    (hz:bd X (n+1) (nav i (n+2) x + nav j (n+2) y)=0)
    (φ : cocycles X (n+2))
    (hread:cochainRead X (n+2) φ (nav i (n+2) x + nav j (n+2) y)≠0) :
    (∃ x':Ch A (n+2),bd A (n+1) x'=0 ∧ cochainRead X (n+2) φ (nav i (n+2) x')≠0) ∨
    (∃ y':Ch B (n+2),bd B (n+1) y'=0 ∧ cochainRead X (n+2) φ (nav j (n+2) y')≠0) := by
  obtain ⟨x',y',hx',hy',he⟩:=split_actual_union a b i j comm n ha pull fill x y hz
  by_cases hh:cochainRead X (n+2) φ (nav i (n+2) x')≠0
  · exact Or.inl ⟨x',hx',hh⟩
  · exact Or.inr ⟨y',hy',fun hf => hread (by rw [←he,map_add,not_ne_iff.mp hh,hf,add_zero])⟩

#print axioms actual_pullback_from_range
#print axioms split_actual_union
#print axioms split_actual_union_read
end GSTNativeActualUnionGradeSplit
