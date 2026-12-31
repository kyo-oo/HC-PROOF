import GSTNativeFiniteChainCalibration

/-! A true nontrivial eigenread is zero on all actual closed chains of a
fixed locus. Use actual singular maps and cocycle evaluation, without
the much larger classical Hodge dependency cone. -/
noncomputable section
namespace GSTNativeFixedActualSeamRead
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration

def push {X Y:TopCat} (f:X⟶Y) (n:ℕ) :
    (singularChainsOf X).X n ⟶ (singularChainsOf Y).X n :=
  (((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map f).f n

theorem push_comp {X Y Z:TopCat} (f:X⟶Y) (g:Y⟶Z) (n:ℕ)
    (z:(singularChainsOf X).X n) :
    push (f≫g) n z=push g n (push f n z) := by
  unfold push
  rw [Functor.map_comp]
  rfl

def pushCycle {X Y:TopCat} (f:X⟶Y) (n:ℕ) (z:cycles X n):cycles Y n := by
  refine ⟨push f n z.val,?_⟩
  have h := (((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map f).comm n ((ComplexShape.up ℕ).prev n)
  have he := congrArg (fun k=>k.hom z.val) h
  change (singularChainsOf Y).d n ((ComplexShape.up ℕ).prev n) (push f n z.val)=0
  change (singularChainsOf Y).d n ((ComplexShape.up ℕ).prev n) (push f n z.val)=
    push f ((ComplexShape.up ℕ).prev n) ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) z.val) at he
  rw [he,show (singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) z.val=0 from z.property,map_zero]

theorem fixed_seam_read_zero {X Y:TopCat} (i:Y⟶X) (g:X⟶X) (hfix:i≫g=i) (n:ℕ)
    (φ:cocycles X n) (c:ℚ) (hc:c≠1)
    (heigen:∀ z:cycles X n,φ.val.hom (push g n z.val)=c*φ.val.hom z.val)
    (z:cycles Y n) :
    φ.val.hom (push i n z.val)=0 := by
  have he := heigen (pushCycle i n z)
  change φ.val.hom (push g n (push i n z.val))=c*φ.val.hom (push i n z.val) at he
  rw [←push_comp i g n z.val,hfix] at he
  have hz:(c-1)*φ.val.hom (push i n z.val)=0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

#print axioms fixed_seam_read_zero
end GSTNativeFixedActualSeamRead
