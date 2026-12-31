import HamSandwich.SphereOddDegree.AlgebraicTopology.BarycentricSubdivisionHomotopyFormula
open CategoryTheory AlgebraicTopology
open SphereOddDegree SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace GSTNativeChartRelativeTransfer
abbrev C (X:TopCat.{0}) (n:ℕ) := singularChainGroup ℚ X n
abbrev d (X:TopCat.{0}) (n:ℕ) := (singularBoundary ℚ X n).hom
abbrev F {X Y:TopCat.{0}} (f:X⟶Y) (n:ℕ) := (singularChainMap ℚ f n).hom
variable {X Y:TopCat.{0}}

theorem Fcomp {Z:TopCat.{0}} (f:X⟶Y) (g:Y⟶Z) (n:ℕ) (x:C X n) :
    F (f≫g) n x=F g n (F f n x) := by
  change (singularChainMap ℚ (f≫g) n).hom x=_
  rw [singularChainMap_comp]
  rfl
theorem F_id (X:TopCat.{0}) (n:ℕ) (x:C X n) : F (𝟙 X) n x=x := by
  change (singularChainMap ℚ (𝟙 X) n).hom x=x
  rw [singularChainMap_id]
  rfl

theorem F_inv (e:X≅Y) (n:ℕ) (x:C X n) : F e.inv n (F e.hom n x)=x := by
  rw [←Fcomp, e.hom_inv_id, F_id]
theorem F_injective (e:X≅Y) (n:ℕ) : Function.Injective (F e.hom n) := by
  intro x y h
  have hh:=congrArg (F e.inv n) h
  simpa only [F_inv] using hh

variable {A B:TopCat.{0}}
theorem transfer_fill (e:X≅Y) (g:A≅B) (j:A⟶X) (k:B⟶Y)
    (comm:j≫e.hom=g.hom≫k) (n:ℕ)
    (fill:∀ c:C Y (n+1),∀ η:C B n,d Y n c=F k n η →
      ∃ b:C Y (n+2),∃ l:C B (n+1),c=d Y (n+1) b+F k (n+1) l)
    (c:C X (n+1)) (η:C A n) (hc:d X n c=F j n η) :
    ∃ b:C X (n+2),∃ l:C A (n+1),c=d X (n+1) b+F j (n+1) l := by
  have hc' : d Y n (F e.hom (n+1) c)=F k n (F g.hom n η) := by
    rw [singularChainMap_boundary_apply,hc,←Fcomp,comm,Fcomp]
  obtain ⟨b,l,h⟩:=fill _ _ hc'
  refine ⟨F e.inv (n+2) b,F g.inv (n+1) l,?_⟩
  apply F_injective e (n+1)
  rw [h,map_add,←singularChainMap_boundary_apply,←Fcomp e.inv e.hom,e.inv_hom_id,F_id]
  rw [←Fcomp j e.hom,comm,Fcomp g.hom k,←Fcomp g.inv g.hom,g.inv_hom_id,F_id] <;> rfl

theorem transfer_zero (e:X≅Y) (g:A≅B) (j:A⟶X) (k:B⟶Y)
    (comm:j≫e.hom=g.hom≫k)
    (fill:∀ c:C Y 0,∃ b:C Y 1,∃ l:C B 0,c=d Y 0 b+F k 0 l)
    (c:C X 0) : ∃ b:C X 1,∃ l:C A 0,c=d X 0 b+F j 0 l := by
  obtain ⟨b,l,h⟩:=fill (F e.hom 0 c)
  refine ⟨F e.inv 1 b,F g.inv 0 l,?_⟩
  apply F_injective e 0
  rw [h,map_add,←singularChainMap_boundary_apply,←Fcomp e.inv e.hom,e.inv_hom_id,F_id]
  rw [←Fcomp j e.hom,comm,Fcomp g.hom k,←Fcomp g.inv g.hom,g.inv_hom_id,F_id] <;> rfl

#print axioms transfer_fill
#print axioms transfer_zero
end GSTNativeChartRelativeTransfer
