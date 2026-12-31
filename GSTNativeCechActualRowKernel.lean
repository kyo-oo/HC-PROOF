import GSTNativeCechActualRowProjection
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechActualRowKernel
open GSTNativeCechSimplicialBand GSTNativeCechTupleDirectSum
open GSTNativeCechActualRowProjection GSTNativeCechTrueIntersection
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift GSTNativeChainCoordinates
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

def includeComplement (l:List L) (n:ℕ) :
    GSTNativeChainCoordinates.C (D U W l).toFunctor n →ₗ[ℚ] GSTNativeChainCoordinates.C (B U l).toFunctor n :=
  ((rationalChains.map (Subfunctor.homOfLe (inf_le_left : D U W l≤B U l))).f n).hom

def survivorLift (l:List L) (n:ℕ) : Row U W (Opposite.op ⦋n⦌) l →ₗ[ℚ] GSTNativeChainCoordinates.C (B U l).toFunctor n :=
  Finsupp.llift _ ℚ ℚ _ (fun x=>gen _ n ⟨x.val.val,x.val.property.1,x.property⟩)

def compUnit (l:List L) (n:ℕ) (x:(B U l).toFunctor _⦋n⦌) :
    GSTNativeChainCoordinates.C (D U W l).toFunctor n := by
  classical
  exact if h:x.val∈W.obj (Opposite.op ⦋n⦌) then gen _ n ⟨x.val,x.property,h⟩ else 0

def compLift (l:List L) (n:ℕ) :
    GSTNativeChainCoordinates.C (B U l).toFunctor n →ₗ[ℚ] GSTNativeChainCoordinates.C (D U W l).toFunctor n :=
  (Finsupp.llift _ ℚ ℚ _ (compUnit U W l n)).comp (toCoords _ n)

set_option backward.isDefEq.respectTransparency false in
theorem decomposition (l:List L) (n:ℕ) (c:GSTNativeChainCoordinates.C (B U l).toFunctor n) :
  c = survivorLift U W l n (project U W l n c) + includeComplement U W l n (compLift U W l n c) := by
  classical
  let Y := (B U l).toFunctor
  have h : (LinearMap.id:GSTNativeChainCoordinates.C Y n→ₗ[ℚ] GSTNativeChainCoordinates.C Y n) =
    (survivorLift U W l n).comp (project U W l n)+(includeComplement U W l n).comp (compLift U W l n) := by
    apply LinearMap.ext
    intro c'
    rw [←(LinearEquiv.symm_apply_apply (coordEquiv Y n) c')]
    generalize (coordEquiv Y n) c'=z
    have hh : (LinearMap.id:GSTNativeChainCoordinates.C Y n→ₗ[ℚ] GSTNativeChainCoordinates.C Y n).comp (fromCoords Y n)=
      ((survivorLift U W l n).comp (project U W l n)+(includeComplement U W l n).comp (compLift U W l n)).comp (fromCoords Y n) := by
      apply (Finsupp.llift _ ℚ ℚ _).symm.injective
      funext x
      change fromCoords Y n (Finsupp.single x 1)=
        survivorLift U W l n (project U W l n (fromCoords Y n (Finsupp.single x 1)))+
        includeComplement U W l n (compLift U W l n (fromCoords Y n (Finsupp.single x 1)))
      rw [fromCoords_single,project_gen]
      have hc : compLift U W l n (gen Y n x)=compUnit U W l n x := by
        unfold compLift
        change (Finsupp.llift _ ℚ ℚ _ (compUnit U W l n)) (toCoords Y n (gen Y n x))=_
        rw [toCoords_gen]
        simp
      rw [hc]
      by_cases hx:x.val∈W.obj (Opposite.op ⦋n⦌)
      · simp [rowUnit,compUnit,hx,includeComplement,gen_map] <;> rfl
      · simp [rowUnit,compUnit,hx,survivorLift] <;> rfl
    exact LinearMap.congr_fun hh z
  exact LinearMap.congr_fun h c

set_option backward.isDefEq.respectTransparency false in
theorem project_kills_complement (l:List L) (n:ℕ) (z:GSTNativeChainCoordinates.C (D U W l).toFunctor n) :
  project U W l n (includeComplement U W l n z)=0 := by
  classical
  let Y := (D U W l).toFunctor
  have h : ((project U W l n).comp (includeComplement U W l n)).comp (fromCoords Y n)=0 := by
    apply (Finsupp.llift _ ℚ ℚ _).symm.injective
    funext x
    change project U W l n (includeComplement U W l n (fromCoords Y n (Finsupp.single x 1)))=0
    rw [fromCoords_single]
    unfold includeComplement
    rw [gen_map,project_gen]
    have hx : (((Subfunctor.homOfLe (inf_le_left : D U W l≤B U l)).app (Opposite.op ⦋n⦌)) x).val ∈ W.obj (Opposite.op ⦋n⦌) := x.property.2
    simp [rowUnit,hx, x.property.2]
  have hh:=LinearMap.congr_fun h (coordEquiv Y n z)
  change project U W l n (includeComplement U W l n (fromCoords Y n (toCoords Y n z)))=0 at hh
  have he:=LinearMap.congr_fun (from_to Y n) z
  exact (congrArg (fun c=>project U W l n (includeComplement U W l n c)) he).symm.trans hh

theorem project_kernel (l:List L) (n:ℕ) (c:GSTNativeChainCoordinates.C (B U l).toFunctor n) :
  project U W l n c=0 ↔ ∃ a:GSTNativeChainCoordinates.C (D U W l).toFunctor n, includeComplement U W l n a=c := by
  constructor
  · intro h
    refine ⟨compLift U W l n c,?_⟩
    have hh:=decomposition U W l n c
    rw [h,map_zero,zero_add] at hh
    exact hh.symm
  · rintro ⟨a,rfl⟩
    exact project_kills_complement U W l n a

#print axioms decomposition
#print axioms project_kernel
end GSTNativeCechActualRowKernel
