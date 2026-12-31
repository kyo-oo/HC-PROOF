import GSTNativeSmallCoverBank
import GSTNativeTopologicalContainedAmbient
import GSTNativeActualSmallChainVanishing
open CategoryTheory Simplicial Limits AlgebraicTopology SSet SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift GSTNativeChainCoordinates
open GSTNativeTopologicalContained GSTNativeTopologicalChainBridge GSTNativeTopologicalContainedAmbient GSTNativeChartRelativeTransfer
open GSTNativeSmallCoverBank GSTNativeGlobalCechNormalExact GSTNativeActualSmallChainVanishing
open GSTNativeCechActualRowKernel GSTNativeCechRowFill GSTNativeCommonSubdivisionBank
open GSTNativeIteratedSubdivisionNaturality
noncomputable section
namespace GSTNativeGlobalRelativeVanishing
variable (X:TopCat.{0}) {L T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}
abbrev A (V:L→Set X):=GSTNativeSmallCoverBank.A X V
abbrev AC (V:L→Set X) (D:Set X):=GSTNativeSmallCoverBank.Acomp X V D
def ai (V:L→Set X) (n:ℕ):GSTNativeChainCoordinates.C (A X V).toFunctor n →ₗ[ℚ] GSTNativeChartRelativeTransfer.C X n := ((rationalChains.map (A X V).ι).f n).hom
def aci (V:L→Set X) (D:Set X) (n:ℕ):GSTNativeChainCoordinates.C (AC X V D).toFunctor n →ₗ[ℚ] GSTNativeChartRelativeTransfer.C X n := ((rationalChains.map (AC X V D).ι).f n).hom

def comp_chain (V:L→Set X) (D:Set X) (n:ℕ) (l:GSTNativeChainCoordinates.C (AC X V D).toFunctor n) :
    GSTNativeChartRelativeTransfer.C (TopCat.of ↥Dᶜ) n :=
  turn X Dᶜ n (((rationalChains.map (Subfunctor.homOfLe (inf_le_right:AC X V D ≤ inside X Dᶜ))).f n).hom l)

theorem comp_chain_ambient (V:L→Set X) (D:Set X) (n:ℕ) (l:GSTNativeChainCoordinates.C (AC X V D).toFunctor n) :
    F (inclAmbient X Dᶜ) n (comp_chain X V D n l)=aci X V D n l := by
  unfold comp_chain
  rw [←turn_ambient]
  have he : Subfunctor.homOfLe (inf_le_right:AC X V D ≤ inside X Dᶜ) ≫ (inside X Dᶜ).ι=(AC X V D).ι := Subfunctor.homOfLe_ι _
  have hh:=congrArg (fun f=>((rationalChains.map f).f n).hom l) he
  rw [Functor.map_comp] at hh
  exact hh

theorem overlap_ambient (V:L→Set X) (D:Set X) (n:ℕ) (l:GSTNativeChainCoordinates.C (AC X V D).toFunctor n) :
    ai X V n (includeComplement (banks X V) (comp X D) [] n l)=aci X V D n l := by
  unfold includeComplement
  have he : Subfunctor.homOfLe (inf_le_left:AC X V D ≤ A X V) ≫ (A X V).ι=(AC X V D).ι := Subfunctor.homOfLe_ι _
  have hh:=congrArg (fun f=>((rationalChains.map f).f n).hom l) he
  rw [Functor.map_comp] at hh
  exact hh

theorem ai_boundary (V:L→Set X) (n:ℕ) (c:GSTNativeChainCoordinates.C (A X V).toFunctor (n+1)) :
    ai X V n (bd (A X V).toFunctor n c)=GSTNativeChartRelativeTransfer.d X n (ai X V (n+1) c) := by
  exact (congrArg (fun f=>f.hom c) ((rationalChains.map (A X V).ι).comm (n+1) n)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Actual relative exactness below the normal codimension across an
arbitrary genuine normal-chart cover of the original topological X.
No compatible small representatives are assumed: one common actual
subdivision followed by native finite Čech filling and prism pays it. -/
theorem actual_relative_fill (V:L→Set X) (D:Set X) (hV:∀i,IsOpen (V i))
    (hcover:∀x:X,∃i,x∈V i) (hN:NormalBank X (T:=T) (m:=m) V D)
    (n:ℕ) (hn:n+1 < m)
    (c:GSTNativeChartRelativeTransfer.C X (n+1)) (η:GSTNativeChartRelativeTransfer.C (TopCat.of ↥Dᶜ) n)
    (hc:GSTNativeChartRelativeTransfer.d X n c=F (inclAmbient X Dᶜ) n η) :
    ∃ b:GSTNativeChartRelativeTransfer.C X (n+2),∃ l:GSTNativeChartRelativeTransfer.C (TopCat.of ↥Dᶜ) (n+1),
      c=GSTNativeChartRelativeTransfer.d X (n+1) b+F (inclAmbient X Dᶜ) (n+1) l := by
  let W:=TopCat.of ↥Dᶜ
  let j:=inclAmbient X Dᶜ
  obtain ⟨N,hcs,hes⟩:=common_small (cover X V hV hcover) (restrictCover X V D hV hcover) (n+1) n c η
  let cs:=barycentricSubdivisionIterLinearMap ℚ X N (n+1) c
  let es:=barycentricSubdivisionIterLinearMap ℚ W N n η
  have hbd:GSTNativeChartRelativeTransfer.d X n cs=F j n es := by
    change (singularBoundary ℚ X n).hom (barycentricSubdivisionIterLinearMap ℚ X N (n+1) c)=_
    rw [barycentricSubdivisionIterLinearMap_commutes_boundary,hc]
    exact (sdIter_nat ℚ j N n η).symm
  obtain ⟨a,ha⟩:=small_lift X V hV hcover (n+1) cs hcs
  obtain ⟨e,he⟩:=complement_small_lift X V D hV hcover n es hes
  change ai X V (n+1) a=cs at ha
  change aci X V D n e=F j n es at he
  have hpre:bd (A X V).toFunctor n a=includeComplement (banks X V) (comp X D) [] n e := by
    apply GSTNativeChainSubcomplexInjectivity.inclusion_injective (A X V) n
    change ai X V n (bd (A X V).toFunctor n a)=ai X V n (includeComplement (banks X V) (comp X D) [] n e)
    rw [ai_boundary,overlap_ambient,ha,he]
    exact hbd
  obtain ⟨b,l,hbl⟩:=small_chain_fill X V D hV hN n hn a e hpre
  have hfill:cs=GSTNativeChartRelativeTransfer.d X (n+1) (ai X V (n+2) b)+F j (n+1) (comp_chain X V D (n+1) l) := by
    have hh:=congrArg (ai X V (n+1)) hbl
    rw [map_add,ai_boundary,overlap_ambient,ha,←comp_chain_ambient] at hh
    exact hh
  let Hc:=barycentricSubdivisionIterHomotopyLinearMap ℚ X N (n+1) c
  let Hη:=barycentricSubdivisionIterHomotopyLinearMap ℚ W N n η
  have hh:=barycentricSubdivisionIter_boundary_formula ℚ X N (n+1) c
  change c-cs=GSTNativeChartRelativeTransfer.d X (n+1) Hc+
    barycentricSubdivisionIterHomotopyLinearMap ℚ X N n (GSTNativeChartRelativeTransfer.d X n c) at hh
  rw [hc,←HIter_nat ℚ j N n] at hh
  refine ⟨Hc+ai X V (n+2) b,Hη+comp_chain X V D (n+1) l,?_⟩
  change c=GSTNativeChartRelativeTransfer.d X (n+1) (Hc+ai X V (n+2) b)+F j (n+1) (Hη+comp_chain X V D (n+1) l)
  rw [map_add,map_add]
  rw [hfill] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (by abel)

set_option backward.isDefEq.respectTransparency false in
theorem actual_zero_fill (V:L→Set X) (D:Set X) (hV:∀i,IsOpen (V i)) (hcover:∀x:X,∃i,x∈V i)
    (hN:NormalBank X (T:=T) (m:=m) V D) (hm:0 < m) (c:GSTNativeChartRelativeTransfer.C X 0) :
    ∃ b:GSTNativeChartRelativeTransfer.C X 1,∃ l:GSTNativeChartRelativeTransfer.C (TopCat.of ↥Dᶜ) 0,
      c=GSTNativeChartRelativeTransfer.d X 0 b+F (inclAmbient X Dᶜ) 0 l := by
  obtain ⟨N,hcs⟩:=exists_iteratedSubdivision_chain_mem_smallChains (cover X V hV hcover) ℚ 0 c
  let cs:=barycentricSubdivisionIterLinearMap ℚ X N 0 c
  obtain ⟨a,ha⟩:=small_lift X V hV hcover 0 cs hcs
  change ai X V 0 a=cs at ha
  obtain ⟨b,l,hbl⟩:=small_chain_zero X V D hV hN hm a
  have hfill:cs=GSTNativeChartRelativeTransfer.d X 0 (ai X V 1 b)+F (inclAmbient X Dᶜ) 0 (comp_chain X V D 0 l) := by
    have hh:=congrArg (ai X V 0) hbl
    rw [map_add,ai_boundary,overlap_ambient,ha,←comp_chain_ambient] at hh
    exact hh
  let Hc:=barycentricSubdivisionIterHomotopyLinearMap ℚ X N 0 c
  have hh:=barycentricSubdivisionIter_boundary_formula ℚ X N 0 c
  rw [barycentricSubdivisionIterHomotopyBoundaryTerm_zero,add_zero] at hh
  change c-cs=GSTNativeChartRelativeTransfer.d X 0 Hc at hh
  refine ⟨Hc+ai X V 1 b,comp_chain X V D 0 l,?_⟩
  rw [map_add]
  rw [hfill] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (by abel)

#print axioms actual_relative_fill
#print axioms actual_zero_fill
end GSTNativeGlobalRelativeVanishing
