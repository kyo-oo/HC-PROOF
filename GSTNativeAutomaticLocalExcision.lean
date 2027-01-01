import GSTNativeActualLocalRelativeComparison
import GSTNativeActualBinaryCoverSmallness
import Mathlib.Tactic.Abel

/-! Actual point-relative local excision from the owner's binary open-cover
subdivision, with genuine image-preserving prism. No independently
assumed smallness of a detector or filling. Positive and zero degrees
included. The local chart is still an actual open set containing x. -/
noncomputable section
namespace GSTNativeAutomaticLocalExcision
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualChartRelativeExcision GSTNativeActualLocalRelativeComparison
open GSTNativeActualBinaryCoverSmallness

theorem binary_cover_point (X:TopCat.{0}) (U:Set X) (x:X) (hx:x∈U) :
    U ∪ ({x}:Set X)ᶜ=Set.univ := by
  ext y
  constructor
  · intro _; trivial
  · intro _
    by_cases h:y=x
    · exact Or.inl (h ▸ hx)
    · exact Or.inr h

theorem point_smallness (X:TopCat.{0}) [T1Space X] (U:Set X) (hU:IsOpen U)
    (x:X) (hx:x∈U) (n:ℕ) (c:Ch X n) :
    ∃ m, Sd X m n c∈UChain X Uᶜ n⊔UChain X {x} n := by
  obtain ⟨m,hm⟩:=automatic_actual_binary_smallness X U ({x}:Set X)ᶜ hU
    isClosed_singleton.isOpen_compl (binary_cover_point X U x hx) n c
  refine ⟨m,?_⟩
  have hs:({x}:Set X)ᶜᶜ={x} := compl_compl _
  exact hs ▸ hm

theorem point_relative_cycle_local (X:TopCat.{0}) [T1Space X] (U:Set X) (hU:IsOpen U)
    (x:X) (hx:x∈U) (n:ℕ) (c:Ch X (n+1)) (hc:d X n c∈UChain X {x} n) :
    ∃ a∈UChain X Uᶜ (n+1), d X n a∈UChain X (Uᶜ∪{x}) n ∧
      ∃ b:Ch X (n+2),∃ v∈UChain X {x} (n+1),c=a+d X (n+1) b+v := by
  obtain ⟨m,hm⟩:=point_smallness X U hU x hx (n+1) c
  exact actual_chart_relative_cycle X Uᶜ {x} m n c hc hm

theorem point_relative_filling_local (X:TopCat.{0}) [T1Space X] (U:Set X) (hU:IsOpen U)
    (x:X) (hx:x∈U) (n:ℕ) (c:Ch X (n+1)) (hc:c∈UChain X Uᶜ (n+1))
    (hr:d X n c∈UChain X {x} n)
    (b:Ch X (n+2)) (v:Ch X (n+1)) (hv:v∈UChain X {x} (n+1))
    (he:c=d X (n+1) b+v) :
    ∃ t∈UChain X Uᶜ (n+2),∃ w∈UChain X (Uᶜ∪{x}) (n+1),c=d X (n+1) t+w := by
  obtain ⟨m,hm⟩:=point_smallness X U hU x hx (n+2) b
  exact actual_chart_relative_filling X Uᶜ {x} m n c hc hr b v hv he hm

theorem actual_prism_zero (X:TopCat.{0}) (m:ℕ) (c:Ch X 0) :
    c-Sd X m 0 c=d X 0 (H X m 0 c) := by
  have h := barycentricSubdivisionIter_boundary_formula ℚ X m 0 c
  change c-Sd X m 0 c=d X 0 (H X m 0 c)+0 at h
  exact h.trans (add_zero _)

theorem point_relative_cycle_zero (X:TopCat.{0}) [T1Space X] (U:Set X) (hU:IsOpen U)
    (x:X) (hx:x∈U) (c:Ch X 0) :
    ∃ a∈UChain X Uᶜ 0,∃ b:Ch X 1,∃ v∈UChain X {x} 0,c=a+d X 0 b+v := by
  obtain ⟨m,hm⟩:=point_smallness X U hU x hx 0 c
  obtain ⟨a,ha,v,hv,he⟩:=Submodule.mem_sup.mp hm
  refine ⟨a,ha,H X m 0 c,v,hv,?_⟩
  have hp:=actual_prism_zero X m c
  rw [←he] at hp
  rw [←hp]
  abel

theorem point_relative_filling_zero (X:TopCat.{0}) [T1Space X] (U:Set X) (hU:IsOpen U)
    (x:X) (hx:x∈U) (c:Ch X 0) (hc:c∈UChain X Uᶜ 0)
    (b:Ch X 1) (v:Ch X 0) (hv:v∈UChain X {x} 0) (he:c=d X 0 b+v) :
    ∃ t∈UChain X Uᶜ 1,∃ w∈UChain X (Uᶜ∪{x}) 0,c=d X 0 t+w := by
  obtain ⟨m,hm⟩:=point_smallness X U hU x hx 1 b
  let b':=Sd X m 1 b+H X m 0 c
  have hb':b'∈UChain X Uᶜ 1⊔UChain X {x} 1 :=
    Submodule.add_mem _ hm (prism_preserves_small X _ _ m 0 c (Submodule.mem_sup_left hc))
  have hv':Sd X m 0 v∈UChain X {x} 0:=subdiv_preserves X {x} m 0 v hv
  have hp:=actual_prism_zero X m c
  have hs:Sd X m 0 c=d X 0 (Sd X m 1 b)+Sd X m 0 v := by
    rw [he,map_add]
    have h:=LinearMap.congr_fun (actual_sd_chain X m 0) b
    exact congrArg (fun u=>u+Sd X m 0 v) h.symm
  have hfill:c=d X 0 b'+Sd X m 0 v := by
    dsimp [b']
    rw [map_add,←hp]
    calc
      c = Sd X m 0 c+(c-Sd X m 0 c) := by abel
      _ = (d X 0 (Sd X m 1 b)+Sd X m 0 v)+(c-Sd X m 0 c) := congrArg (fun a=>a+(c-Sd X m 0 c)) hs
      _ = _ := by abel
  exact chart_filling_actual X Uᶜ {x} 0 (d X 0)
    (actual_complement_bd X Uᶜ 0) (actual_complement_bd X {x} 0)
    c hc b' hb' (Sd X m 0 v) hv' hfill

#print axioms point_relative_cycle_local
#print axioms point_relative_filling_local
#print axioms point_relative_cycle_zero
#print axioms point_relative_filling_zero
end GSTNativeAutomaticLocalExcision
