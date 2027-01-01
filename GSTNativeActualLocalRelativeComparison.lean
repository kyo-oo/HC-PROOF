import GSTNativeActualChartRelativeExcision
import GSTNativeActualJointSeam
import Mathlib.Tactic.Abel

/-! Exact local chart comparison for true singular chains.
One independently chosen small subdivision of a given chain suffices;
all chain, prism, support, and relative filling identities are taken
from the owner's actual native operators. The remaining smallness
existence comes from the actual open-cover finite subdivision theorem. -/
noncomputable section
namespace GSTNativeActualLocalRelativeComparison
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualChartRelativeExcision GSTNativeRelativeSmallChainExcisionCore

abbrev d (X:TopCat.{0}) (n:ℕ) : Ch X (n+1) →ₗ[ℚ] Ch X n :=
  ((singularChainsOf X).d (n+1) n).hom

abbrev Sd (X:TopCat.{0}) (m n:ℕ) : Ch X n→ₗ[ℚ]Ch X n :=
  barycentricSubdivisionIterLinearMap ℚ X m n
abbrev H (X:TopCat.{0}) (m n:ℕ) : Ch X n→ₗ[ℚ]Ch X (n+1) :=
  barycentricSubdivisionIterHomotopyLinearMap ℚ X m n

theorem actual_sd_chain (X:TopCat.{0}) (m n:ℕ) :
    (d X n).comp (Sd X m (n+1))=(Sd X m n).comp (d X n) := by
  apply LinearMap.ext
  intro c
  exact barycentricSubdivisionIterLinearMap_commutes_boundary ℚ X m n c

theorem actual_prism_positive (X:TopCat.{0}) (m n:ℕ) (c:Ch X (n+1)) :
    c-Sd X m (n+1) c=d X (n+1) (H X m (n+1) c)+H X m n (d X n c) := by
  exact barycentricSubdivisionIter_boundary_formula ℚ X m (n+1) c

theorem actual_complement_bd (X:TopCat.{0}) (W:Set X) (n:ℕ) :
    ∀ c ∈ UChain X W (n+1),d X n c∈UChain X W n := by
  intro c hc
  exact GSTNativeActualJointSeam.complement_boundary X W n hc

/-- Genuine relative cycle in a dichotomy of actual carriers can be reduced
to the first chart after a single suitable small subdivision. -/
theorem actual_chart_relative_cycle (X:TopCat.{0}) (W T:Set X) (m n:ℕ)
    (c:Ch X (n+1)) (hc:d X n c∈UChain X T n)
    (hsmall:Sd X m (n+1) c∈UChain X W (n+1)⊔UChain X T (n+1)) :
    ∃ a∈UChain X W (n+1), d X n a∈UChain X (W∪T) n ∧
      ∃ b:Ch X (n+2),∃ v∈UChain X T (n+1), c=a+d X (n+1) b+v := by
  obtain ⟨z,hz,hrel,v,hv,b,hc'⟩ := relative_cycle_small
    (d X n) (d X (n+1)) (UChain X W (n+1)⊔UChain X T (n+1))
    (UChain X T (n+1)) (UChain X T n) c hc
    (Sd X m n) (Sd X m (n+1)) (H X m n) (H X m (n+1)) hsmall
    (actual_sd_chain X m n)
    (fun c h=>subdiv_preserves X T m n c h)
    (fun c h=>prism_preserves X T m n c h)
    (actual_prism_positive X m n c)
  obtain ⟨a,ha,hab,w,hw,he⟩:=chart_cycle (d X n)
    (UChain X W (n+1)) (UChain X T (n+1)) (UChain X W n) (UChain X T n)
    (actual_complement_bd X W n) (actual_complement_bd X T n) z hz hrel
  have hcap:d X n a∈UChain X (W∪T) n := by
    have hh : UChain X W n ⊓ UChain X T n = UChain X (W∪T) n :=
      GSTNativeActualComplementIntersection.actual_complement_range_inf X n W T
    exact hh ▸ hab
  refine ⟨a,ha,hcap,b,w+v,(UChain X T (n+1)).add_mem hw hv,?_⟩
  rw [hc',he]
  abel

/-- A relative chart cycle that is an ambient relative boundary is already
a chart-relative boundary once the actual filling is made small. -/
theorem actual_chart_relative_filling (X:TopCat.{0}) (W T:Set X) (m n:ℕ)
    (c:Ch X (n+1)) (hc: c∈UChain X W (n+1))
    (hrel:d X n c∈UChain X T n)
    (b:Ch X (n+2)) (v:Ch X (n+1)) (hv:v∈UChain X T (n+1))
    (he:c=d X (n+1) b+v)
    (hsmall:Sd X m (n+2) b∈UChain X W (n+2)⊔UChain X T (n+2)) :
    ∃ t∈UChain X W (n+2),∃ w∈UChain X (W∪T) (n+1),c=d X (n+1) t+w := by
  obtain ⟨b',hb',v',hv',he'⟩ := relative_filling_small
    (d X n) (d X (n+1))
    (UChain X W (n+1)⊔UChain X T (n+1)) (UChain X T (n+1))
    (UChain X W (n+2)⊔UChain X T (n+2)) (UChain X T n)
    c (Submodule.mem_sup_left hc) hrel b v hv he
    (Sd X m (n+1)) (Sd X m (n+2)) (H X m n) (H X m (n+1))
    hsmall (fun c h=>prism_preserves_small X W T m (n+1) c h)
    (fun c h=>subdiv_preserves X T m (n+1) c h)
    (fun c h=>prism_preserves X T m n c h)
    (actual_sd_chain X m (n+1)).symm
    (actual_prism_positive X m n c)
  exact chart_filling_actual X W T (n+1) (d X (n+1))
    (actual_complement_bd X W (n+1)) (actual_complement_bd X T (n+1))
    c hc b' hb' v' hv' he'

#print axioms actual_chart_relative_cycle
#print axioms actual_chart_relative_filling
end GSTNativeActualLocalRelativeComparison
