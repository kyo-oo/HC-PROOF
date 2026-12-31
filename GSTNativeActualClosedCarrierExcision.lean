import GSTNativeRelativeChartQuotientEquiv

/-! Actual closed-carrier localization, with explicit owner-native subdivision
and prism fillings. The chosen chart may contain an entire closed source carrier. -/
noncomputable section
namespace GSTNativeActualClosedCarrierExcision
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualChartRelativeExcision GSTNativeActualLocalRelativeComparison
open GSTNativeActualBinaryCoverSmallness GSTNativeAutomaticLocalExcision
open GSTNativeActualComplementIntersection GSTNativeRelativeChartQuotientEquiv
theorem binary_cover_closed (X:TopCat.{0}) (U:Set X) (R:Set X) (hRU:R⊆U) :
    U ∪ Rᶜ=Set.univ := by
  ext y
  constructor
  · intro _; trivial
  · intro _
    by_cases h:y∈R
    · exact Or.inl (hRU h)
    · exact Or.inr h
theorem closed_smallness (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ) (c:Ch X n) :
    ∃ m, Sd X m n c∈UChain X Uᶜ n⊔UChain X R n := by
  obtain ⟨m,hm⟩:=automatic_actual_binary_smallness X U Rᶜ hU
    hR.isOpen_compl (binary_cover_closed X U R hRU) n c
  refine ⟨m,?_⟩
  have hs:Rᶜᶜ=R := compl_compl _
  exact hs ▸ hm

theorem closed_relative_cycle_local (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ) (c:Ch X (n+1)) (hc:d X n c∈UChain X R n) :
    ∃ a∈UChain X Uᶜ (n+1), d X n a∈UChain X (Uᶜ∪R) n ∧
      ∃ b:Ch X (n+2),∃ v∈UChain X R (n+1),c=a+d X (n+1) b+v := by
  obtain ⟨m,hm⟩:=closed_smallness X U hU R hR hRU (n+1) c
  exact actual_chart_relative_cycle X Uᶜ R m n c hc hm

theorem closed_relative_filling_local (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ) (c:Ch X (n+1)) (hc:c∈UChain X Uᶜ (n+1))
    (hr:d X n c∈UChain X R n)
    (b:Ch X (n+2)) (v:Ch X (n+1)) (hv:v∈UChain X R (n+1))
    (he:c=d X (n+1) b+v) :
    ∃ t∈UChain X Uᶜ (n+2),∃ w∈UChain X (Uᶜ∪R) (n+1),c=d X (n+1) t+w := by
  obtain ⟨m,hm⟩:=closed_smallness X U hU R hR hRU (n+2) b
  exact actual_chart_relative_filling X Uᶜ R m n c hc hr b v hv he hm

/-- Relative cycles in degree n+1 for the actual closed carrier complement. -/
def closedCycles (X:TopCat.{0}) (R:Set X) (n:ℕ) : Submodule ℚ (Ch X (n+1)) :=
  (UChain X R n).comap (d X n)

def closedBoundaries (X:TopCat.{0}) (R:Set X) (n:ℕ) : Submodule ℚ (Ch X (n+1)) :=
  LinearMap.range (d X (n+1)) ⊔ UChain X R (n+1)

def chartClosedCycles (X:TopCat.{0}) (U:Set X) (R:Set X) (n:ℕ) :
    Submodule ℚ (Ch X (n+1)) :=
  UChain X Uᶜ (n+1) ⊓ closedCycles X R n

def chartClosedBoundaries (X:TopCat.{0}) (U:Set X) (R:Set X) (n:ℕ) :
    Submodule ℚ (Ch X (n+1)) :=
  (UChain X Uᶜ (n+2)).map (d X (n+1)) ⊔ UChain X (Uᶜ∪R) (n+1)

/-- The genuine chart relative quotient is isomorphic to the ambient
closed-carrier-relative quotient in positive degree. -/
def actualClosedChartQuotEquiv (X:TopCat.{0}) (U:Set X)
    (hU:IsOpen U) (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (n:ℕ) :
    (chartClosedCycles X U R n ⧸ (chartClosedBoundaries X U R n).comap
       (chartClosedCycles X U R n).subtype) ≃ₗ[ℚ]
    (closedCycles X R n ⧸ (closedBoundaries X R n).comap (closedCycles X R n).subtype) := by
  apply relativeChartEquiv
  · exact inf_le_right
  · apply sup_le
    · apply le_sup_of_le_left
      rintro y ⟨z,hz,rfl⟩
      exact ⟨z,rfl⟩
    · apply le_sup_of_le_right
      have he := actual_complement_range_inf X (n+1) Uᶜ R
      change LinearMap.range (complementChain X (Uᶜ∪R) (n+1)).hom ≤
        LinearMap.range (complementChain X R (n+1)).hom
      rw [←he]
      exact inf_le_right
  · intro a ha hb
    obtain ⟨r,hr,v,hv,he⟩ := Submodule.mem_sup.mp hb
    obtain ⟨b,hb⟩ := hr
    have hca:a∈UChain X Uᶜ (n+1):=ha.1
    have hrel:d X n a∈UChain X R n:=ha.2
    have hh:a=d X (n+1) b+v := by rw [hb,he]
    obtain ⟨t,ht,w,hw,hf⟩:=closed_relative_filling_local X U hU R hR hRU n a hca hrel b v hv hh
    exact Submodule.mem_sup.mpr ⟨d X (n+1) t,⟨t,ht,rfl⟩,w,hw,hf.symm⟩
  · intro z hz
    obtain ⟨a,ha,hda,b,v,hv,he⟩:=closed_relative_cycle_local X U hU R hR hRU n z hz
    have hrel:d X n a∈UChain X R n:=by
      have hh:UChain X (Uᶜ∪R) n=UChain X Uᶜ n⊓UChain X R n :=
        (actual_complement_range_inf X n Uᶜ R).symm
      exact (hh ▸ hda).2
    refine ⟨a,⟨ha,hrel⟩,?_⟩
    refine Submodule.mem_sup.mpr ⟨d X (n+1) b,⟨b,rfl⟩,v,hv,?_⟩
    rw [he]
    abel


theorem closed_relative_cycle_zero (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (c:Ch X 0) :
    ∃ a∈UChain X Uᶜ 0,∃ b:Ch X 1,∃ v∈UChain X R 0,c=a+d X 0 b+v := by
  obtain ⟨m,hm⟩:=closed_smallness X U hU R hR hRU 0 c
  obtain ⟨a,ha,v,hv,he⟩:=Submodule.mem_sup.mp hm
  refine ⟨a,ha,H X m 0 c,v,hv,?_⟩
  have hp:=actual_prism_zero X m c
  rw [←he] at hp
  rw [←hp]
  abel

theorem closed_relative_filling_zero (X:TopCat.{0}) (U:Set X) (hU:IsOpen U)
    (R:Set X) (hR:IsClosed R) (hRU:R⊆U) (c:Ch X 0) (hc:c∈UChain X Uᶜ 0)
    (b:Ch X 1) (v:Ch X 0) (hv:v∈UChain X R 0) (he:c=d X 0 b+v) :
    ∃ t∈UChain X Uᶜ 1,∃ w∈UChain X (Uᶜ∪R) 0,c=d X 0 t+w := by
  obtain ⟨m,hm⟩:=closed_smallness X U hU R hR hRU 1 b
  let b':=Sd X m 1 b+H X m 0 c
  have hb':b'∈UChain X Uᶜ 1⊔UChain X R 1 :=
    Submodule.add_mem _ hm (prism_preserves_small X _ _ m 0 c (Submodule.mem_sup_left hc))
  have hv':Sd X m 0 v∈UChain X R 0:=subdiv_preserves X R m 0 v hv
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
  exact chart_filling_actual X Uᶜ R 0 (d X 0)
    (actual_complement_bd X Uᶜ 0) (actual_complement_bd X R 0)
    c hc b' hb' (Sd X m 0 v) hv' hfill


/-- Degree-zero closed-carrier localization, with no artificial positive-degree shift. -/
def actualClosedChartQuotEquivZero (X:TopCat.{0}) (U:Set X)
    (hU:IsOpen U) (R:Set X) (hR:IsClosed R) (hRU:R⊆U) :
    let A:=UChain X Uᶜ 0
    let B:=(UChain X Uᶜ 1).map (d X 0) ⊔ UChain X (Uᶜ∪R) 0
    let Z:Submodule ℚ (Ch X 0):=⊤
    let V:=LinearMap.range (d X 0) ⊔ UChain X R 0
    (A ⧸ B.comap A.subtype) ≃ₗ[ℚ] (Z ⧸ V.comap Z.subtype) := by
  dsimp
  apply relativeChartEquiv
  · exact le_top
  · apply sup_le
    · apply le_sup_of_le_left
      rintro y ⟨z,hz,rfl⟩
      exact ⟨z,rfl⟩
    · apply le_sup_of_le_right
      have he := actual_complement_range_inf X 0 Uᶜ R
      change LinearMap.range (complementChain X (Uᶜ∪R) 0).hom ≤
        LinearMap.range (complementChain X R 0).hom
      rw [←he]
      exact inf_le_right
  · intro a ha hb
    obtain ⟨r,hr,v,hv,he⟩ := Submodule.mem_sup.mp hb
    obtain ⟨b,hb⟩ := hr
    have hh:a=d X 0 b+v := by rw [hb,he]
    obtain ⟨t,ht,w,hw,hf⟩:=closed_relative_filling_zero X U hU R hR hRU a ha b v hv hh
    exact Submodule.mem_sup.mpr ⟨d X 0 t,⟨t,ht,rfl⟩,w,hw,hf.symm⟩
  · intro z hz
    obtain ⟨a,ha,b,v,hv,he⟩:=closed_relative_cycle_zero X U hU R hR hRU z
    refine ⟨a,ha,?_⟩
    refine Submodule.mem_sup.mpr ⟨d X 0 b,⟨b,rfl⟩,v,hv,?_⟩
    rw [he]
    abel

#print axioms actualClosedChartQuotEquivZero

#print axioms actualClosedChartQuotEquiv
end GSTNativeActualClosedCarrierExcision
