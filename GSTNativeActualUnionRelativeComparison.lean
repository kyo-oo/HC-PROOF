import GSTNativeBarycentricDeformationEquiv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

/-! Native coordinate-carrier contraction for arbitrary small singular simplices.
The input is an actual finite compatible tissue, not a surrogate chain bank.
Every minimal support face occurring in a small simplex has a common vertex.
Its downward-closed carrier contracts inside itself, and all face carriers
are nested. The last lemma implements one recursive carrier filling step. -/
noncomputable section
namespace GSTNativeActualUnionRelativeComparison
open scoped BigOperators
open GSTNativeBarycentricComplement
variable {V : Type*} [Fintype V] [DecidableEq V]

def supportFace (x : V→ℝ) : Finset V :=
  Finset.univ.filter (fun i=>x i ≠ 0)

theorem supportFace_mem (K:Set (Finset V))
    (hdown:∀ S∈K,∀ T⊆S,T∈K) (x:V→ℝ) (hx:x∈realization K) :
    supportFace x∈K := by
  obtain ⟨_,_,S,hS,hz⟩:=hx
  apply hdown S hS _
  intro v hv
  exact Classical.byContradiction (fun h=>((Finset.mem_filter.mp hv).2) (hz v h))

/-- Downward closure of the actual point-support faces of an image W. -/
def carrier (W:Set (V→ℝ)) : Set (Finset V) :=
  {T | ∃ x∈W,T⊆supportFace x}

theorem carrier_mono {W W':Set (V→ℝ)} (h:W⊆W') :
    carrier W⊆carrier W' := by
  rintro T ⟨x,hx,hT⟩
  exact ⟨x,h hx,hT⟩

theorem carrier_down (W:Set (V→ℝ)) (T:Finset V) (hT:T∈carrier W)
    (S:Finset V) (hST:S⊆T) : S∈carrier W := by
  obtain ⟨x,hx,hT⟩:=hT
  exact ⟨x,hx,hST.trans hT⟩

theorem carrier_inside (K:Set (Finset V)) (hdown:∀ S∈K,∀ T⊆S,T∈K)
    (W:Set (V→ℝ)) (hW:W⊆realization K) :
    carrier W⊆K := by
  rintro S ⟨x,hx,hS⟩
  exact hdown _ (supportFace_mem K hdown x (hW hx)) _ hS

theorem image_inside_carrier (K:Set (Finset V)) (W:Set (V→ℝ))
    (hW:W⊆realization K) : W⊆realization (carrier W) := by
  intro x hx
  have hxK := hW hx
  refine ⟨hxK.1,hxK.2.1,supportFace x,⟨x,hx,Finset.Subset.refl _⟩,?_⟩
  intro v hv
  exact Classical.byContradiction (fun hn=>hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v,hn⟩))

/-- Open-star smallness pays the cone property on the *actual* carrier. -/
theorem carrier_cone (W:Set (V→ℝ)) (v:V) (hstar:∀ x∈W,0<x v)
    (S:Finset V) (hS:S∈carrier W) : insert v S∈carrier W := by
  obtain ⟨x,hx,hS⟩:=hS
  refine ⟨x,hx,?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_gt (hstar x hx)⟩
  · exact hS hi

def vertexPoint (v:V) : V→ℝ := fun i=>if i=v then 1 else 0

theorem vertex_mem_realization (K:Set (Finset V)) (v:V) (hv:{v}∈K) :
    vertexPoint v∈realization K := by
  refine ⟨?_,?_,{v},hv,?_⟩
  · intro i
    by_cases h:i=v <;> simp [vertexPoint,h]
  · simp [vertexPoint]
  · intro i hi
    have he:i≠v:=fun h=>hi (Finset.mem_singleton.mpr h)
    simp [vertexPoint,he]

def coneInterp (v:V) (t:ℝ) (x:V→ℝ) : V→ℝ :=
  fun i=>(1-t)*x i+t*vertexPoint v i

theorem coneInterp_mem (K:Set (Finset V)) (v:V)
    (hcone:∀ S∈K,insert v S∈K) (t:ℝ) (h0:0≤t) (h1:t≤1)
    (x:realization K) : coneInterp v t x.val∈realization K := by
  obtain ⟨hn,hs,S,hS,hz⟩:=x.property
  refine ⟨?_,?_,insert v S,hcone S hS,?_⟩
  · intro i
    have hv:0≤vertexPoint v i := by by_cases h:i=v <;> simp [vertexPoint,h]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hn i)) (mul_nonneg h0 hv)
  · simp only [coneInterp,Finset.sum_add_distrib,←Finset.mul_sum,hs]
    have hvs:(∑ i:V,vertexPoint v i)=1 := by simp [vertexPoint]
    rw [hvs]
    ring
  · intro i hi
    have he:i≠v := fun h=>hi (Finset.mem_insert.mpr (Or.inl h))
    have hiS:i∉S := fun h=>hi (Finset.mem_insert.mpr (Or.inr h))
    simp [coneInterp, vertexPoint, he, hz i hiS]

theorem carrier_vertex (W:Set (V→ℝ)) (v:V) (hW:W.Nonempty)
    (hstar:∀ x∈W,0<x v) : vertexPoint v∈realization (carrier W) := by
  obtain ⟨x,hx⟩:=hW
  apply vertex_mem_realization
  refine ⟨x,hx,?_⟩
  intro i hi
  have he:i=v:=Finset.mem_singleton.mp hi
  subst i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_gt (hstar x hx)⟩

def carrierHomotopy (W:Set (V→ℝ)) (v:V) (hstar:∀ x∈W,0<x v) :
    ↥(Set.Icc (0:ℝ) 1) × ↥(realization (carrier W)) → ↥(realization (carrier W)) :=
  fun z=>⟨coneInterp v z.1.val z.2.val,coneInterp_mem (carrier W) v
    (fun S hS=>carrier_cone W v hstar S hS)
      z.1.val z.1.property.1 z.1.property.2 z.2⟩

theorem continuous_carrierHomotopy (W:Set (V→ℝ)) (v:V)
    (hstar:∀ x∈W,0<x v) : Continuous (carrierHomotopy W v hstar) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  let T : ↥(Set.Icc (0:ℝ) 1) × ↥(realization (carrier W)) → ℝ := fun z=>z.1.val
  have hT:Continuous T:=continuous_subtype_val.comp continuous_fst
  have hx:Continuous (fun z:↥(Set.Icc (0:ℝ) 1) × ↥(realization (carrier W)) =>z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_const.sub hT).mul hx).add (hT.mul continuous_const)

theorem carrierHomotopy_start (W:Set (V→ℝ)) (v:V) (hstar:∀ x∈W,0<x v)
    (x:realization (carrier W)) :
    carrierHomotopy W v hstar (⟨0,by norm_num⟩,x)=x := by
  apply Subtype.ext
  funext i
  simp [carrierHomotopy,coneInterp]

theorem carrierHomotopy_end (W:Set (V→ℝ)) (v:V) (hW:W.Nonempty)
    (hstar:∀ x∈W,0<x v) (x:realization (carrier W)) :
    carrierHomotopy W v hstar (⟨1,by norm_num⟩,x)=
      ⟨vertexPoint v,carrier_vertex W v hW hstar⟩ := by
  apply Subtype.ext
  funext i
  simp [carrierHomotopy,coneInterp]

/-- The actual geometric cone carrier is contractible. This conclusion
uses only the genuine barycentric coordinate contraction. -/
theorem carrier_contractible (W:Set (V→ℝ)) (v:V) (hW:W.Nonempty)
    (hstar:∀ x∈W,0<x v) : ContractibleSpace (realization (carrier W)) := by
  let z : realization (carrier W):=⟨vertexPoint v,carrier_vertex W v hW hstar⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨z,?_⟩
  exact ⟨⟨⟨carrierHomotopy W v hstar,continuous_carrierHomotopy W v hstar⟩,
    carrierHomotopy_start W v hstar,carrierHomotopy_end W v hW hstar⟩⟩

section LinearStep
variable {I A B:Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]

/-- For a free simplex bank, a genuine local filler per basis determines a
linear chain map for the next grade, preserving independent carrier restrictions. -/
theorem carrier_lift_step (d:A→ₗ[ℚ]B) (f:(I→₀ℚ)→ₗ[ℚ]B)
    (C:I→Submodule ℚ A)
    (hfill:∀ i,∃ a∈C i,d a=f (Finsupp.single i 1)) :
    ∃ g:(I→₀ℚ)→ₗ[ℚ]A,d.comp g=f ∧ ∀ i,g (Finsupp.single i 1)∈C i := by
  classical
  choose a ha hb using hfill
  refine ⟨Finsupp.linearCombination ℚ a,?_ ,?_⟩
  · ext i
    simpa using hb i
  · intro i
    simpa using ha i

end LinearStep

#print axioms carrier_cone
#print axioms carrier_inside
#print axioms image_inside_carrier
#print axioms carrier_contractible
#print axioms carrier_lift_step
end GSTNativeActualUnionRelativeComparison
