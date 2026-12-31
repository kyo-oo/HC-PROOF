import GSTNativeCompactFaceBank
import Mathlib.Topology.Maps.Proper.Basic

/-! A finite actual continuous trace bank which covers a compact target
cannot lose target coverage under sup-topology closure. No coefficients
or face partition of the bank are required for this statement. -/
namespace GSTNativeCompactProjectedTrace
open Set
open scoped BoundedContinuousFunction
variable {A X Y I:Type*} [PseudoMetricSpace A] [CompactSpace A]
  [MetricSpace X] [TopologicalSpace Y] [T2Space Y] [Finite I]

/-- The actual target hit set is closed: project the closed evaluation
condition along the compact simplex domain, then take the finite label union. -/
theorem closed_projected_hit (π:C(X,Y)) (y:Y) :
    IsClosed {b:I→A→ᵇ X | ∃ i a,π (b i a)=y} := by
  classical
  have h : ∀ i:I, IsClosed {b:I→A→ᵇ X | ∃ a,π (b i a)=y} := by
    intro i
    let S : Set ((I→A→ᵇ X)×A):={u | π (u.1 i u.2)=y}
    have hc : Continuous (fun u:(I→A→ᵇ X)×A=>π (u.1 i u.2)) := by
      apply π.continuous.comp
      exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
    have hS:IsClosed S:=isClosed_eq hc continuous_const
    have he : {b:I→A→ᵇ X | ∃ a,π (b i a)=y}=Prod.fst '' S := by
      ext b
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨(b,a),ha,rfl⟩
      · rintro ⟨⟨b',a⟩,ha,hb⟩
        subst b
        exact ⟨a,ha⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ hS
  have hE : {b:I→A→ᵇ X | ∃ i a,π (b i a)=y} =
      ⋃ i:I,{b:I→A→ᵇ X | ∃ a,π (b i a)=y} := by ext b; simp
  rw [hE]
  exact isClosed_iUnion_of_finite h

/-- Surjective raw projected traces form a closed bank family. -/
theorem closed_projected_cover (π:C(X,Y)) :
    IsClosed {b:I→A→ᵇ X | ∀ y:Y,∃ i a,π (b i a)=y} := by
  have he : {b:I→A→ᵇ X | ∀ y:Y,∃ i a,π (b i a)=y} =
    ⋂ y:Y,{b:I→A→ᵇ X | ∃ i a,π (b i a)=y} := by ext b; simp
  rw [he]
  exact isClosed_iInter (closed_projected_hit π)

theorem closure_projected_cover (π:C(X,Y)) (S:Set (I→A→ᵇ X))
    (hS:∀ b∈S,∀ y:Y,∃ i a,π (b i a)=y) :
    ∀ b∈closure S,∀ y:Y,∃ i a,π (b i a)=y :=
  fun _ hb=>closure_minimal hS (closed_projected_cover π) hb

#print axioms closed_projected_hit
#print axioms closed_projected_cover
#print axioms closure_projected_cover
end GSTNativeCompactProjectedTrace
