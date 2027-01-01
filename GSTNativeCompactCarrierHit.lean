import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Lattice.Fold

/-! Compact navigation obstruction for genuine carrier traces.
The parameter topology must encode stable geometric contacts, and the
compactness hypothesis is not claimed for arbitrary Hodge detectors. -/
namespace GSTNativeCompactCarrierHit
open Set

variable {T X I:Type*} [TopologicalSpace T]

def hits (trace:T→Set X) (carrier:I→Set X) (i:I) : Set T :=
  {t | ∃ x, x∈trace t ∧ x∈carrier i}

/-- A compact actual trace bank with stable individual contacts is hit
by one finite bank of actual carriers. -/
theorem finite_actual_carrier_bank (K:Set T) (hK:IsCompact K)
    (trace:T→Set X) (carrier:I→Set X)
    (hstable:∀ t∈K,∃ i,t∈interior (hits trace carrier i)) :
    ∃ F:Finset I,∀ t∈K,∃ i∈F,∃ x,x∈trace t∧x∈carrier i := by
  obtain ⟨F,hF⟩:=hK.elim_finite_subcover (fun i=>interior (hits trace carrier i))
    (fun _=>isOpen_interior) (by
      intro t ht
      obtain ⟨i,hi⟩:=hstable t ht
      exact mem_iUnion.mpr ⟨i,hi⟩)
  refine ⟨F,?_⟩
  intro t ht
  obtain ⟨i,hi⟩:=mem_iUnion.mp (hF ht)
  obtain ⟨hf,hh⟩:=mem_iUnion.mp hi
  have hhit:t∈hits trace carrier i:=interior_subset hh
  exact ⟨i,hf,hhit⟩

/-- Avoidance of every finite actual carrier bank forces escape from
every compact stable-contact bank; infinitely many local moves cannot
hide inside a single compact family. -/
theorem finite_bank_escape (K:Set T) (hK:IsCompact K)
    (trace:T→Set X) (carrier:I→Set X)
    (hstable:∀ t∈K,∃ i,t∈interior (hits trace carrier i)) :
    ∃ F:Finset I,∀ t,(∀ i∈F,Disjoint (trace t) (carrier i))→t∉K := by
  obtain ⟨F,hF⟩:=finite_actual_carrier_bank K hK trace carrier hstable
  refine ⟨F,?_⟩
  intro t ht hmem
  obtain ⟨i,hi,x,hx,hy⟩:=hF t hmem
  exact (Set.disjoint_left.mp (ht i hi)) hx hy

#print axioms finite_actual_carrier_bank
#print axioms finite_bank_escape
end GSTNativeCompactCarrierHit
