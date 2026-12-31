import GSTNativeBarycentricComplementRetraction
import Mathlib.Topology.Homotopy.Equiv

/-! The real barycentric normalization is a genuine continuous homotopy
equivalence, not merely a pointwise coordinate retraction. The owner's
actual triangulation identifies its complement with the original-X
complement only after the corresponding homeomorphism is authenticated. -/
noncomputable section
namespace GSTNativeBarycentricDeformationEquiv
open GSTNativeBarycentricComplement
variable {V : Type*} [Fintype V] [DecidableEq V]

def retractionMap (K : Set (Finset V)) (B : Finset V) :
    C(complement K B, good K B) := ⟨retract K B,continuous_retract K B⟩

def inclusionMap (K : Set (Finset V)) (B : Finset V) :
    C(good K B, complement K B) := ⟨inclusion K B,continuous_include K B⟩

theorem retract_comp_inclusion (K : Set (Finset V)) (B : Finset V) :
    (retractionMap K B).comp (inclusionMap K B) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  exact retract_include K B x

def actualDeformation (K : Set (Finset V)) (B : Finset V) :
    ContinuousMap.Homotopy (ContinuousMap.id (complement K B))
      ((inclusionMap K B).comp (retractionMap K B)) where
  toContinuousMap := ⟨homotopy K B,continuous_homotopy K B⟩
  map_zero_left := homotopy_start K B
  map_one_left := homotopy_end K B

def complementEquiv (K : Set (Finset V)) (B : Finset V) :
    ContinuousMap.HomotopyEquiv (complement K B) (good K B) where
  toFun := retractionMap K B
  invFun := inclusionMap K B
  left_inv := ⟨(actualDeformation K B).symm⟩
  right_inv := by rw [retract_comp_inclusion]

theorem stationary_on_good (K : Set (Finset V)) (B : Finset V)
    (t : Set.Icc (0:ℝ) 1) (x : good K B) :
    actualDeformation K B (t,inclusion K B x) = inclusion K B x :=
  homotopy_stationary K B t x

#print axioms actualDeformation
#print axioms complementEquiv
#print axioms stationary_on_good
end GSTNativeBarycentricDeformationEquiv
