import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Nat

/-! A continuous actual chart state into the discrete GST coherent prefix
tower is necessarily locally constant. This does not prohibit separately
authenticated geometric phase reads or a discontinuous symbolic encoding;
it prohibits using the continuous prefix state itself as curvature. -/
namespace GSTNativeContinuousPrefixPhase

variable {X : Type*} [TopologicalSpace X]

theorem chart_prefix_constant [PreconnectedSpace X]
    (S : X → ℕ → ℕ) (h : ∀ n, Continuous (fun x => S x n))
    (x y : X) : S x = S y := by
  funext n
  exact TotallyDisconnectedSpace.eq_of_continuous
    (fun v => S v n) (h n) x y

theorem all_prefix_read_constant {R : Type*} [PreconnectedSpace X]
    (S : X → ℕ → ℕ) (h : ∀ n, Continuous (fun x => S x n))
    (read : (ℕ → ℕ) → R) (x y : X) : read (S x) = read (S y) :=
  congrArg read (chart_prefix_constant S h x y)

/-- Any finite or infinite word decoder from such a continuous coherent
prefix state is constant on every connected chart, regardless of the
decoder's own continuity. The actual GST power-of-three recurrence
is not needed for this strictly topological obstruction. -/
theorem connected_chart_no_prefix_separation {R : Type*} [PreconnectedSpace X]
    (S : X → ℕ → ℕ) (h : ∀ n, Continuous (fun x => S x n))
    (read : (ℕ → ℕ) → R) :
    ¬ ∃ x y : X, read (S x) ≠ read (S y) := by
  rintro ⟨x,y,hneq⟩
  exact hneq (all_prefix_read_constant S h read x y)

#print axioms chart_prefix_constant
#print axioms all_prefix_read_constant
#print axioms connected_chart_no_prefix_separation
end GSTNativeContinuousPrefixPhase
