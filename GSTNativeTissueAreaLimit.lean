import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid

open Filter BigOperators Topology
namespace GSTNativeTissueAreaLimit
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]

/-- Finite coordinate-projection budgets with constant multiplicity bounds
make the norm of the signed tissue remainder tend to zero. The analytic
area-formula and finite fiber-bound receipts are independent hypotheses. -/
theorem remainder_vanishes
    (v : I → ℕ → ℝ) (C : I → ℝ) (err : ℕ → E)
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 0))
    (hb : ∀ n, ‖err n‖ ≤ ∑ i, C i * v i n) :
    Tendsto err atTop (𝓝 0) := by
  have h : ∀ i, Tendsto (fun n => C i * v i n) atTop (𝓝 (0 : ℝ)) := by
    intro i
    simpa using (tendsto_const_nhds.mul (hv i) :
      Tendsto (fun n => C i * v i n) atTop (𝓝 (C i * 0)))
  have hs : Tendsto (fun n => ∑ i, C i * v i n) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_finsetSum Finset.univ (fun i _ => h i))
  exact squeeze_zero_norm hb hs

/-- Two competing smooth face approximations give the same limit when
the connecting tissue has a shrinking finite projected-volume budget. -/
theorem same_face_limit
    (v : I → ℕ → ℝ) (C : I → ℝ) (a b : ℕ → E) (A B : E)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 0))
    ( h : ∀ n, ‖a n - b n‖ ≤ ∑ i, C i * v i n) : A = B := by
  have hz := remainder_vanishes v C (fun n => a n - b n) hv h
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique (ha.sub hb) hz

/-- Finite signed boundary-bank Stokes identities remain exact at the
limit, even with nonzero approximation errors paid by shrinking area. -/
theorem stokes_limit
    {F : Type*} [Fintype F]
    (v : I → ℕ → ℝ) (C : I → ℝ)
    (bulk : ℕ → E) (face : F → ℕ → E) (B : E) (L : F → E)
    (hbulk : Tendsto bulk atTop (𝓝 B))
    (hface : ∀ f, Tendsto (face f) atTop (𝓝 (L f)))
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 0))
    (hStokes : ∀ n, ‖bulk n - ∑ f, face f n‖ ≤ ∑ i, C i * v i n) :
    B = ∑ f, L f := by
  have hsum : Tendsto (fun n => ∑ f, face f n) atTop (𝓝 (∑ f, L f)) :=
    tendsto_finsetSum Finset.univ (fun f _ => hface f)
  exact same_face_limit v C bulk _ B _ hbulk hsum hv hStokes

#print axioms remainder_vanishes
#print axioms same_face_limit
#print axioms stokes_limit
end GSTNativeTissueAreaLimit
