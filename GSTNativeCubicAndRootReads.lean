import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators


namespace GSTNativeCubicAndRootReads
variable {R : Type*} [CommRing R]

def cubicWeights (a b c : R) : R :=
  (a+b+c)*(2*a+b)*(a+2*b)*(2*a+c)*(a+2*c)*(2*b+c)*(b+2*c)

theorem cubicWeights_expand (a b c : R) : cubicWeights a b c =
    8*(a^2*b^5+a^2*c^5+b^2*a^5+b^2*c^5+c^2*a^5+c^2*b^5) +
    28*(a^3*b^4+a^3*c^4+b^3*a^4+b^3*c^4+c^3*a^4+c^3*b^4) +
    20*(a^5*b*c+a*b^5*c+a*b*c^5) +
    98*(a*b^2*c^4+a*b^4*c^2+a^2*b*c^4+a^2*b^4*c+a^4*b*c^2+a^4*b^2*c) +
    160*(a*b^3*c^3+a^3*b*c^3+a^3*b^3*c) +
    281*(a^3*b^2*c^2+a^2*b^3*c^2+a^2*b^2*c^3) := by
  unfold cubicWeights
  ring

theorem double_graph_factor (t F D G : R) (ht : t^2=F) :
    t*(D+G)-(F+D*G) = -(t-D)*(t-G) := by
  rw [← ht]
  ring

theorem double_norm_factor (F D G : R) :
    F*(D+G)^2-(F+D*G)^2 = -(F-D^2)*(F-G^2) := by ring

end GSTNativeCubicAndRootReads
