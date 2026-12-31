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


namespace GSTNativeQuadraticProfileReads
variable {R : Type*} [CommRing R]

theorem rank3_pair_product (a b c : R) :
    (a+b)*(a+c)*(b+c) = (a+b+c)*(a*b+a*c+b*c)-a*b*c := by ring

theorem rank3_intrinsic (a b c : R) :
    -4*((a+b)*(a+c)*(b+c)) =
      4*(a*b*c-(a+b+c)*(a*b+a*c+b*c)) := by ring

theorem rank4_intrinsic (a b c d : R) :
    (a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d) =
      (a+b+c+d)*(a*b+a*c+a*d+b*c+b*d+c*d)*(a*b*c+a*b*d+a*c*d+b*c*d)
      -(a*b*c+a*b*d+a*c*d+b*c*d)^2-(a+b+c+d)^2*(a*b*c*d) := by ring

theorem lagrange3_clear (a b c : R) :
    b*c*(b-c)-a*c*(a-c)+a*b*(a-b) = (a-b)*(a-c)*(b-c) := by ring

theorem lagrange4_clear (a b c d : R) :
    -b*c*d*(b-c)*(b-d)*(c-d)+a*c*d*(a-c)*(a-d)*(c-d)
      -a*b*d*(a-b)*(a-d)*(b-d)+a*b*c*(a-b)*(a-c)*(b-c) =
        (a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d) := by ring

end GSTNativeQuadraticProfileReads
