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


namespace GSTNativeSimpleRootSplit
variable {R : Type*} [CommRing R]

theorem root_bezout (x q u r v : R) (hq : q = u+x*r) (hu : u*v=1) :
    x*(-r*v)+q*v=1 := by
  rw [hq]
  calc
    x*(-r*v)+(u+x*r)*v=u*v := by ring
    _=1 := hu

theorem graph_ideal_exact (x q z : R) :
    (∃ a b : R, z = (x*q)*a+x*b) ↔ ∃ c : R, z=x*c := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨q*a+b, h.trans (by ring)⟩
  · rintro ⟨c,h⟩
    exact ⟨0,c,h.trans (by ring)⟩

theorem split_intersection (x q z u r v : R) (hq : q=u+x*r) (hu : u*v=1) :
    ((∃ a : R, z=x*a) ∧ (∃ b : R, z=q*b)) ↔ ∃ c : R, z=(x*q)*c := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨-r*v*b+v*a, ?_⟩
    calc
      z = (x*(-r*v)+q*v)*z := by rw [root_bezout x q u r v hq hu, one_mul]
      _ = x*(-r*v)*z+q*v*z := by ring
      _ = x*(-r*v)*(q*b)+q*v*(x*a) := by rw [← hb, ← ha]
      _ = (x*q)*(-r*v*b+v*a) := by ring
  · rintro ⟨c,h⟩
    exact ⟨⟨q*c,h.trans (by ring)⟩,⟨x*c,h.trans (by ring)⟩⟩

theorem graph_idempotent_mod_factor (x q u r v : R) (hq : q=u+x*r) (hu : u*v=1) :
    (q*v)^2-q*v=(x*q)*(r*v*v) := by
  have hb := root_bezout x q u r v hq hu
  have hv : q*v-1 = x*r*v := by
    calc
      q*v-1 = q*v-(x*(-r*v)+q*v) := by rw [hb]
      _ = x*r*v := by ring
  calc
    (q*v)^2-q*v = q*v*(q*v-1) := by ring
    _ = q*v*(x*r*v) := by rw [hv]
    _ = (x*q)*(r*v*v) := by ring

end GSTNativeSimpleRootSplit
