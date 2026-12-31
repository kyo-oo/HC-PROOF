import GSTNativeResidueRootLift
import Mathlib.RingTheory.Ideal.Operations

/-! Native residual subtraction in an actual split square-zero quotient:
the residual is a derivation with respect to the reduced scalar action.
It fixes every actual normal element modulo the square. -/
namespace GSTNativeSquareZeroConormal
variable {R Q F : Type*} [CommRing R] [CommRing Q] [CommRing F]

def normalResidual (q : R →+* Q) (p : Q →+* F) (s : F →+* Q) (x : R) : Q :=
  q x - s (p (q x))

theorem normalResidual_mem (q : R →+* Q) (p : Q →+* F) (s : F →+* Q)
    (hs : ∀ y, p (s y) = y) (x : R) :
    normalResidual q p s x ∈ RingHom.ker p := by
  change p (q x - s (p (q x))) = 0
  rw [map_sub,hs,sub_self]

theorem normalResidual_zero_read (q : R →+* Q) (p : Q →+* F) (s : F →+* Q)
    (x : R) (hx : p (q x) = 0) : normalResidual q p s x = q x := by
  simp [normalResidual,hx]

theorem normalResidual_add (q : R →+* Q) (p : Q →+* F) (s : F →+* Q) (x y : R) :
    normalResidual q p s (x+y) = normalResidual q p s x + normalResidual q p s y := by
  simp only [normalResidual,map_add]
  ring

theorem normalResidual_leibniz (q : R →+* Q) (p : Q →+* F) (s : F →+* Q)
    (hs : ∀ y, p (s y) = y) (hn : (RingHom.ker p)^2 = ⊥) (x y : R) :
    normalResidual q p s (x*y) =
      s (p (q x))*normalResidual q p s y +
      s (p (q y))*normalResidual q p s x := by
  have h := Ideal.mul_mem_mul (normalResidual_mem q p s hs x) (normalResidual_mem q p s hs y)
  rw [← pow_two,hn] at h
  have hz : normalResidual q p s x * normalResidual q p s y = 0 := by simpa using h
  simp only [normalResidual,map_mul] at hz ⊢
  linear_combination hz

end GSTNativeSquareZeroConormal
