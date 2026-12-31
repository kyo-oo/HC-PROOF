module

public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Polynomial equations of the two complementary charts on the spectral world.
All identities hold on commutative test rings including nonreduced ones.
-/
public section
namespace GSTSpectralReturn
variable {R : Type*} [CommRing R]

def height (a g b h Z : R) : R := a*g + b*h*Z
def fiber (a b h Z v : R) : R := a*b*(1-Z) + b^2*h*v

theorem other (a g b h Z : R) (e : a*g + b*h = 1) :
    1 - height a g b h Z = b*h*(1-Z) := by
  unfold height
  calc
    _ = (a*g+b*h) - (a*g+b*h*Z) := by rw [e]
    _ = _ := by ring

/-- The error is exactly the equation of the original quadric
times the square of the complementary coefficient. -/
theorem exact_error (a g b h Z v : R) (e : a*g + b*h = 1) :
    height a g b h Z * (1 - height a g b h Z) - (g*h)*fiber a b h Z v =
      (b*h)^2 * (Z*(1-Z) - g*v) := by
  rw [other _ _ _ _ _ e]
  unfold height fiber
  ring

theorem over_quadric (a g b h Z v : R) (e : a*g + b*h = 1)
    (q : Z*(1-Z) = g*v) :
    height a g b h Z * (1 - height a g b h Z) = (g*h)*fiber a b h Z v := by
  apply sub_eq_zero.mp
  rw [exact_error _ _ _ _ _ _ e, q, sub_self, mul_zero]

theorem recover_g (a g b h Z : R) (e : a*g + b*h = 1) :
    g = g * height a g b h Z + b * (g*h) * (1-Z) := by
  calc
    _ = g * (a*g + b*h) := by rw [e, mul_one]
    _ = _ := by unfold height; ring

theorem recover_Z (a g b h Z : R) (e : a*g + b*h = 1) :
    Z = height a g b h Z - a*g*(1-Z) := by
  calc
    _ = (a*g+b*h)*Z := by rw [e, one_mul]
    _ = _ := by unfold height; ring

/-- Equality of the two cuts on every test ring. No distinct roots required. -/
theorem selected_cut (a g b h Z : R) (e : a*g + b*h = 1) :
    g*h = 0 ∧ height a g b h Z = 0 ↔ g = 0 ∧ Z = 0 := by
  constructor
  · rintro ⟨hd,hz⟩
    have eg := recover_g _ _ _ _ Z e
    rw [hz, hd, mul_zero, mul_zero, zero_mul, add_zero] at eg
    have ez := recover_Z _ _ _ _ Z e
    rw [hz, eg, mul_zero, zero_mul, sub_zero] at ez
    exact ⟨eg,ez⟩
  · rintro ⟨hg,hz⟩
    simp [height,hg,hz]

/-- The two amplitudes constrain each other even with nilpotents. -/
theorem split_spectral_module {M : Type*} [AddCommGroup M] [Module R M]
    (a g b h : R) (e : a*g + b*h = 1) (x : M) (hx : (g*h) • x = 0) :
    (b*h) • x + (a*g) • x = x ∧ g • ((b*h) • x) = 0 ∧ h • ((a*g) • x) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← add_smul, add_comm, e, one_smul]
  · rw [← mul_smul, show g*(b*h) = b*(g*h) by ring, mul_smul, hx, smul_zero]
  · rw [← mul_smul, show h*(a*g) = a*(g*h) by ring, mul_smul, hx, smul_zero]

end GSTSpectralReturn
#print axioms GSTSpectralReturn.exact_error
#print axioms GSTSpectralReturn.over_quadric
#print axioms GSTSpectralReturn.selected_cut
#print axioms GSTSpectralReturn.split_spectral_module
